"""leanvid: the Python side of a narrated video series about a Lean 4 project.

Every number on screen or in narration comes from Lean through the committed export
`data/export.json` (schema `leanvid-export/1`, written by `export/Export.lean`). Python reads that
file and formats it; it never parses Lean and never computes a result itself.

Modules:

- `leanvid.facts`: loads and validates the export, applies the dev/release rules, and hands out
  opaque `Fact` / `FactList` objects. The only way numbers enter Python.
- `leanvid.fmt`: the only way numbers leave as strings (`digits`, `rounded`, `sci`, `spoken`,
  `spoken_sci`, `factorial`, and `share`/`share_spoken` for one fact as a percent of another).
- `leanvid.notation`: Text-only maths glyphs (no LaTeX). The single place glyph choices live.
- `leanvid.script`, `leanvid.beat`: episode scripts and the `BeatScene` that plays them.
- `leanvid.lint`, `budget`, `subs`, `describe`, `assemble`, `calibrate`: the `leanvid` toolchain.

This file holds the render configuration (`config.toml`), which the other modules read through
`load_config()`. It imports none of them, so `import leanvid.fmt` stays cheap.
"""

from __future__ import annotations

import os
import tomllib
from dataclasses import dataclass
from pathlib import Path

__all__ = [
    "ANIM",
    "BudgetRules",
    "CONFIG_PATH",
    "MODES",
    "Config",
    "ConfigError",
    "ReleaseRules",
    "RenderProfile",
    "load_config",
]

ANIM = Path(__file__).resolve().parent.parent
"""The `anim/` directory."""

CONFIG_PATH = ANIM / "config.toml"

MODES = ("dev", "release")

MODE_ENV = "LEANVID_MODE"
"""Environment variable that overrides `mode` in `config.toml` (e.g. `LEANVID_MODE=release`)."""

# The release floor (export/README.md, "Release mode", as far as Python can see it). `config.toml` restates
# these so the refusals are visible next to `mode`; it may add to them but never remove one.
_FLOOR_REFUSE_CHECKS = frozenset({"eval", "cached", "stub"})
_FLOOR_REFUSE_TIERS = frozenset({"unchecked", "other"})
_FLOOR_REQUIRE = (
    "require_export_mode_release",
    "require_olean_fresh",
    "require_clean_lean",
    "require_imports_fresh",
    "require_checks_sha",
    "refuse_stub_file",
)


class ConfigError(Exception):
    """`config.toml` is malformed, or tries to loosen a release refusal."""


@dataclass(frozen=True)
class RenderProfile:
    fps: int
    resolution: tuple[int, int]


@dataclass(frozen=True)
class ReleaseRules:
    """What a release load refuses. Every flag is pinned to true; the sets can only grow."""

    refuse_checks: frozenset[str]
    refuse_tiers: frozenset[str]
    require_export_mode_release: bool
    require_olean_fresh: bool
    require_clean_lean: bool
    require_imports_fresh: bool
    require_checks_sha: bool
    refuse_stub_file: bool


@dataclass(frozen=True)
class BudgetRules:
    """`[budget]`: the episode length window and the overhead rule (`leanvid budget`)."""

    min_seconds: float
    max_seconds: float
    overhead_cap: float
    overhead_fail: float
    overhead_warn: float


@dataclass(frozen=True)
class Config:
    mode: str
    """`dev` or `release`, after the `LEANVID_MODE` override."""
    wpm: float
    """Inclusive narration rate: words per minute with pauses included."""
    render: dict[str, RenderProfile]
    """One render profile per mode."""
    marks: dict[str, str]
    """Watermark texts: `dev` on every dev frame, `stub` when a stub fact was used."""
    release: ReleaseRules
    budget: BudgetRules
    trim_namespaces: tuple[str, ...]
    """`[display]`: prefixes trimmed from Lean statements before they are drawn."""
    path: Path

    @property
    def profile(self) -> RenderProfile:
        """The render profile of the current mode."""
        return self.render[self.mode]


def _table(doc: dict, name: str, path: Path) -> dict:
    value = doc.get(name)
    if not isinstance(value, dict):
        raise ConfigError(f"{path}: missing table [{name}]")
    return value


def _profile(raw: object, where: str) -> RenderProfile:
    if not isinstance(raw, dict) or set(raw) != {"fps", "resolution"}:
        raise ConfigError(f"{where}: expected exactly `fps` and `resolution`")
    fps, res = raw["fps"], raw["resolution"]
    if not isinstance(fps, int) or isinstance(fps, bool) or fps <= 0:
        raise ConfigError(f"{where}.fps: expected a positive integer")
    if (
        not isinstance(res, list)
        or len(res) != 2
        or not all(isinstance(x, int) and not isinstance(x, bool) and x > 0 for x in res)
    ):
        raise ConfigError(f"{where}.resolution: expected [width, height]")
    return RenderProfile(fps=fps, resolution=(res[0], res[1]))


def _release(raw: dict, path: Path) -> ReleaseRules:
    known = {"refuse_checks", "refuse_tiers", *_FLOOR_REQUIRE}
    if unknown := set(raw) - known:
        raise ConfigError(f"{path}: unknown keys in [release]: {sorted(unknown)}")
    checks = frozenset(raw.get("refuse_checks", ()))
    tiers = frozenset(raw.get("refuse_tiers", ()))
    if missing := _FLOOR_REFUSE_CHECKS - checks:
        raise ConfigError(f"{path}: [release].refuse_checks may not drop {sorted(missing)}")
    if missing := _FLOOR_REFUSE_TIERS - tiers:
        raise ConfigError(f"{path}: [release].refuse_tiers may not drop {sorted(missing)}")
    flags = {}
    for name in _FLOOR_REQUIRE:
        if raw.get(name) is not True:
            raise ConfigError(f"{path}: [release].{name} must be true")
        flags[name] = True
    return ReleaseRules(refuse_checks=checks, refuse_tiers=tiers, **flags)


def _budget(raw: dict, path: Path) -> BudgetRules:
    known = {"min_seconds", "max_seconds", "overhead_cap", "overhead_fail", "overhead_warn"}
    if unknown := set(raw) - known:
        raise ConfigError(f"{path}: unknown keys in [budget]: {sorted(unknown)}")
    vals = {}
    for k in known:
        v = raw.get(k)
        if not isinstance(v, (int, float)) or isinstance(v, bool) or v < 0:
            raise ConfigError(f"{path}: [budget].{k} must be a non-negative number")
        vals[k] = float(v)
    if vals["min_seconds"] > vals["max_seconds"]:
        raise ConfigError(f"{path}: [budget] min_seconds exceeds max_seconds")
    return BudgetRules(**vals)


def load_config(path: Path | str | None = None, env: dict[str, str] | None = None) -> Config:
    """Read `config.toml`. `LEANVID_MODE` in `env` (default `os.environ`) overrides `mode`."""
    path = Path(path) if path is not None else CONFIG_PATH
    env = os.environ if env is None else env
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise ConfigError(f"{path}: {e}") from e

    mode = env.get(MODE_ENV) or doc.get("mode", "dev")
    if mode not in MODES:
        raise ConfigError(f"mode must be one of {MODES}, got {mode!r}")

    wpm = doc.get("wpm")
    if not isinstance(wpm, (int, float)) or isinstance(wpm, bool) or wpm <= 0:
        raise ConfigError(f"{path}: `wpm` must be a positive number")

    render_raw = _table(doc, "render", path)
    if set(render_raw) != set(MODES):
        raise ConfigError(f"{path}: [render] needs exactly one profile per mode {MODES}")
    render = {m: _profile(render_raw[m], f"[render.{m}]") for m in MODES}

    marks = _table(doc, "marks", path)
    if set(marks) != {"dev", "stub"} or not all(isinstance(v, str) and v for v in marks.values()):
        raise ConfigError(f"{path}: [marks] needs non-empty `dev` and `stub` strings")

    release = _release(_table(doc, "release", path), path)
    budget = _budget(_table(doc, "budget", path), path)
    display = doc.get("display", {})
    trim = display.get("trim_namespaces", []) if isinstance(display, dict) else None
    if not isinstance(trim, list) or not all(isinstance(t, str) for t in trim):
        raise ConfigError(f"{path}: [display].trim_namespaces must be a list of strings")
    return Config(
        mode=mode,
        wpm=float(wpm),
        render=render,
        marks=dict(marks),
        release=release,
        budget=budget,
        trim_namespaces=tuple(trim),
        path=path,
    )
