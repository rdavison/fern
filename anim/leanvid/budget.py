"""`leanvid budget <ep>`: seconds per beat, the overhead rule and the length window.

Source of timings: the `<Scene>.cues.json` that `BeatScene` writes next to the rendered movie
(`media/videos/<ep>/<quality>/`). Each cue holds a beat's `id`, `kind`, `start` and `end` in
seconds, holds and animation overruns included. With `--estimate`, the script's word counts at
`config.toml`'s `wpm` stand in for a render.

Overhead is the beats of kind `recap`, `model` or `qualifier` (naming beats are content). With T the
total and O the overhead, and the limits from `config.toml`'s `[budget]`:

- **fail** when O > min(overhead_cap seconds, overhead_fail × T);
- **warn** when O > overhead_warn × T;
- **fail** when T is outside [min_seconds, max_seconds].

The cues must match the script (same beat ids, in order, with the same kinds); otherwise the render
is stale and the budget fails. A render made at a different `wpm` than `config.toml`'s is reported:
after `leanvid calibrate`, re-render before trusting the numbers.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path

from leanvid import BudgetRules, load_config
from leanvid.lint import Project
from leanvid.script import OVERHEAD_KINDS, Script, ScriptError, load

__all__ = [
    "BeatTime",
    "Budget",
    "BudgetError",
    "budget",
    "find_cues",
    "from_cues",
    "from_script",
    "read_cues",
]



class BudgetError(Exception):
    """No cues, unreadable cues, or cues that do not match the script."""


@dataclass(frozen=True)
class BeatTime:
    id: str
    kind: str
    seconds: float
    overrun: float = 0.0

    @property
    def overhead(self) -> bool:
        return self.kind in OVERHEAD_KINDS


@dataclass
class Budget:
    episode: str
    beats: list[BeatTime]
    source: str  # the cues path, or "estimate at N wpm"
    wpm: float
    rules: BudgetRules = field(default_factory=lambda: load_config().budget)
    notes: list[str] = field(default_factory=list)

    @property
    def total(self) -> float:
        return sum(b.seconds for b in self.beats)

    @property
    def overhead(self) -> float:
        return sum(b.seconds for b in self.beats if b.overhead)

    @property
    def limit(self) -> float:
        """The overhead a pass allows: min(overhead_cap, overhead_fail × the total)."""
        return min(self.rules.overhead_cap, self.rules.overhead_fail * self.total)

    @property
    def overhead_status(self) -> str:
        if self.overhead > self.limit:
            return "fail"
        if self.overhead > self.rules.overhead_warn * self.total:
            return "warn"
        return "ok"

    @property
    def length_status(self) -> str:
        return "ok" if self.rules.min_seconds <= self.total <= self.rules.max_seconds else "fail"

    @property
    def ok(self) -> bool:
        return self.overhead_status != "fail" and self.length_status != "fail"

    def report(self) -> str:
        lines = [f"leanvid budget {self.episode}  ({self.source})", ""]
        width = max([len(b.id) for b in self.beats] + [4])
        lines.append(f"  {'beat':<{width}}  {'kind':<9}  {'seconds':>8}")
        for b in self.beats:
            mark = "  overhead" if b.overhead else ""
            over = f"  (ran {b.overrun:.2f}s over its estimate)" if b.overrun > 0 else ""
            lines.append(f"  {b.id:<{width}}  {b.kind:<9}  {b.seconds:8.2f}{mark}{over}")
        t, o = self.total, self.overhead
        pct = 100 * o / t if t else 0.0
        lines += [
            "",
            f"  total     {t:8.2f} s  ({_mmss(t)})  window {_mmss(self.rules.min_seconds)}–{_mmss(self.rules.max_seconds)}: {self.length_status.upper()}",
            f"  overhead  {o:8.2f} s  ({pct:.1f}%)  limit min({self.rules.overhead_cap:.0f} s, {self.rules.overhead_fail:.0%}) = {self.limit:.2f} s,"
            f" warn above {self.rules.overhead_warn:.0%}: {self.overhead_status.upper()}",
        ]
        lines += [f"  note: {n}" for n in self.notes]
        lines.append("")
        lines.append("PASS" if self.ok else "FAIL")
        return "\n".join(lines)


def _mmss(seconds: float) -> str:
    m, s = divmod(round(seconds), 60)
    return f"{m}:{s:02d}"


def find_cues(episode: str, project: Project | None = None) -> Path:
    """The newest `*.cues.json` for `episode` under `media/videos/<episode>/`."""
    project = project or Project()
    found = []
    for p in (project.media / "videos" / episode).glob("*/*.cues.json"):
        try:
            if json.loads(p.read_text(encoding="utf-8")).get("episode") == episode:
                found.append(p)
        except (OSError, json.JSONDecodeError):
            continue
    if not found:
        raise BudgetError(
            f"no cues for {episode} under {project.media / 'videos' / episode}: render the episode "
            f"(`uv run manim -ql scenes/{episode}.py`), pass --cues PATH, or use --estimate"
        )
    return max(found, key=lambda p: p.stat().st_mtime)


def read_cues(path: Path) -> dict:
    try:
        doc = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as e:
        raise BudgetError(f"{path}: {e}") from e
    if not isinstance(doc, dict) or not isinstance(doc.get("beats"), list):
        raise BudgetError(f"{path}: not a cues file (no `beats` list)")
    for i, c in enumerate(doc["beats"]):
        if not isinstance(c, dict) or not {"id", "kind", "start", "end"} <= set(c):
            raise BudgetError(f"{path}: cue {i + 1} needs id, kind, start and end")
        if not c["end"] >= c["start"] >= 0:
            raise BudgetError(f"{path}: cue {c['id']!r} has end before start")
    return doc


def from_cues(script: Script, cues: dict, source: str, config_wpm: float | None = None, rules: BudgetRules | None = None) -> Budget:
    """A budget from a render's cues, checked against the script."""
    got = [(c["id"], c["kind"]) for c in cues["beats"]]
    want = [(b.id, b.kind) for b in script.beats]
    if got != want:
        raise BudgetError(
            f"{source} does not match the script (stale render?): cues {[g[0] for g in got]} "
            f"vs script {[w[0] for w in want]}" + ("" if [g[0] for g in got] != [w[0] for w in want] else " (kinds differ)")
        )
    beats = [BeatTime(c["id"], c["kind"], float(c["end"]) - float(c["start"]), float(c.get("overrun", 0.0))) for c in cues["beats"]]
    wpm = float(cues.get("wpm", 0) or 0)
    b = Budget(script.episode, beats, source, wpm, rules or load_config().budget)
    if config_wpm is not None and wpm and abs(wpm - config_wpm) > 1e-9:
        b.notes.append(f"rendered at {wpm:g} wpm but config.toml says {config_wpm:g}: re-render for the current rate")
    if cues.get("mode") == "dev":
        b.notes.append("dev render (timings are the same in release)")
    return b


def from_script(script: Script, wpm: float, rules: BudgetRules | None = None) -> Budget:
    """An estimate: each beat's words at `wpm`, plus its hold (no render needed)."""
    beats = [BeatTime(b.id, b.kind, b.duration(wpm)) for b in script.beats]
    return Budget(script.episode, beats, f"estimate at {wpm:g} wpm, no render", wpm, rules or load_config().budget)


def budget(
    episode: str,
    project: Project | None = None,
    *,
    cues: Path | None = None,
    estimate: bool = False,
    wpm: float | None = None,
    rules: BudgetRules | None = None,
) -> Budget:
    project = project or Project()
    try:
        script = load(project.script(episode))
    except ScriptError as e:
        raise BudgetError(str(e)) from e
    config = load_config()
    rules = rules or config.budget
    if estimate:
        return from_script(script, wpm if wpm is not None else config.wpm, rules)
    path = Path(cues) if cues is not None else find_cues(episode, project)
    return from_cues(script, read_cues(path), str(path), config.wpm, rules)
