"""Shared fixtures: the demo export, and small synthetic `leanvid-export/1` documents.

`book` is the fixture export `fixtures/demo-export.dev.json`, a real export of the starter kit's
toy Lean project (`example/` in the kit), so these tests run without Lean and keep passing after
`data/export.json` is replaced by your own project's export. `tests/test_project.py` is the one file
that checks *your* files (data/export.json, episodes/, scenes/, registry/).

Synthetic documents are test inputs only. They exercise the loader and the formatters on values
chosen for their shape (digit counts, rounding edges), not on any result.
"""

from __future__ import annotations

import copy
import json
import tomllib
from pathlib import Path
from typing import Any

import pytest

from leanvid import BudgetRules, facts, load_config

FIXTURES = Path(__file__).parent / "fixtures"
DEMO_DEV = FIXTURES / "demo-export.dev.json"
DEMO_RELEASE = FIXTURES / "demo-export.release.json"
DEMO_CHECKS = FIXTURES / "demo-ReleaseChecks.lean"

ZERO = "0" * 40
STD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]

SERIES_BUDGET = BudgetRules(min_seconds=180, max_seconds=480, overhead_cap=60, overhead_fail=0.15, overhead_warn=0.10)
"""A full-length series' budget, independent of the starter config's demo-friendly floor."""


@pytest.fixture(autouse=True)
def _dev_mode(monkeypatch):
    """Run every test in dev mode, whatever `mode` the user's config.toml says or the shell exports.

    Tests that want release pass `mode` / `env` explicitly, which this does not touch.
    """
    monkeypatch.setenv("LEANVID_MODE", "dev")


def dump_toml(doc: dict) -> str:
    """TOML text for a nested dict of strings, numbers, booleans and lists of them (no writer in the stdlib)."""

    def scalar(v) -> str:
        if isinstance(v, bool):
            return "true" if v else "false"
        if isinstance(v, (int, float)):
            return repr(v)
        if isinstance(v, str):
            return json.dumps(v, ensure_ascii=False)  # a JSON string is a valid TOML basic string
        if isinstance(v, list):
            return "[" + ", ".join(scalar(x) for x in v) + "]"
        raise TypeError(f"dump_toml: cannot write {type(v).__name__}")

    def table(path: tuple[str, ...], d: dict) -> list[str]:
        out = [f"{k} = {scalar(v)}" for k, v in d.items() if not isinstance(v, dict)]
        for k, v in d.items():
            if isinstance(v, dict):
                out += ["", f"[{'.'.join((*path, k))}]", *table((*path, k), v)]
        return out

    return "\n".join(table((), doc)).lstrip("\n") + "\n"


@pytest.fixture
def config_doc() -> dict:
    """The checked-in `config.toml` parsed to a dict: edit it, then `write_config` it.

    Tests that need a modified config edit this dict instead of the file's text, so they hold for
    whatever a user has put in `[budget]`, `wpm`, `[marks]` and the rest.
    """
    return tomllib.loads(load_config(env={}).path.read_text(encoding="utf-8"))


@pytest.fixture
def write_config(tmp_path):
    """`write_config(doc)` writes a config dict to a temp `config.toml` and returns its path."""

    def write_(doc: dict) -> Path:
        path = tmp_path / "config.toml"
        path.write_text(dump_toml(doc), encoding="utf-8")
        return path

    return write_


@pytest.fixture(scope="session")
def config():
    """The checked-in config, ignoring any LEANVID_MODE in the test environment."""
    return load_config(env={})


def demo_book(mode: str = "dev"):
    """The demo export as a FactBook (no stub overlay)."""
    path = DEMO_DEV if mode == "dev" else DEMO_RELEASE
    return facts.load(mode, export_path=path, stub_path=None, config=load_config(env={}))


@pytest.fixture(scope="session")
def book():
    return demo_book("dev")


@pytest.fixture(scope="session")
def release_book():
    return demo_book("release")


def header(mode: str = "dev") -> dict[str, Any]:
    release = mode == "release"
    return {
        "schema": "leanvid-export/1",
        "mode": mode,
        "lean_rev": ZERO,
        "lean_dirty": False,
        "toolchain": "test",
        "mathlib_rev": None,
        "imports_fresh": True if release else None,
        "exporter_rev": f"{ZERO}+{ZERO}",
        "checks_sha": "a" * 40 if release else None,
        "generated_at": "2026-01-01T00:00:00Z",
        "parts": [
            {
                "label": "test",
                "groups": ["test"],
                "imports": [],
                "lean_rev": ZERO,
                "head_rev": ZERO,
                "lean_dirty": False,
                "toolchain": "test",
                "imports_fresh": True if release else None,
                "generated_at": "2026-01-01T00:00:00Z",
            }
        ],
        "facts": [],
    }


def _base(key: str) -> dict[str, Any]:
    return {
        "key": key,
        "decl": "Test.decl",
        "module": "Test",
        "olean_fresh": True,
        "elapsed_ms": 0,
        "concepts": [],
    }


def eval_fact(key: str, type_: str, dec: Any, provenance: str = "evaluation") -> dict[str, Any]:
    return {
        **_base(key),
        "provenance": provenance,
        "roles": None,
        "expr": "test",
        "statement": None,
        "value": {"type": type_, "dec": dec},
        "check": "eval",
        "method": "evalExpr",
        "check_decl": None,
        "axioms": None,
        "tier": "unchecked",
    }


def kernel_fact(key: str, type_: str, dec: Any) -> dict[str, Any]:
    return {
        **eval_fact(key, type_, dec),
        "check": "kernel",
        "method": "rfl",
        "check_decl": f"LeanVidRelease.fact_{key}",
        "axioms": list(STD_AXIOMS),
        "tier": "K",
    }


def theorem_fact(key: str, roles: dict[str, tuple[str, Any]], tier: str = "K") -> dict[str, Any]:
    axioms = list(STD_AXIOMS)
    if tier == "N":
        axioms.append(f"{key}._native.native_decide.ax_1_1")
    return {
        **_base(key),
        "provenance": "theorem-role",
        "roles": {name: {"type": t, "dec": d} for name, (t, d) in roles.items()},
        "expr": None,
        "statement": f"statement of {key}",
        "value": None,
        "check": "theorem",
        "method": "statement-literal",
        "check_decl": None,
        "axioms": axioms,
        "tier": tier,
    }


def stub_fact(key: str, value: tuple[str, Any] | None = None) -> dict[str, Any]:
    return {
        **_base(key),
        "provenance": "evaluation",
        "roles": None,
        "expr": "stub",
        "statement": None,
        "value": None if value is None else {"type": value[0], "dec": value[1]},
        "check": "stub",
        "method": "hand-stub",
        "check_decl": None,
        "axioms": None,
        "tier": "unchecked",
    }


def doc_with(records: list[dict[str, Any]], mode: str = "dev") -> dict[str, Any]:
    doc = header(mode)
    doc["facts"] = copy.deepcopy(records)
    return doc


def write(path: Path, doc: dict[str, Any]) -> Path:
    path.write_text(json.dumps(doc), encoding="utf-8")
    return path


@pytest.fixture
def make_book(tmp_path, config):
    """Build a FactBook from records (or a whole document), written to a temp file."""
    counter = iter(range(10**6))

    def make(records_or_doc, mode: str = "dev", stub: dict | None = None):
        doc = records_or_doc if isinstance(records_or_doc, dict) else doc_with(records_or_doc, mode)
        n = next(counter)
        export = write(tmp_path / f"export{n}.json", doc)
        stub_path = write(tmp_path / f"stub{n}.json", stub) if stub is not None else None
        return facts.load(mode, export_path=export, stub_path=stub_path, config=config)

    return make


@pytest.fixture
def nat(make_book):
    """A Fact with the given integer value (Nat, or Int when negative)."""

    def make(v: int):
        t = "Int" if v < 0 else "Nat"
        return make_book([eval_fact("n", t, str(v))])["n"]

    return make
