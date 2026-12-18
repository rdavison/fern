"""`leanvid budget`: overhead and length from cue fixtures, and the estimate path.

The cue fixtures (`fixtures/cues/*.cues.json`) are synthetic: beat timings chosen for their overhead
shares, against the script `fixtures/budget/episodes/e09/script.toml`.
"""

from __future__ import annotations

import dataclasses
import json
import shutil
from pathlib import Path

import pytest

from leanvid import cli, load_config
from conftest import SERIES_BUDGET

from leanvid.budget import (
    BeatTime,
    Budget,
    BudgetError,
    budget,
    find_cues,
    from_cues,
    read_cues,
)
from leanvid.lint import Project
from leanvid.script import load

FIXTURES = Path(__file__).parent / "fixtures"
PROJECT = Project(FIXTURES / "budget")
CUES = FIXTURES / "cues"


def run(name: str) -> Budget:
    return budget("e09", PROJECT, cues=CUES / f"{name}.cues.json", rules=SERIES_BUDGET)


def test_ok():
    b = run("ok")
    assert (b.overhead_status, b.length_status, b.ok) == ("ok", "ok", True)
    assert [x.id for x in b.beats if x.overhead] == ["recap", "model"]


def test_warn_above_ten_percent():
    b = run("warn")
    assert b.overhead_status == "warn" and b.ok
    assert 0.10 * b.total < b.overhead <= 0.15 * b.total


def test_fail_above_fifteen_percent():
    b = run("fail_pct")
    assert b.overhead_status == "fail" and not b.ok
    assert b.limit == pytest.approx(0.15 * b.total)


def test_fail_above_sixty_seconds_even_under_fifteen_percent():
    b = run("fail_cap")
    assert b.overhead < 0.15 * b.total and b.overhead > 60
    assert b.limit == 60 and b.overhead_status == "fail" and not b.ok


def test_length_window():
    b = run("short")
    assert b.overhead_status == "ok" and b.length_status == "fail" and not b.ok


LO, HI = SERIES_BUDGET.min_seconds, SERIES_BUDGET.max_seconds


@pytest.mark.parametrize("total,status", [(LO - 1, "fail"), (LO, "ok"), (HI, "ok"), (HI + 1, "fail")])
def test_length_edges(total, status):
    assert Budget("x", [BeatTime("a", "content", total)], "test", 140, SERIES_BUDGET).length_status == status


def test_window_comes_from_config(config):
    b = Budget("x", [BeatTime("a", "content", config.budget.min_seconds)], "test", 140)
    assert b.rules == config.budget and b.length_status == "ok"


def test_overhead_edges():
    # exactly 10% does not warn; exactly the limit does not fail
    assert Budget("x", [BeatTime("a", "content", 270), BeatTime("r", "recap", 30)], "t", 140, SERIES_BUDGET).overhead_status == "ok"
    assert Budget("x", [BeatTime("a", "content", 255), BeatTime("r", "recap", 45)], "t", 140, SERIES_BUDGET).overhead_status == "warn"


def test_stale_cues_fail():
    with pytest.raises(BudgetError, match="stale"):
        run("stale")


def test_kind_change_is_stale():
    script = load(PROJECT.script("e09"))
    cues = read_cues(CUES / "ok.cues.json")
    cues["beats"][0]["kind"] = "recap"
    with pytest.raises(BudgetError, match="kinds differ"):
        from_cues(script, cues, "test")


def test_rate_change_is_noted():
    script = load(PROJECT.script("e09"))
    b = from_cues(script, read_cues(CUES / "ok.cues.json"), "test", config_wpm=120)
    assert any("re-render" in n for n in b.notes)


def test_estimate_uses_the_script():
    b = budget("e09", PROJECT, estimate=True, wpm=140)
    script = load(PROJECT.script("e09"))
    assert b.total == pytest.approx(script.total(140))
    assert "estimate" in b.source


def test_find_cues_picks_the_episode(tmp_path):
    root = tmp_path
    shutil.copytree(FIXTURES / "budget" / "episodes", root / "episodes")
    d = root / "media" / "videos" / "e09" / "480p15"
    d.mkdir(parents=True)
    shutil.copy(CUES / "ok.cues.json", d / "E09.cues.json")
    other = json.loads((CUES / "ok.cues.json").read_text())
    other["episode"] = "e10"
    (d / "Other.cues.json").write_text(json.dumps(other))
    assert find_cues("e09", Project(root)) == d / "E09.cues.json"
    assert budget("e09", Project(root), rules=SERIES_BUDGET).ok


def test_no_cues(tmp_path):
    with pytest.raises(BudgetError, match="--estimate"):
        find_cues("e09", Project(tmp_path))


def test_cli(capsys, monkeypatch):
    # the CLI reads the window from config.toml; pin the series window so the user's own [budget]
    # (the README tells them to edit it) cannot change what these two episodes should do
    monkeypatch.setattr("leanvid.budget.load_config", lambda *a, **k: dataclasses.replace(load_config(env={}), budget=SERIES_BUDGET))
    assert cli.main(["budget", "e09", "--root", str(FIXTURES / "budget"), "--cues", str(CUES / "ok.cues.json")]) == 0
    assert cli.main(["budget", "e09", "--root", str(FIXTURES / "budget"), "--cues", str(CUES / "fail_pct.cues.json")]) == 1
    out = capsys.readouterr().out
    assert "PASS" in out and "FAIL" in out and "overhead" in out
