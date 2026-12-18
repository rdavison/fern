"""notation (glyphs) and config (mode, release refusals, budget, display)."""

from __future__ import annotations

import copy

import pytest

from leanvid import MODES, ConfigError, load_config, notation
from leanvid.facts import NotAFact

# --- notation -------------------------------------------------------------------------------------


def test_superscripts_and_subscripts():
    assert notation.superscript("18") == "¹⁸"
    assert notation.superscript("-3") == "⁻³"
    assert notation.subscript("12") == "₁₂"
    assert notation.power("2", "30") == "2³⁰"
    with pytest.raises(ValueError):
        notation.superscript("x")


def test_glyph_helpers():
    assert notation.times("3!", "6!") == "3! × 6!"
    assert notation.divide("a", "b") == "a ÷ b"
    assert notation.card("G") == "|G|"
    assert notation.set_of(["a", "b"]) == "{a, b}"
    assert notation.perm_arrow("q", "a") == "q ↦ a"
    assert notation.choose("n", "k") == "C(n, k)"
    assert notation.factorial_of("n") == "n!"
    assert notation.MINUS == "−"


def test_notation_refuses_numbers():
    with pytest.raises(NotAFact):
        notation.times(3, 6)
    with pytest.raises(NotAFact):
        notation.power("2", 30)


# --- config ---------------------------------------------------------------------------------------


def test_checked_in_config_loads(config):
    """Whatever the user has set, the file loads, and what loads is internally consistent."""
    assert config.mode in MODES
    assert config.wpm > 0
    assert config.profile == config.render[config.mode]
    assert set(config.render) == set(MODES)
    assert all(len(p.resolution) == 2 and p.fps > 0 for p in config.render.values())
    assert set(config.marks) == {"dev", "stub"} and all(config.marks.values())
    assert {"eval", "cached", "stub"} <= config.release.refuse_checks
    assert {"unchecked", "other"} <= config.release.refuse_tiers
    assert config.budget.min_seconds <= config.budget.max_seconds
    assert isinstance(config.trim_namespaces, tuple)


def test_env_overrides_mode():
    assert load_config(env={"LEANVID_MODE": "release"}).mode == "release"
    assert load_config(env={"LEANVID_MODE": "dev"}).mode == "dev"
    with pytest.raises(ConfigError):
        load_config(env={"LEANVID_MODE": "preview"})


def test_a_round_trip_through_the_toml_writer_changes_nothing(config_doc, write_config):
    """The helper the config tests edit through: parse, write, load gives the same Config."""
    assert load_config(write_config(config_doc), env={}).budget == load_config(env={}).budget
    assert load_config(write_config(config_doc), env={}).release == load_config(env={}).release


def _release(doc: dict) -> dict:
    return doc["release"]


@pytest.mark.parametrize(
    "edit",
    [
        lambda d: _release(d).update(refuse_checks=[c for c in _release(d)["refuse_checks"] if c != "stub"]),
        lambda d: _release(d).update(refuse_tiers=[t for t in _release(d)["refuse_tiers"] if t != "unchecked"]),
        lambda d: _release(d).update(require_olean_fresh=False),
        lambda d: _release(d).update(require_imports_fresh=False),
        lambda d: _release(d).pop("refuse_stub_file"),
    ],
    ids=["drop-stub-check", "drop-unchecked-tier", "flag-false", "imports-flag-false", "flag-missing"],
)
def test_config_cannot_loosen_release(config_doc, write_config, edit):
    edit(config_doc)
    with pytest.raises(ConfigError):
        load_config(write_config(config_doc), env={})


def test_config_may_add_refusals(config_doc, write_config):
    _release(config_doc)["refuse_tiers"] = [*_release(config_doc)["refuse_tiers"], "N"]
    assert "N" in load_config(write_config(config_doc), env={}).release.refuse_tiers


def test_config_rejects_bad_mode(config_doc, write_config):
    config_doc["mode"] = "draft"
    with pytest.raises(ConfigError):
        load_config(write_config(config_doc), env={})


def test_config_rejects_a_bad_budget(config_doc, write_config):
    """Independent of the budget the user chose: each case breaks one rule from a valid start."""
    base = copy.deepcopy(config_doc)

    def bad(**changes):
        doc = copy.deepcopy(base)
        doc["budget"].update(changes)
        return write_config(doc)

    with pytest.raises(ConfigError, match="budget"):
        load_config(bad(min_seconds=200, max_seconds=100), env={})  # window the wrong way round
    with pytest.raises(ConfigError, match="budget"):
        load_config(bad(overhead_warn="lots"), env={})
    with pytest.raises(ConfigError, match="budget"):
        load_config(bad(overhead_cap=-1), env={})
    doc = copy.deepcopy(base)
    del doc["budget"]["max_seconds"]
    with pytest.raises(ConfigError, match="budget"):
        load_config(write_config(doc), env={})


@pytest.mark.parametrize("min_s, max_s", [(120, 180), (0, 1), (15, 15), (180, 480)])
def test_any_valid_budget_window_loads(config_doc, write_config, min_s, max_s):
    config_doc["budget"].update(min_seconds=min_s, max_seconds=max_s)
    b = load_config(write_config(config_doc), env={}).budget
    assert (b.min_seconds, b.max_seconds) == (min_s, max_s)
