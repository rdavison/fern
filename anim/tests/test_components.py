"""The generic components: each draws Facts, refuses a picture its facts contradict, and obeys the
source rules (no LaTeX, no literal ranges, every layout constant commented)."""

from __future__ import annotations

import re

import pytest
from conftest import eval_fact
from manim import Square

from leanvid import ANIM, fmt, theme
from leanvid.components import (
    BigNumber,
    BracketError,
    Caption,
    CardError,
    DotStrip,
    FactorStrip,
    LeanCard,
    NumberLadder,
    OpenBracket,
    StripError,
    StripRow,
    TheoremCard,
    statement_text,
)
from leanvid.components.factor_strip import StripError as FactorError
from leanvid.facts import NotAFact
from leanvid.layout import SlotManager


def test_big_number_formats_a_fact(book):
    f = book["handshakes_eleven"]
    n = BigNumber(f, "digits", label="handshakes")
    assert n.number.text == fmt.digits(f)
    n.restyle("rounded")
    assert n.style == "rounded"
    with pytest.raises(NotAFact):
        BigNumber(42)  # type: ignore[arg-type]


def test_caption_swap_keeps_one_caption():
    sm = SlotManager()
    cap = Caption(sm)
    cap.show("first")
    cap.show("a much longer second caption that should still fit in the band without spilling over")
    assert len(sm.items("caption")) == 1
    cap.clear()
    assert sm.items("caption") == []


def test_theorem_card_shows_the_tier(book):
    k = TheoremCard(book["handshakes_ten"])
    n = TheoremCard(book["handshakes_big"])
    assert k.header.text == "handshakes_ten"
    assert k.badge[1].original_text != n.badge[1].original_text
    assert "Demo." not in statement_text(book["two_mul_handshakes"], trim=("Demo.",))
    with pytest.raises(NotAFact):
        TheoremCard("handshakes_ten")  # type: ignore[arg-type]


def test_statement_text_needs_a_statement(book):
    with pytest.raises(CardError):
        statement_text(book["handshakes_eleven"], trim=())


def test_lean_card_rows_must_add_up(make_book):
    b = make_book([eval_fact("a", "Nat", "2"), eval_fact("b", "Nat", "3"), eval_fact("t", "Nat", "5"), eval_fact("x", "Nat", "6")])
    card = LeanCard([(Square(0.2), b["a"], b["a"]), (Square(0.2), b["b"], b["b"])], b["t"])
    assert card.follows
    card.swap_numbers(0, 1)
    assert not card.follows
    with pytest.raises(CardError, match="add up"):
        LeanCard([(Square(0.2), b["a"], b["a"])], b["x"])
    with pytest.raises(CardError):
        LeanCard([(Square(0.2), b["a"], None)], b["a"])


def test_factor_strip_multiplies_facts(make_book):
    b = make_book([eval_fact("three", "Nat", "3"), eval_fact("two", "Nat", "2"), eval_fact("six", "Nat", "6"), eval_fact("twelve", "Nat", "12")])
    strip = FactorStrip([StripRow("a row", [(b["three"], "digits"), (b["two"], "digits")], (b["six"], "digits"))])
    assert strip.totals[0].text == fmt.digits(b["six"])
    FactorStrip([StripRow("factorials", [(b["three"], "factorial"), (b["two"], "digits")], (b["twelve"], "digits"))])
    with pytest.raises(FactorError):
        FactorStrip([StripRow("wrong", [(b["three"], "digits")], (b["six"], "digits"))])


def test_dot_strip_counts_its_list(book, make_book):
    xs = book["handshakes_up_to"]
    count = make_book([eval_fact("n", "Nat", str(len(xs.value)))])["n"]
    strip = DotStrip(xs, count, width=6, height=2)
    assert len(strip.dots) == len(xs)
    assert xs.value[strip.lone] == min(xs.value)
    wrong = make_book([eval_fact("n", "Nat", str(len(xs.value) + 1))])["n"]
    with pytest.raises(StripError):
        DotStrip(xs, wrong, width=6, height=2)


def test_number_ladder_places_rungs_by_value(book):
    top = book.fact("handshakes_ten", "value")
    ladder = NumberLadder(top)
    lo, hi = ladder.point(book["handshakes_up_to"][3]), ladder.point(top)
    assert lo[1] < hi[1]
    with pytest.raises(NotAFact):
        NumberLadder(45)  # type: ignore[arg-type]


def test_open_bracket_checks_its_facts(make_book):
    b = make_book([eval_fact("best", "Nat", "10"), eval_fact("bound", "Nat", "13"), eval_fact("gap", "Nat", "3"), eval_fact("bad", "Nat", "4")])
    labels = dict(best_label="ours", bound_label="any other", gap_label="gap", ray_label="the rest")
    OpenBracket(b["best"], b["bound"], b["gap"], **labels)
    with pytest.raises(BracketError):
        OpenBracket(b["best"], b["bound"], b["bad"], **labels)
    with pytest.raises(BracketError):
        OpenBracket(b["bound"], b["best"], b["gap"], **labels)


def test_tier_colours_cover_every_tier():
    assert set(theme.TIER_COLOR) == set(theme.TIER_DASH) == {"K", "N", "unchecked", "other"}


# --- source rules -------------------------------------------------------------------------------

SOURCES = [ANIM / "leanvid" / name for name in ("script.py", "beat.py", "layout.py", "theme.py")] + sorted(
    (ANIM / "leanvid" / "components").glob("*.py")
) + sorted((ANIM / "scenes").glob("*.py"))


def _lines(pat):
    return [f"{p.name}:{i}: {line}" for p in SOURCES for i, line in enumerate(p.read_text().splitlines(), 1) if pat.search(line)]


def test_no_banned_mobjects():
    assert _lines(re.compile(r"MathTex|Tex\(|DecimalNumber|Integer\(|Matrix|BulletedList|Title\(|Brace|\bTable\(")) == []


def test_no_range_over_a_literal():
    assert _lines(re.compile(r"range\(\s*\d")) == []


def test_every_module_level_number_is_commented():
    """Layout constants (`NAME = 0.5`) carry a comment saying what they are."""
    pat = re.compile(r"^[A-Z_]+ = [-\d.(][^#]*$")
    hits = [
        f"{p.name}:{i}: {line}"
        for p in SOURCES
        for i, line in enumerate(p.read_text().splitlines(), 1)
        if pat.match(line) and re.search(r"\d", line)
    ]
    assert hits == []
