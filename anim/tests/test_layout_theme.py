"""SlotManager overlap refusal, LabelledRows, and theme helpers."""

from __future__ import annotations

import pytest
from manim import LEFT, RIGHT, Rectangle, Square

from leanvid import theme
from leanvid.facts import NotAFact
from leanvid.layout import SLOTS, Box, LabelledRows, LayoutError, SlotManager, box_of


def test_default_slots_are_disjoint_and_on_screen():
    SlotManager()  # raises if two slots overlap
    for b in SLOTS.values():
        assert -7.11 < b.x0 < b.x1 < 7.11 and -4 < b.y0 < b.y1 < 4


def test_overlapping_slot_definitions_are_refused():
    with pytest.raises(LayoutError, match="overlap"):
        SlotManager({"a": Box(0, 2, 0, 2), "b": Box(1, 3, 1, 3)})


def test_place_shrinks_to_fit_and_never_enlarges():
    sm = SlotManager()
    big = Rectangle(width=40, height=1)
    sm.place("title", big)
    assert sm.box("title").contains(box_of(big))
    small = Square(side_length=0.1)
    sm.place("main", small)
    assert small.width == pytest.approx(0.1)


def test_two_items_in_one_slot_that_overlap_are_refused():
    sm = SlotManager()
    sm.place("main", Square(1))
    with pytest.raises(LayoutError, match="overlaps"):
        sm.place("main", Square(1))


def test_items_side_by_side_are_fine():
    sm = SlotManager()
    main = sm.box("main")
    left = Box(main.x0, 0, main.y0, main.y1)
    right = Box(0, main.x1, main.y0, main.y1)
    sm.place("main", Square(1), within=left)
    sm.place("main", Square(1), within=right)
    assert len(sm.items("main")) == 2


def test_claim_outside_the_slot_is_refused():
    sm = SlotManager()
    sq = Square(1).move_to([0, 3.9, 0])  # straddles title and mark
    with pytest.raises(LayoutError, match="leaves slot"):
        sm.claim("main", sq)


def test_unfitted_item_crossing_into_another_slot_is_refused():
    sm = SlotManager()
    tall = Rectangle(width=1, height=6)
    with pytest.raises(LayoutError):
        sm.place("main", tall, fit=False)


def test_over_allows_a_deliberate_overlap_and_release_frees_space():
    sm = SlotManager()
    base = sm.place("main", Square(2))
    arrow = Square(1)
    sm.place("main", arrow, over=base)
    sm.release(arrow)
    with pytest.raises(LayoutError):
        sm.place("main", Square(1))  # still overlaps base
    sm.release(base)
    sm.place("main", Square(1))


def test_a_mobject_cannot_be_placed_twice():
    sm = SlotManager()
    sq = sm.place("main", Square(1))
    with pytest.raises(LayoutError, match="already placed"):
        sm.claim("main", sq)


def test_check_catches_a_moved_item():
    sm = SlotManager()
    a = sm.place("main", Square(1), within=Box(-6, -2, -2, 2))
    b = sm.place("main", Square(1), within=Box(2, 6, -2, 2))
    sm.check()
    b.move_to(a)
    with pytest.raises(LayoutError):
        sm.check()


def test_swap_releases_the_old_item():
    sm = SlotManager()
    old = theme.text("first", "caption")
    sm.place("caption", old)
    new = theme.text("second", "caption")
    anim = sm.swap(old, new, "caption")
    assert anim is not None
    assert sm.items("caption") == [new]


def test_labelled_rows_align_labels_right_and_contents_left():
    rows = LabelledRows([("a", Square(0.3)), ("longer label", Square(0.5)), ("mid", Rectangle(width=2, height=0.2))])
    rights = {round(lab.get_right()[0], 6) for lab in rows.labels}
    lefts = {round(c.get_left()[0], 6) for c in rows.contents}
    assert len(rights) == 1 and len(lefts) == 1
    assert min(lefts) > max(rights)
    tops = [r.get_center()[1] for r in rows.rows]
    assert tops == sorted(tops, reverse=True)


def test_fit_align_edges():
    sm = SlotManager()
    box = sm.box("caption")
    sq = sm.fit(Square(0.2), box, align=LEFT)
    assert box_of(sq).x0 == pytest.approx(box.x0)
    sq = sm.fit(Square(0.2), box, align=RIGHT)
    assert box_of(sq).x1 == pytest.approx(box.x1)


# --- theme --------------------------------------------------------------------------------------


def test_palette_is_okabe_ito():
    okabe_ito = {"#000000", "#E69F00", "#56B4E9", "#009E73", "#F0E442", "#0072B2", "#D55E00", "#CC79A7"}
    roles = {theme.ACCENT, theme.SECONDARY, *(c for t, c in theme.TIER_COLOR.items() if t != "unchecked")}
    assert roles <= okabe_ito


def test_dash_channel_marks_what_colour_marks():
    assert theme.TIER_DASH["K"] != theme.TIER_DASH["N"] != theme.TIER_DASH["unchecked"]
    assert theme.TIER_COLOR["K"] != theme.TIER_COLOR["N"]
    line = Rectangle(width=2, height=1)
    assert theme.dashed(line, "solid") is line
    assert theme.dashed(line, "dashed") is not line


def test_scale_takes_facts_only(book, nat):
    full = book.fact("handshakes_big", "value")
    assert theme.scale(full, full=full, length=3.0) == pytest.approx(3.0)
    half = nat(full.value // 2)
    assert theme.scale(half, full=full, length=4.0) == pytest.approx(2.0)
    assert 0 < theme.scale(book["handshakes_eleven"], full=full, length=1.0, log=True) < 1
    with pytest.raises(NotAFact):
        theme.scale(5, full=full, length=1.0)  # type: ignore[arg-type]


def test_fonts_resolve_to_names():
    sans, mono = theme.register_fonts()
    assert sans == theme.SANS and mono == theme.MONO
    assert sans and mono
