"""`LeanCard`: a sum handed to Lean, the proof checker, with its steps re-checked one at a time.

The card shows what Lean was asked to accept: a header, optionally the theorem's own statement (the
fact's `statement`, namespaces trimmed), one row per step and a total. `check()` walks the rows in
order and marks each one: a tick when the step follows, a cross when it does not. At the first
cross the card stops and is stamped "refused"; if every step follows, the total is ticked and the
card is stamped "accepted". That is all a proof checker does.

A row is `(left, claimed, true)`:

- `left`: a mobject naming the step;
- `claimed`: the Fact written on the row, or None for a row that shows no number;
- `true`: the Fact Lean computes for that step. A row follows when nothing is claimed or the
  claimed fact equals the true one.

Every number is a Fact. When every row carries a true fact, they must add up to `total`, or the
card refuses to draw (`CardError`). A slip is shown by building the card
right and then `swap_numbers(i, j)`: the claimed numbers trade rows, the total still adds up, and
`check()` refuses. Swapping back and checking again accepts.

Marks and stamps are built with the card and kept invisible, so `check()` and `clear()` only
change opacities and compose with anything (no mobject joins or leaves the scene).
"""

from __future__ import annotations

import re
from typing import Sequence

from manim import (
    DOWN,
    LEFT,
    RIGHT,
    UP,
    AnimationGroup,
    Line,
    Mobject,
    MoveToTarget,
    RoundedRectangle,
    VGroup,
    VMobject,
)

from leanvid import load_config, theme
from leanvid.facts import Fact, NotAFact
from leanvid.script import format_fact

__all__ = ["CardError", "LeanCard", "statement_text"]

ROW_PITCH = 0.42  # distance between row centres, scene units
PAD = 0.3  # card wall to its contents, scene units
COL_GAP = 0.6  # gap between a row's left part and its number column, scene units
MARK_GAP = 0.35  # gap between the number column and the mark column, scene units
MARK = 0.24  # side of a tick or cross, scene units
MARK_STROKE = 5  # tick and cross stroke width
HEADER_GAP = 0.18  # header to statement, and statement to rows, scene units
RULE_GAP = 0.14  # last row to the rule, and rule to the total, scene units
STAMP_GAP = 0.35  # total to the stamp, scene units
STAMP_PAD = 0.12  # stamp text to its border, scene units
CORNER = 0.18  # card corner radius, scene units
FILL_OPACITY = 0.9  # card fill opacity, so it reads over anything behind it
STATEMENT_SIZE = 16  # font size of the statement line



class CardError(Exception):
    """Rows that disagree with the total, or a claimed number with nothing to check it against."""


def statement_text(f: Fact, trim: tuple[str, ...] | None = None) -> str:
    """A fact's Lean statement on one line, namespaces and coercion arrows trimmed for display.

    `trim` defaults to `config.toml`'s `[display] trim_namespaces`."""
    s = f.statement
    if not s:
        raise CardError(f"{f.ref} has no statement")
    for ns in trim if trim is not None else load_config().trim_namespaces:
        s = s.replace(ns, "")
    s = s.replace("↑", "")
    return re.sub(r"\s+", " ", s).strip()


def _tick(color: str) -> VMobject:
    m = VMobject(stroke_color=color, stroke_width=MARK_STROKE)
    # a tick in a unit square: down to the elbow, then up to the far corner (shape constants)
    m.set_points_as_corners([LEFT * 0.5 + UP * 0.05, LEFT * 0.12 + DOWN * 0.4, RIGHT * 0.5 + UP * 0.45])
    return m.scale(MARK)


def _cross(color: str) -> VGroup:
    a = Line(LEFT * 0.45 + UP * 0.45, RIGHT * 0.45 + DOWN * 0.45, stroke_color=color, stroke_width=MARK_STROKE)
    b = Line(LEFT * 0.45 + DOWN * 0.45, RIGHT * 0.45 + UP * 0.45, stroke_color=color, stroke_width=MARK_STROKE)
    return VGroup(a, b).scale(MARK)


def _hide(m: Mobject) -> Mobject:
    m.set_stroke(opacity=0)
    m.set_fill(opacity=0)
    return m


class _Row:
    def __init__(self, left: Mobject, claimed: Fact | None, true: Fact | None, number: Mobject | None):
        self.left, self.claimed, self.true, self.number = left, claimed, true, number
        self.tick: Mobject | None = None
        self.cross: Mobject | None = None

    @property
    def follows(self) -> bool:
        if self.claimed is None:
            return True
        return self.claimed.value == self.true.value  # type: ignore[union-attr]


class LeanCard(VGroup):
    """Parts: `frame`, `header`, `statement` (or None), `lefts`, `numbers`, `rule`, `total_label`,
    `total`, `body_parts` (frame, header, statement, rule, total label), and the hidden `marks`,
    `accepted`, `refused`."""

    def __init__(
        self,
        rows: Sequence[tuple[Mobject, Fact | None, Fact | None]],
        total: Fact,
        *,
        title: str = "Lean",
        subtitle: str | None = None,
        statement: Fact | None = None,
        total_label: str = "total",
        style: str = "rounded",
        total_style: str | None = None,
        size: str | int = "small",
        width: float | None = None,
    ):
        super().__init__()
        if not isinstance(total, Fact) or not all(
            (c is None or isinstance(c, Fact)) and (t is None or isinstance(t, Fact)) for _, c, t in rows
        ):
            raise NotAFact("LeanCard takes Facts (or None) for its rows and a Fact for its total")
        if any(c is not None and t is None for _, c, t in rows):
            raise CardError("a row claims a number with no true fact to check it against")
        trues = [t for _, _, t in rows]
        if rows and all(t is not None for t in trues) and sum(t.value for t in trues) != total.value:  # type: ignore[union-attr]
            raise CardError(f"the rows {[t.ref for t in trues]} do not add up to {total.ref}")
        self.total_fact = total

        # header and statement
        name = theme.mono(title, "body", theme.TEXT, weight="BOLD")
        self.header = VGroup(name)
        if subtitle:
            self.header.add(theme.text(subtitle, size, theme.MUTED).next_to(name, RIGHT, buff=0.25).align_to(name, DOWN))
        self.statement = theme.mono(statement_text(statement), STATEMENT_SIZE, theme.MUTED) if statement is not None else None

        # rows: left part left-aligned, numbers right-aligned in one column, marks after them
        self.rows: list[_Row] = []
        lefts, numbers = VGroup(), VGroup()
        for left, claimed, true in rows:
            num = theme.text(format_fact(claimed, style), size) if claimed is not None else None
            self.rows.append(_Row(left, claimed, true, num))
            lefts.add(left)
            if num is not None:
                numbers.add(num)
        self.total_label = theme.text(total_label, size, theme.MUTED)
        self.total = theme.text(format_fact(total, total_style or style), size, weight="BOLD")
        left_w = max([m.width for m in lefts] + [self.total_label.width])
        num_w = max([m.width for m in numbers] + [self.total.width])
        x_num = left_w + COL_GAP + num_w  # right edge of the number column, from the left edge
        x_mark = x_num + MARK_GAP + MARK / 2  # centre of the mark column
        inner_w = x_mark + MARK / 2
        if self.statement is not None and self.statement.width > inner_w:
            # the statement may run wider than the rows: shrink it to the rows' width, but no less
            # legible than this fraction of its size, and widen the card for the rest
            self.statement.scale(max(inner_w / self.statement.width, 0.8))  # layout constant: legibility floor
        if width is not None:
            inner_w = max(inner_w, width - 2 * PAD)
        inner_w = max(inner_w, self.header.width, self.statement.width if self.statement is not None else 0.0)

        y = 0.0
        self.header.move_to([0, 0, 0]).align_to([0, y, 0], UP).align_to([0, 0, 0], LEFT)
        y = self.header.get_bottom()[1] - HEADER_GAP
        if self.statement is not None:
            self.statement.align_to([0, y, 0], UP).align_to([0, 0, 0], LEFT)
            y = self.statement.get_bottom()[1] - HEADER_GAP
        self.marks = VGroup()
        for r in self.rows:
            yc = y - ROW_PITCH / 2
            r.left.move_to([0, yc, 0]).align_to([0, 0, 0], LEFT)
            if r.number is not None:
                r.number.move_to([0, yc, 0]).align_to([x_num, 0, 0], RIGHT)
            r.tick = _hide(_tick(theme.TEXT).move_to([x_mark, yc, 0]))
            r.cross = _hide(_cross(theme.ACCENT).move_to([x_mark, yc, 0]))
            self.marks.add(r.tick, r.cross)
            y -= ROW_PITCH
        self.rule = Line([0, y - RULE_GAP, 0], [x_num, y - RULE_GAP, 0], stroke_color=theme.MUTED, stroke_width=2)
        yt = y - 2 * RULE_GAP - ROW_PITCH / 2
        self.total_label.move_to([0, yt, 0]).align_to([0, 0, 0], LEFT)
        self.total.move_to([0, yt, 0]).align_to([x_num, 0, 0], RIGHT)
        self.total_tick = _hide(_tick(theme.TEXT).move_to([x_mark, yt, 0]))
        self.marks.add(self.total_tick)
        self.accepted = self._stamp("accepted", theme.TEXT, yt)
        self.refused = self._stamp("refused", theme.ACCENT, yt)
        self.lefts, self.numbers = lefts, numbers

        body = VGroup(self.header, *([self.statement] if self.statement is not None else []), lefts, numbers, self.rule, self.total_label, self.total, self.marks, self.accepted, self.refused)
        bottom = min(body.get_bottom()[1], self.accepted.get_bottom()[1])
        w = inner_w + 2 * PAD
        h = (0 - bottom) + 2 * PAD
        self.frame = RoundedRectangle(
            corner_radius=CORNER, width=w, height=h, stroke_color=theme.MUTED, stroke_width=2, fill_color=theme.BG, fill_opacity=FILL_OPACITY
        )
        self.frame.move_to([inner_w / 2, bottom / 2, 0])  # centred on the contents
        self.add(self.frame, body)
        self.body_parts = VGroup(self.frame, self.header, *([self.statement] if self.statement is not None else []), self.rule, self.total_label)
        """Everything but the rows' left parts, numbers, total and the hidden marks (for building the card in)."""

    def _stamp(self, word: str, color: str, y_total: float) -> VGroup:
        t = theme.text(word, "body", color, weight="BOLD")
        border = RoundedRectangle(
            corner_radius=CORNER / 2, width=t.width + 2 * STAMP_PAD, height=t.height + 2 * STAMP_PAD, stroke_color=color, stroke_width=3, fill_opacity=0
        )
        stamp = VGroup(border, t.move_to(border))
        stamp.move_to([0, y_total - ROW_PITCH / 2 - STAMP_GAP - stamp.height / 2, 0]).align_to([0, 0, 0], LEFT)
        return _hide(stamp)

    # --- queries ---------------------------------------------------------------------------------

    @property
    def follows(self) -> bool:
        return all(r.follows for r in self.rows)


    # --- animations ------------------------------------------------------------------------------

    def check(self, per_row: float = 0.3, stamp_time: float = 0.6) -> AnimationGroup:
        """Mark the rows in turn. Stop at the first step that does not follow and stamp "refused";
        otherwise tick the total and stamp "accepted"."""
        steps = []
        for r in self.rows:
            mark = r.tick if r.follows else r.cross
            steps.append(mark.animate(run_time=per_row).set_stroke(opacity=1))
            if not r.follows:
                steps.append(self._reveal(self.refused, stamp_time))
                return AnimationGroup(*steps, lag_ratio=1)
        steps.append(self.total_tick.animate(run_time=per_row).set_stroke(opacity=1))
        steps.append(self._reveal(self.accepted, stamp_time))
        return AnimationGroup(*steps, lag_ratio=1)

    def clear(self, run_time: float = 0.4) -> AnimationGroup:
        """Hide every mark and stamp."""
        return AnimationGroup(
            *[m.animate.set_stroke(opacity=0) for m in self.marks],
            self.accepted.animate.set_stroke(opacity=0).set_fill(opacity=0),
            self.refused.animate.set_stroke(opacity=0).set_fill(opacity=0),
            run_time=run_time,
        )

    @staticmethod
    def _reveal(stamp: VGroup, run_time: float) -> AnimationGroup:
        border, word = stamp
        return AnimationGroup(border.animate.set_stroke(opacity=1), word.animate.set_fill(opacity=1), run_time=run_time)

    def swap_numbers(self, i: int, j: int, run_time: float = 1.0) -> AnimationGroup:
        """Rows i and j trade their claimed numbers (a slip, or putting it right)."""
        a, b = self.rows[i], self.rows[j]
        if a.number is None or b.number is None:
            raise CardError("only rows with numbers can trade them")
        ya, yb = a.number.get_center()[1], b.number.get_center()[1]
        right = a.number.get_right()[0]  # the number column's right edge
        a.number.generate_target()
        b.number.generate_target()
        a.number.target.move_to([0, yb, 0]).align_to([right, 0, 0], RIGHT)
        b.number.target.move_to([0, ya, 0]).align_to([right, 0, 0], RIGHT)
        a.number, b.number = b.number, a.number
        a.claimed, b.claimed = b.claimed, a.claimed
        arc = 1.2  # radians of the swap's path, so the numbers pass each other
        return AnimationGroup(
            MoveToTarget(b.number, path_arc=arc), MoveToTarget(a.number, path_arc=arc), run_time=run_time
        )
