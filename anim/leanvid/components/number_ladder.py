"""`NumberLadder`: a vertical number line for bills, with rungs, an upper-bound marker and a floor.

The axis runs up from zero. Heights are `theme.scale(fact, full=top, length=...)`, so every rung
is a Fact placed linearly; zero itself is never labelled (it is not a fact). The parts:

- `rung(fact, name)`: a tick across the axis, the number and a name to its right;
- `upper(rung, label)`: an arrow on the left pointing at a rung, labelled (the upper bound);
  `move_upper(marker, rung)` slides it to another rung;
- `floor(label)`: a dashed line across the foot of the axis with a question mark and its label;
- `span(low, high)`: a stretch of the axis, drawn over it (e.g. from the foot up to a rung).
  It marks no number: the floor is drawn as *not known yet*, and nothing is drawn as a floor
  under any rung.

Rungs, markers and the floor are separate mobjects placed against the axis where it stands now,
so build them after the ladder is placed (and scaled) in its slot.
"""

from __future__ import annotations

import numpy as np
from manim import DOWN, LEFT, RIGHT, UP, AnimationGroup, Arrow, DashedLine, Line, Mobject, VGroup

from leanvid import theme
from leanvid.facts import Fact, NotAFact
from leanvid.script import format_fact

__all__ = ["NumberLadder"]

LENGTH = 4.2  # axis length from zero to the top fact, scene units (before any slot fit)
HEADROOM = 0.25  # axis drawn past the top fact, scene units
TICK = 0.32  # rung tick width, scene units
NAME_GAP = 0.18  # tick to number, and number to name, scene units
ARROW_LEN = 0.6  # upper-bound arrow length, scene units
ARROW_GAP = 0.12  # arrow tip to the axis, scene units
LABEL_GAP = 0.12  # arrow tail to its label, scene units
FLOOR_LEFT = 0.3  # how far the dashed floor reaches left of the axis, scene units
FLOOR_REACH = 1.9  # how far it reaches right of the axis (the rungs' side), scene units
FLOOR_LABEL_GAP = 0.12  # floor line to its label below, scene units
MARK_GAP = 0.15  # floor label to its question mark, scene units
DASH = 0.12  # dash length of the floor, scene units


class NumberLadder(VGroup):
    """Parts: `axis`. Build rungs and markers with the methods below."""

    def __init__(self, top: Fact, *, length: float = LENGTH, color: str = theme.MUTED):
        super().__init__()
        if not isinstance(top, Fact):
            raise NotAFact(f"NumberLadder takes a Fact for its top, not {type(top).__name__}")
        self.top, self.length = top, length
        self.axis = Line(np.zeros(3), UP * (length + HEADROOM), stroke_color=color, stroke_width=3)
        self.add(self.axis)

    # --- geometry --------------------------------------------------------------------------------

    @property
    def _k(self) -> float:
        """Scene units per unscaled unit: the ladder may have been shrunk to fit its slot."""
        return self.axis.get_length() / (self.length + HEADROOM)

    def foot(self) -> np.ndarray:
        """The axis' zero point."""
        return self.axis.get_start()

    def point(self, fact: Fact) -> np.ndarray:
        """Where `fact` sits on the axis."""
        return self.foot() + UP * self._k * theme.scale(fact, full=self.top, length=self.length)

    # --- parts -----------------------------------------------------------------------------------

    def rung(self, fact: Fact, name: str, *, style: str = "rounded", color: str = theme.TEXT, size: str | int = "small") -> VGroup:
        """A tick at `fact`, its number and `name` to the right."""
        p = self.point(fact)
        tick = Line(p + LEFT * TICK / 2, p + RIGHT * TICK / 2, stroke_color=color, stroke_width=4)
        num = theme.text(format_fact(fact, style), size, color)
        lab = theme.text(name, size, theme.MUTED)
        num.next_to(tick, RIGHT, buff=NAME_GAP)
        lab.next_to(num, RIGHT, buff=NAME_GAP)
        g = VGroup(tick, num, lab)
        g.fact = fact
        return g

    def upper(self, rung: VGroup, label: str, color: str = theme.ACCENT) -> VGroup:
        """An arrow from the left pointing at `rung`, with `label` before it."""
        p = self.point(rung.fact)
        tip = p + LEFT * (TICK / 2 + ARROW_GAP)
        arrow = Arrow(tip + LEFT * ARROW_LEN, tip, buff=0, color=color, stroke_width=5, max_tip_length_to_length_ratio=0.35)
        lab = theme.text(label, "small", color).next_to(arrow, LEFT, buff=LABEL_GAP)
        return VGroup(arrow, lab)

    def move_upper(self, marker: VGroup, rung: VGroup, run_time: float = 1.0) -> AnimationGroup:
        """Slide the upper-bound marker to `rung`."""
        dy = self.point(rung.fact)[1] - marker[0].get_end()[1]
        return AnimationGroup(marker.animate.shift(UP * dy), run_time=run_time)

    def floor(self, label: str, color: str = theme.MUTED) -> VGroup:
        """A dashed line across the foot of the axis, out under the rungs, `label` below it (break it
        with a newline to keep it narrow) and a question mark after the label. It stays on the rungs'
        side, clear of the upper-bound marker."""
        p = self.foot()
        line = DashedLine(p + LEFT * FLOOR_LEFT, p + RIGHT * FLOOR_REACH, stroke_color=color, stroke_width=3, dash_length=DASH)
        lab = theme.text(label, "small", color, line_spacing=0.8).next_to(line, DOWN, buff=FLOOR_LABEL_GAP).align_to(p, LEFT)
        mark = theme.text("?", "body", color).next_to(lab, RIGHT, buff=MARK_GAP)
        return VGroup(line, mark, lab)

    def span(self, low: Fact | None, high: Fact, color: str = theme.ACCENT) -> Line:
        """The stretch of axis from `low` (or the foot) up to `high`, drawn over the axis."""
        a = self.foot() if low is None else self.point(low)
        return Line(a, self.point(high), stroke_color=color, stroke_width=7)

    def zone(self, *parts: Mobject) -> VGroup:
        """The ladder with its parts, for bounding-box checks."""
        return VGroup(self, *parts)
