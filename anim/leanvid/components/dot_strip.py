"""`DotStrip`: every case of an exhaustive check, one dot each, then placed by cost.

    strip = DotStrip(book["case_costs"], book["case_count"], width=12, height=2.2)
    self.slots.place("main", strip, within=BOX)
    self.play(strip.appear())        # all the dots, in list order, in a block
    self.play(strip.sort())          # each dot slides to its cost: a column per cost band
    self.play(strip.single_out())    # the cheapest dot alone, the rest dimmed

The dots are `len(costs)`, asserted equal to the `count` fact (drawn counts are
`len(FactList)`). In the sorted state the horizontal axis is cost, cheapest on the left, split into
`bins` equal bands between the cheapest and the dearest; dots in one band stack upward. Nothing else
is read from the costs, and no cost is printed by the component: labels come from the scene.

Positions are kept as fractions of the strip's `frame`, so the strip may be scaled and moved by a
slot fit after it is built and still sort into the right place.
"""

from __future__ import annotations

import math

from manim import UP, AnimationGroup, Arrow, Dot, FadeIn, LaggedStart, Rectangle, VGroup

from leanvid import theme
from leanvid.facts import Fact, FactList, NotAFact

__all__ = ["DotStrip", "StripError"]

BINS = 80  # cost bands across the width (layout constant: a resolution, not a count of anything)
AXIS_ROOM = 0.18  # fraction of the height kept under the stacks for the cost axis
FILL = 0.75  # dot diameter as a fraction of its spacing
DIM = 0.25  # opacity of the other dots once the cheapest is singled out


class StripError(Exception):
    """A drawn count that disagrees with its fact."""


class DotStrip(VGroup):
    """Parts: `frame` (invisible box), `dots` (one per cost, in list order), `axis`.

    `lone` is the index of the cheapest cost and `lone_dot` its dot; `lone_count` is how many costs
    share the cheapest value (the scene's claim is that it is one).
    """

    def __init__(self, costs: FactList, count: Fact, *, width: float, height: float, bins: int = BINS, color: str = theme.MUTED):
        super().__init__()
        if not isinstance(costs, FactList) or not isinstance(count, Fact):
            raise NotAFact("DotStrip takes a FactList of costs and the Fact that counts them")
        n = len(costs)
        if count.value != n:
            raise StripError(f"{count.ref} says {count.value}, but {costs.ref} has {n} entries")
        vals = [c.value for c in costs]
        lo, hi = min(vals), max(vals)
        self.lone = vals.index(lo)
        self.lone_count = vals.count(lo)
        self.frame = Rectangle(width=width, height=height, stroke_width=0, fill_opacity=0)

        # The block: list order, row by row, as square as the box allows.
        cols = math.ceil(math.sqrt(n * width / height))
        rows = math.ceil(n / cols)
        step = min(width / cols, height / rows)
        bw, bh = cols * step, rows * step  # the block's extent, centred in the frame
        self._block = [
            ((0.5 - bw / width / 2) + (i % cols + 0.5) * step / width, (0.5 + bh / height / 2) - (i // cols + 0.5) * step / height)
            for i in range(n)
        ]

        # The sorted state: a band per cost range, stacked from the axis up.
        band = [min(bins - 1, (v - lo) * bins // (hi - lo)) if hi > lo else 0 for v in vals]
        heights: dict[int, int] = {}
        stack = []
        for b in band:
            stack.append(heights.get(b, 0))
            heights[b] = stack[-1] + 1
        tallest = max(heights.values())
        hstep = min(step, (1 - AXIS_ROOM) * height / tallest)
        self._sorted = [((b + 0.5) / bins, AXIS_ROOM + (k + 0.5) * hstep / height) for b, k in zip(band, stack)]

        radius = FILL * min(step, hstep, width / bins) / 2
        self.dots = VGroup(*[Dot(radius=radius, color=color) for _ in range(n)])
        for d, uv in zip(self.dots, self._block):
            d.move_to(self._at(uv))
        self.lone_dot = self.dots[self.lone]
        y_axis = AXIS_ROOM * 0.6  # the axis sits just under the stacks, as a fraction of the height
        self._axis_uv = ((0, y_axis), (1, y_axis))
        self.axis: Arrow | None = None  # drawn by sort(), where the frame has its final place
        self.add(self.frame, self.dots)

    def _at(self, uv: tuple[float, float]):
        """The scene point at fraction (u, v) of the frame, from its lower-left corner."""
        x0, y0 = self.frame.get_left()[0], self.frame.get_bottom()[1]
        return [x0 + uv[0] * self.frame.width, y0 + uv[1] * self.frame.height, 0]

    def appear(self, run_time: float = 2.5) -> LaggedStart:
        return LaggedStart(*[FadeIn(d, scale=0.5) for d in self.dots], lag_ratio=0.02, run_time=run_time)

    def sort(self, run_time: float = 2.5) -> AnimationGroup:
        """Each dot slides to its cost band; the cost axis appears under them."""
        a, b = (self._at(uv) for uv in self._axis_uv)
        self.axis = Arrow(a, b, buff=0, stroke_width=2, tip_length=0.15, color=theme.MUTED)
        self.add(self.axis)
        moves = [d.animate.move_to(self._at(uv)) for d, uv in zip(self.dots, self._sorted)]
        return AnimationGroup(*moves, FadeIn(self.axis), run_time=run_time)

    def single_out(self, color: str = theme.ACCENT, run_time: float = 1.0) -> AnimationGroup:
        others = [d for i, d in enumerate(self.dots) if i != self.lone]
        return AnimationGroup(
            *[d.animate.set_opacity(DIM) for d in others],
            self.lone_dot.animate.set_color(color).scale(2),
            run_time=run_time,
        )

    def label_lone(self, label, buff: float = 0.15):
        """Put `label` (a mobject) just above the cheapest dot; returns it."""
        return label.next_to(self.lone_dot, UP, buff=buff)
