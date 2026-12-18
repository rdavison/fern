"""`OpenBracket`: a lower bound drawn as an interval, closed at its number and open upward.

    ob = OpenBracket(best, bound, gap, best_label=..., bound_label=..., gap_label=..., ray_label=...)
    self.play(ob.show_bound())     # the bound's tick and number
    self.play(ob.show_gap())       # the gap between the point and the bound
    self.play(ob.open())           # the bracket closes at the bound and the ray runs off to the right
    self.play(ob.show_point())     # the point below the bound, outside the bracket

A cost line with two marks: a point (`best`, the grouping we have) and a bound (`bound`, the least any
other choice can cost). Everything at or above the bound is shaded as a ray with an arrowhead: it has
no end. The line carries no other ticks, so the distance from the point to the bound is the only
length on it, and it stands for `gap`. The component checks that `bound - best == gap` and that the
point is below the bound, so a picture of a bound can never contradict its facts.

The bracket glyph is gated: the term registry (`registry/README.md`) names it (`open bracket`) before it may
be drawn; the lint finds this class by name.
"""

from __future__ import annotations

from manim import (
    DOWN,
    LEFT,
    RIGHT,
    UP,
    AnimationGroup,
    Create,
    Dot,
    DoubleArrow,
    FadeIn,
    GrowFromEdge,
    Line,
    Rectangle,
    VGroup,
    VMobject,
)

from leanvid import theme
from leanvid.facts import Fact, NotAFact

__all__ = ["BracketError", "OpenBracket"]

POINT_AT = 0.16  # the point's position along the line, as a fraction of its width (layout constant)
BOUND_AT = 0.42  # the bound's position along the line, as a fraction of its width (layout constant)
TICK = 0.18  # half-height of a tick and of the bracket, scene units
ARM = 0.16  # length of the bracket's arms, scene units
RAY_HEIGHT = 0.24  # thickness of the shaded ray, scene units
RAY_OPACITY = 0.3  # fill opacity of the ray
LABEL_BUFF = 0.22  # labels to the line, scene units
GAP_DROP = 0.42  # the gap arrow below the line, scene units
DOT_RADIUS = 0.1  # the point, scene units
STROKE = 4  # bracket and line stroke width, pixels


class BracketError(Exception):
    """Facts that disagree with the picture (bound not above the point, or a gap that does not match)."""


def _int(f: object, what: str) -> int:
    if not isinstance(f, Fact):
        raise NotAFact(f"OpenBracket takes Facts, not {type(f).__name__} for {what}")
    v = f.value
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"{f.ref}: OpenBracket needs an integer fact for {what}")
    return v


class OpenBracket(VGroup):
    """Parts: `line`, `point`, `best_label`, `tick`, `bound_label`, `bracket`, `ray`, `ray_label`,
    `gap_arrow`, `gap_label`, and an invisible `frame` that fixes the bounding box."""

    def __init__(
        self,
        best: Fact,
        bound: Fact,
        gap: Fact,
        *,
        best_label: str,
        bound_label: str,
        gap_label: str,
        ray_label: str,
        width: float = 11.0,
        color: str = theme.ACCENT,
    ):
        super().__init__()
        b, c, g = _int(best, "best"), _int(bound, "bound"), _int(gap, "gap")
        if not b < c:
            raise BracketError(f"{bound.ref} is not above {best.ref}")
        if c - b != g:
            raise BracketError(f"{gap.ref} is not {bound.ref} minus {best.ref}")
        self.best_fact, self.bound_fact, self.gap_fact = best, bound, gap
        x0 = -width / 2
        xp, xb, x1 = x0 + POINT_AT * width, x0 + BOUND_AT * width, x0 + width
        self.line = Line([x0, 0, 0], [x1, 0, 0], stroke_color=theme.MUTED, stroke_width=STROKE / 2)
        self.point = Dot([xp, 0, 0], radius=DOT_RADIUS, color=theme.TEXT)
        self.best_label = theme.text(best_label, "small", theme.TEXT, line_spacing=0.8).next_to(self.point, UP, buff=LABEL_BUFF)
        self.tick = Line([xb, -TICK, 0], [xb, TICK, 0], stroke_color=color, stroke_width=STROKE)
        self.bound_label = theme.text(bound_label, "small", color, line_spacing=0.8).next_to(self.tick, UP, buff=LABEL_BUFF)
        self.bracket = VGroup(
            Line([xb + ARM, TICK, 0], [xb, TICK, 0]),
            Line([xb, TICK, 0], [xb, -TICK, 0]),
            Line([xb, -TICK, 0], [xb + ARM, -TICK, 0]),
        ).set_stroke(color, STROKE)
        self.ray = Rectangle(width=x1 - xb, height=RAY_HEIGHT, stroke_width=0, fill_color=color, fill_opacity=RAY_OPACITY)
        self.ray.move_to([(xb + x1) / 2, 0, 0])  # centred between the bound and the end of the line
        self.arrow_tip = VMobject().set_points_as_corners([[x1 - ARM, TICK, 0], [x1, 0, 0], [x1 - ARM, -TICK, 0]])
        self.arrow_tip.set_stroke(color, STROKE)  # a chevron: the ray goes on
        self.ray_label = theme.text(ray_label, "small", color, line_spacing=0.8)
        self.ray_label.next_to(self.ray, UP, buff=LABEL_BUFF).align_to(self.bound_label, DOWN)
        self.ray_label.set_x((xb + x1) / 2 + ARM)  # centred over the ray, clear of the bound's label
        self.gap_arrow = DoubleArrow([xp, -GAP_DROP, 0], [xb, -GAP_DROP, 0], buff=0, stroke_width=STROKE / 2, tip_length=0.15, color=theme.MUTED)
        self.gap_label = theme.text(gap_label, "small", theme.MUTED).next_to(self.gap_arrow, DOWN, buff=LABEL_BUFF / 2)
        parts = VGroup(
            self.line, self.point, self.best_label, self.tick, self.bound_label, self.bracket,
            self.ray, self.arrow_tip, self.ray_label, self.gap_arrow, self.gap_label,
        )
        self.frame = Rectangle(width=parts.width, height=parts.height, stroke_width=0, fill_opacity=0).move_to(parts)
        self.add(self.frame, *parts)

    # --- animations: each part appears once, in the narration's order -----------------------------

    def show_line(self, run_time: float = 0.8) -> Create:
        return Create(self.line, run_time=run_time)

    def show_bound(self, run_time: float = 0.8) -> AnimationGroup:
        return AnimationGroup(Create(self.tick), FadeIn(self.bound_label, shift=DOWN * 0.1), run_time=run_time)

    def show_gap(self, run_time: float = 0.8) -> AnimationGroup:
        return AnimationGroup(GrowFromEdge(self.gap_arrow, RIGHT), FadeIn(self.gap_label), run_time=run_time)

    def open(self, run_time: float = 1.6) -> AnimationGroup:
        """The bracket closes at the bound, and the ray runs off to the right: open upward, no end."""
        return AnimationGroup(
            Create(self.bracket, run_time=run_time / 3),
            AnimationGroup(GrowFromEdge(self.ray, LEFT), Create(self.arrow_tip), FadeIn(self.ray_label), run_time=run_time),
            lag_ratio=0.3,
        )

    def show_point(self, run_time: float = 0.8) -> AnimationGroup:
        return AnimationGroup(FadeIn(self.point, scale=1.5), FadeIn(self.best_label, shift=DOWN * 0.1), run_time=run_time)
