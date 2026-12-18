"""`TheoremCard`: a Lean statement as the export recorded it, with a badge saying how it was checked.

    card = TheoremCard(self.fact("handshakes_ten"))        # header: the declaration's short name
    self.play(card.appear())
    self.play(card.show_badge())                           # the tier badge, after the statement

The statement is the fact's `statement` (pretty-printed by the exporter from the elaborated
theorem), with `config.toml`'s `[display] trim_namespaces` removed. The badge is the fact's `tier`,
in `theme.TIER_COLOR` and outlined in `theme.TIER_DASH`, so a kernel-checked claim and one that
trusts compiled code (`native_decide`) never look alike, even in greyscale. Nothing here formats a
number: the statement's numerals are Lean's own text.
"""

from __future__ import annotations

from manim import DOWN, LEFT, UP, AnimationGroup, Create, FadeIn, RoundedRectangle, VGroup

from leanvid import theme
from leanvid.components.lean_card import statement_text
from leanvid.facts import Fact, NotAFact

__all__ = ["TIER_WORDS", "TheoremCard"]

TIER_WORDS = {
    "K": "checked by Lean's kernel",
    "N": "computed by compiled code (native_decide)",
    "unchecked": "evaluated, not yet checked (dev)",
    "other": "rests on an extra axiom",
}
"""Badge text per tier. ADAPT the wording to your series' voice; keep the distinction."""

PAD = 0.3  # card wall to its contents, scene units
GAP = 0.22  # header to statement, statement to badge, scene units
BADGE_PAD = 0.12  # badge text to its outline, scene units
CORNER = 0.18  # corner radius, scene units
STATEMENT_SIZE = 24  # font size of the statement


class TheoremCard(VGroup):
    """Parts: `frame`, `header`, `statement`, `badge` (outline and words)."""

    def __init__(self, fact: Fact, *, title: str | None = None, max_width: float = 11.0, words: dict[str, str] | None = None):
        super().__init__()
        if not isinstance(fact, Fact):
            raise NotAFact(f"TheoremCard takes a Fact, not {type(fact).__name__}")
        self.fact = fact
        name = title if title is not None else fact.decl.rsplit(".", 1)[-1]
        self.header = theme.mono(name, "body", theme.TEXT, weight="BOLD")
        self.statement = theme.mono(statement_text(fact), STATEMENT_SIZE, theme.MUTED)
        if self.statement.width > max_width:
            self.statement.scale(max_width / self.statement.width)
        tier = fact.tier
        color = theme.TIER_COLOR.get(tier, theme.MUTED)
        label = theme.text((words or TIER_WORDS).get(tier, tier), "small", color)
        outline = RoundedRectangle(
            corner_radius=CORNER / 2,
            width=label.width + 2 * BADGE_PAD,
            height=label.height + 2 * BADGE_PAD,
            stroke_color=color,
            stroke_width=3,
        )
        outline = theme.dashed(outline, theme.TIER_DASH.get(tier, "dotted"))
        self.badge = VGroup(outline, label.move_to(outline))
        body = VGroup(self.header, self.statement, self.badge).arrange(DOWN, buff=GAP, aligned_edge=LEFT)
        self.frame = RoundedRectangle(
            corner_radius=CORNER,
            width=body.width + 2 * PAD,
            height=body.height + 2 * PAD,
            stroke_color=theme.FAINT,
            stroke_width=2,
            fill_color=theme.BG,
            fill_opacity=0.9,
        ).move_to(body)
        self.add(self.frame, body)

    def appear(self, run_time: float = 1.0) -> AnimationGroup:
        """The card, header and statement (the badge waits for `show_badge`)."""
        return AnimationGroup(Create(self.frame), FadeIn(self.header, shift=UP * 0.1), FadeIn(self.statement), lag_ratio=0.3, run_time=run_time)

    def show_badge(self, run_time: float = 0.6) -> FadeIn:
        return FadeIn(self.badge, shift=UP * 0.1, run_time=run_time)
