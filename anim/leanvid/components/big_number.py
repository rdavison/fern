"""`BigNumber`: one fact, large, in a chosen `fmt` style, with an optional label underneath.

    n = self.fact("handshakes_ten#value", "digits")  # inside a BeatScene beat
    big = BigNumber(n, "digits", label="handshakes")
    ...
    self.play(big.restyle("rounded"))                # later: the digits-once rule's second form

The style names are `script.STYLES`. The digits-once rule is enforced where the fact is fetched
(`BeatScene.fact`), not here.
"""

from __future__ import annotations

from manim import DOWN, Animation, Transform, VGroup

from leanvid import theme
from leanvid.facts import Fact, NotAFact
from leanvid.script import format_fact

__all__ = ["BigNumber"]

LABEL_BUFF = 0.25  # label below the number, scene units


class BigNumber(VGroup):
    """`self.number` (Text of the formatted fact) and `self.label` (Text or None)."""

    def __init__(
        self,
        fact: Fact,
        style: str = "rounded",
        *,
        label: str | None = None,
        size: str | int = "big",
        color: str = theme.TEXT,
        label_color: str = theme.MUTED,
    ):
        super().__init__()
        if not isinstance(fact, Fact):
            raise NotAFact(f"BigNumber takes a Fact, not {type(fact).__name__}")
        self.fact, self.style, self.size, self.color = fact, style, size, color
        self.number = theme.text(format_fact(fact, style), size, color)
        self._natural_height = self.number.height
        self.add(self.number)
        self.label = None
        if label:
            self.label = theme.text(label, "body", label_color).next_to(self.number, DOWN, buff=LABEL_BUFF)
            self.add(self.label)

    def restyle(self, style: str, run_time: float = 0.8) -> Animation:
        """Morph the number into another style of the same fact, keeping its centre and scale."""
        new = theme.text(format_fact(self.fact, style), self.size, self.color)
        new.scale(self.number.height / self._natural_height)  # keep any scale a slot fit applied
        new.move_to(self.number)
        self.style = style
        self._natural_height = new.height / (self.number.height / self._natural_height)
        return Transform(self.number, new, run_time=run_time)
