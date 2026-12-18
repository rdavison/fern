"""Test fixture: parsed by `leanvid lint` with `ast`, never imported or rendered."""

from manim import MathTex

from leanvid import theme
from leanvid.beat import BeatScene


class E01(BeatScene):
    SCRIPT = "e01"

    def beat_a(self, beat) -> None:
        self.add(MathTex("x"))

    def beat_b(self, beat) -> None:
        n = self.fact("handshakes_big#value")
        assert n.value
        self.add(theme.text("12 guests", "body"))
