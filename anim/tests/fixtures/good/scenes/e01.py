"""Test fixture: parsed by `leanvid lint` with `ast`, never imported or rendered.

This docstring may say anything, even 1234 or stumble: docstrings are not scanned.
"""

from manim import FadeIn

from leanvid import theme
from leanvid.beat import BeatScene
from leanvid.components import BigNumber, Caption


class E01(BeatScene):
    SCRIPT = "e01"

    def setup(self) -> None:
        super().setup()
        self.caption = Caption(self.slots)

    def headline(self, label: str) -> None:
        self.play(self.caption.show(label))

    def beat_party(self, beat) -> None:
        self.show("title", theme.text(self.script.title, "title"))
        self.headline("every pair, once")

    def beat_count(self, beat) -> None:
        n = self.fact("handshakes_ten#value", "digits")
        self.show("main", BigNumber(n, "digits", label="handshakes"))

    def beat_kernel(self, beat) -> None:
        self.play(self.caption.show("checked by the kernel"))

    def beat_model(self, beat) -> None:
        self.play(FadeIn(theme.text("guests arrive one after the other", "body")))
