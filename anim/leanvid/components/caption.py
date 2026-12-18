"""`Caption`: the one-line caption band, swapped so that two captions never share a frame.

    cap = Caption(self.slots)
    self.play(cap.show("on this input · in this model"))
    self.play(cap.show("next line"))     # the old caption leaves before the new one arrives
    self.play(cap.clear())

Too wide a line is split at the space nearest its middle, then shrunk to the band if still too wide.
Caption text obeys the numbers rule like any other: format facts with `fmt` (or `script`) first.
"""

from __future__ import annotations

from manim import Animation, FadeOut, Mobject, Wait

from leanvid import theme
from leanvid.layout import SlotManager

__all__ = ["Caption", "caption_text"]

RUN_TIME = 0.6  # seconds for a swap (half out, half in)


def caption_text(s: str, width: float, color: str = theme.MUTED) -> Mobject:
    """The caption as `Text`, broken into two lines if one line is wider than `width`."""
    t = theme.text(s, "caption", color)
    if t.width <= width or " " not in s:
        return t
    mid = len(s) / 2  # break near the middle character
    spaces = [i for i, ch in enumerate(s) if ch == " "]
    cut = min(spaces, key=lambda i: abs(i - mid))
    return theme.text(s[:cut] + "\n" + s[cut + 1 :], "caption", color, line_spacing=0.8)


class Caption:
    """Owns the `caption` slot of a `SlotManager`."""

    def __init__(self, slots: SlotManager, slot: str = "caption", color: str = theme.MUTED):
        self.slots, self.slot, self.color = slots, slot, color
        self.current: Mobject | None = None

    def show(self, s: str, run_time: float = RUN_TIME) -> Animation:
        new = caption_text(s, self.slots.box(self.slot).width, self.color)
        anim = self.slots.swap(self.current, new, self.slot, run_time=run_time)
        self.current = new
        return anim

    def clear(self, run_time: float = RUN_TIME / 2) -> Animation:
        if self.current is None:
            return Wait(run_time)
        old, self.current = self.current, None
        self.slots.release(old)
        return FadeOut(old, run_time=run_time)
