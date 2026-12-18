"""The series' look: colours, the dash channel, fonts, type sizes and `scale(fact)`.

Colour
------

Every hue is one of the eight Okabe–Ito colours (Okabe & Ito, "Color Universal Design", 2008),
chosen to stay distinct under the common colour-vision deficiencies, on a dark background. Roles:

    ACCENT         REDDISH_PURPLE: the thing being moved or asked about
    SECONDARY      BLUE: a second series next to ACCENT
    TIER_COLOR     how a fact was checked: K (kernel) BLUISH_GREEN, N (native code) ORANGE,
                   unchecked (dev) MUTED

ADAPT: give your domain's own roles names here (one colour per meaning, used everywhere).

The dash channel
----------------

Colour is never the only carrier of meaning. A colour role that matters should also have a stroke
pattern, so a frame still reads in greyscale: `TIER_DASH` is the example (a kernel-checked fact is
outlined solid, a native one dashed, an unchecked one dotted). `dashed(vmobject, pattern)` applies
a pattern.

Fonts
-----

Put OFL font files (and their licence) in `anim/fonts/<family>/` and set `VENDORED_SANS` /
`VENDORED_MONO` to their family names: `register_fonts()` (called by `BeatScene.setup` and `text()`)
registers every `.ttf`/`.otf` there with Pango. Until then `SANS` and `MONO` fall back to system
fonts (`Avenir Next`, `Menlo` on macOS), so renders are reproducible on one machine only: another
may lack these faces and Pango substitutes silently. Suggested: Atkinson Hyperlegible (sans) and
IBM Plex Mono (mono), both SIL OFL 1.1, from `github.com/google/fonts`.

Lengths
-------

`scale(fact, full=..., length=...)` is the only way a fact becomes a length (a bar, a rule): it
takes Facts, never ints, so visual encodings obey the same rule as text.
"""

from __future__ import annotations

import math
from functools import cache
from typing import Literal

from manim import DashedVMobject, Text, VMobject

from leanvid import ANIM
from leanvid.facts import Fact, NotAFact

__all__ = [
    "ACCENT",
    "BG",
    "BLACK",
    "BLUE",
    "BLUISH_GREEN",
    "FAINT",
    "FONT_DIR",
    "MONO",
    "MUTED",
    "ORANGE",
    "REDDISH_PURPLE",
    "SANS",
    "SECONDARY",
    "TIER_COLOR",
    "TIER_DASH",
    "SIZE",
    "SKY_BLUE",
    "TEXT",
    "VERMILLION",
    "YELLOW",
    "Pattern",
    "dashed",
    "mono",
    "register_fonts",
    "scale",
    "text",
]

# --- Okabe–Ito ----------------------------------------------------------------------------------

BLACK = "#000000"
ORANGE = "#E69F00"
SKY_BLUE = "#56B4E9"
BLUISH_GREEN = "#009E73"
YELLOW = "#F0E442"
BLUE = "#0072B2"
VERMILLION = "#D55E00"
REDDISH_PURPLE = "#CC79A7"

# --- neutrals (the pilot's dark palette, which read well at 720p) -------------------------------

BG = "#16181d"
TEXT = "#E8E6E3"
MUTED = "#D0DFDA"
FAINT = "#3A3F4B"

# --- roles --------------------------------------------------------------------------------------

ACCENT = REDDISH_PURPLE
SECONDARY = BLUE

TIER_COLOR = {"K": BLUISH_GREEN, "N": ORANGE, "unchecked": MUTED, "other": VERMILLION}
"""How a fact was checked, as a colour (see `facts.Fact.tier`)."""

# --- the dash channel ---------------------------------------------------------------------------

Pattern = Literal["solid", "dashed", "dotted"]

TIER_DASH: dict[str, Pattern] = {"K": "solid", "N": "dashed", "unchecked": "dotted", "other": "dotted"}
"""The tier again as a stroke pattern, so it survives greyscale."""

_DASH_LENGTH = {"dashed": 0.12, "dotted": 0.035}  # scene units per dash, layout constant
_DASH_RATIO = {"dashed": 0.6, "dotted": 0.5}  # drawn fraction of each dash period, layout constant


def dashed(vmob: VMobject, pattern: Pattern) -> VMobject:
    """`vmob` drawn in `pattern`: itself for `solid`, else a `DashedVMobject` of matching style."""
    if pattern == "solid":
        return vmob
    if pattern not in _DASH_LENGTH:
        raise ValueError(f"unknown dash pattern {pattern!r}")
    n = max(1, math.ceil(vmob.get_arc_length() / _DASH_LENGTH[pattern]))
    out = DashedVMobject(vmob, num_dashes=n, dashed_ratio=_DASH_RATIO[pattern])
    out.set_stroke(vmob.get_stroke_color(), vmob.get_stroke_width())
    return out


# --- fonts --------------------------------------------------------------------------------------

FONT_DIR = ANIM / "fonts"
VENDORED_SANS = "Atkinson Hyperlegible"
VENDORED_MONO = "IBM Plex Mono"
SYSTEM_SANS = "Avenir Next"
SYSTEM_MONO = "Menlo"


@cache
def register_fonts() -> tuple[str, str]:
    """Register every font file under `anim/fonts/` with Pango; return (sans, mono) family names."""
    import manimpango

    if FONT_DIR.is_dir():
        for path in sorted(FONT_DIR.rglob("*")):
            if path.suffix.lower() in (".ttf", ".otf"):
                manimpango.register_font(str(path))
    have = set(manimpango.list_fonts())
    sans = VENDORED_SANS if VENDORED_SANS in have else SYSTEM_SANS
    mono = VENDORED_MONO if VENDORED_MONO in have else SYSTEM_MONO
    return sans, mono


SANS, MONO = register_fonts()


# --- type sizes (manim font_size; the frame is 8 units tall) ------------------------------------

SIZE = {
    "title": 40,  # one line in the title slot
    "big": 72,  # a BigNumber
    "body": 30,  # labels next to a component
    "caption": 28,  # the caption band
    "subtitle": 25,  # the dev subtitle band
    "small": 20,  # labels, ledgers, statements
    "mark": 16,  # the DEV / STUB watermark
}


def text(s: str, size: str | int = "body", color: str = TEXT, font: str | None = None, **kw) -> Text:
    """A `Text` in the series' sans (or `font`), at a named size from `SIZE` or a font size."""
    fs = SIZE[size] if isinstance(size, str) else size
    return Text(s, font=font or SANS, font_size=fs, color=color, **kw)


def mono(s: str, size: str | int = "body", color: str = TEXT, **kw) -> Text:
    """A `Text` in the series' monospace face (Lean source, identifiers)."""
    return text(s, size, color, font=MONO, **kw)


# --- lengths from facts -------------------------------------------------------------------------


def _int(f: object, what: str) -> int:
    if not isinstance(f, Fact):
        raise NotAFact(f"scale takes Facts, not {type(f).__name__} {f!r} for {what}")
    v = f.value
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"{f.ref}: scale needs an integer fact, this one is {f.type}")
    return v


def scale(fact: Fact, *, full: Fact, length: float, log: bool = False) -> float:
    """The length that draws `fact` when `full` is drawn `length` long.

    Linear by default; `log=True` maps both through log10 (for values spanning many decades; zero
    and one both map to 0). Facts only: a bare int raises `NotAFact`.
    """
    v, top = _int(fact, "fact"), _int(full, "full")
    if top <= 0 or v < 0:
        raise ValueError(f"scale needs 0 <= {fact.ref} and 0 < {full.ref}")
    if log:
        return length * (math.log10(max(v, 1)) / math.log10(top) if top > 1 else 0.0)
    return length * v / top
