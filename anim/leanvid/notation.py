"""Text-only maths notation: the single place glyph choices live.

No LaTeX is installed, so every formula is a plain Unicode string for manim's `Text` (never
`MathTex`/`Tex`, and never MarkupText `<sup>`: superscripts are Unicode characters). Scenes and
components take glyphs from here and numbers from `fmt`, so changing a glyph is a one-line edit.

The functions combine strings that are already formatted. They never accept a number: pass
`fmt.digits(fact)` and so on. A bare int raises `NotAFact`. Several glyphs (`!`, `×`, `÷`,
superscripts, "n choose k", the open bracket) are gated by the term registry (`registry/README.md`): showing
one before its `named_at` beat is a lint failure, not something this module checks.
"""

from __future__ import annotations

from typing import Iterable

from leanvid.facts import NotAFact

__all__ = [
    "APPROX",
    "ARROW",
    "CDOT",
    "DIVIDE",
    "ELLIPSIS",
    "EQUALS",
    "FACTORIAL",
    "GE",
    "IN",
    "LE",
    "MAPSTO",
    "MINUS",
    "NE",
    "TIMES",
    "approx",
    "card",
    "choose",
    "divide",
    "factorial_of",
    "missing",
    "ordered_pair",
    "perm_arrow",
    "power",
    "set_of",
    "subscript",
    "superscript",
    "times",
]

TIMES = "×"
DIVIDE = "÷"
FACTORIAL = "!"
APPROX = "≈"
EQUALS = "="
LE = "≤"
GE = "≥"
NE = "≠"
MINUS = "−"  # U+2212, not the hyphen
ELLIPSIS = "…"
MAPSTO = "↦"
ARROW = "→"
IN = "∈"
CDOT = "·"

_SUPER_FROM, _SUPER_TO = "0123456789+-−=()n", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ⁿ"
_SUB_FROM, _SUB_TO = "0123456789+-−=()", "₀₁₂₃₄₅₆₇₈₉₊₋₋₌₍₎"


def _s(x: object, what: str = "argument") -> str:
    if not isinstance(x, str):
        raise NotAFact(f"notation takes formatted strings; got {type(x).__name__} for {what} (use fmt.*)")
    return x


def _translate(s: str, src: str, dst: str, kind: str) -> str:
    if bad := sorted(set(s) - set(src)):
        raise ValueError(f"no {kind} form for {bad} in {s!r}")
    return s.translate(str.maketrans(src, dst))


def superscript(s: str) -> str:
    """`"18"` -> `"¹⁸"`. Only digits, signs, `=`, parentheses and `n` have superscript forms."""
    return _translate(_s(s), _SUPER_FROM, _SUPER_TO, "superscript")


def subscript(s: str) -> str:
    """`"12"` -> `"₁₂"`. Only digits, signs, `=` and parentheses have subscript forms."""
    return _translate(_s(s), _SUB_FROM, _SUB_TO, "subscript")


def power(base: str, exponent: str) -> str:
    """`power("2", "30")` -> `"2³⁰"`."""
    return _s(base, "base") + superscript(_s(exponent, "exponent"))


def times(*factors: str) -> str:
    """`times("3!", "6!")` -> `"3! × 6!"`."""
    return f" {TIMES} ".join(_s(f, "factor") for f in factors)


def divide(a: str, b: str) -> str:
    return f"{_s(a)} {DIVIDE} {_s(b)}"


def approx(s: str) -> str:
    return f"{APPROX} {_s(s)}"


def factorial_of(n: str) -> str:
    """`"30"` -> `"30!"`. `fmt.factorial(fact)` is the usual route."""
    return _s(n) + FACTORIAL


def choose(n: str, k: str) -> str:
    """The binomial coefficient "n choose k", written `C(30, 12)` (no stacked LaTeX form)."""
    return f"C({_s(n, 'n')}, {_s(k, 'k')})"


def card(x: str) -> str:
    """Cardinality: `card("G")` -> `"|G|"`."""
    return f"|{_s(x)}|"


def set_of(items: Iterable[str]) -> str:
    """`set_of(["a", "b"])` -> `"{a, b}"`. Items are formatted strings."""
    return "{" + ", ".join(_s(i, "set element") for i in items) + "}"


def ordered_pair(a: str, b: str) -> str:
    return f"({_s(a)}, {_s(b)})"


def perm_arrow(a: str, b: str) -> str:
    """One point of a map: `perm_arrow("a", "b")` -> `"a ↦ b"`."""
    return f"{_s(a)} {MAPSTO} {_s(b)}"


def missing(ref: str) -> str:
    """The visible placeholder for a dev stub with no value yet: `⟨key⟩`."""
    return f"⟨{_s(ref)}⟩"
