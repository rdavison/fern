"""The only way a number leaves Python as a string.

Every function takes a `Fact` (from `leanvid.facts`) whose value is an integer, never a bare int:
a bare value raises `NotAFact`, so no scene can format a number it computed itself.
A dev stub with no value yet formats as the visible placeholder `⟨key⟩`.

Rounding conventions (change them here, once, for a whole series):

- Show the exact digits once (`digits`), then the rounded form (`rounded`). Which mention is the
  first is the script's business, not this module's.
- On screen, below 10¹⁵, large numbers are words: `34.8 trillion`, `12.3 billion`. From 10¹⁵ up
  they are scientific: `7.6 × 10¹⁸` (Unicode superscripts in `Text`; no LaTeX, no `<sup>`).
  Below a million `rounded` gives the exact digits.
- Spoken, the same numbers are `thirty-four point eight trillion` and
  `about seven point six billion billion`. Never "quintillion" or any other -illion past trillion:
  from 10¹⁵ up, the spoken scale is built from "billion" (`million billion`, `billion billion`).
- `about` is said only when rounding lost something.
- A share (one fact over another, `D(n) / n!`) is the one place Python divides: `share` and
  `share_spoken` take the numerator and the denominator as two Facts and round their exact quotient,
  as a percent, half up, in integer arithmetic (no floats, so a thirty-digit numerator over a
  thirty-digit denominator is as exact as a small one). Trailing zeros are dropped: `36.8%`, `50%`.
  Spoken, `about` is said only when the rounding lost something, as above.

Spoken words use British "and" (`four thousand three hundred and twenty-one`); `_below_1000` is
the one place to change that.
"""

from __future__ import annotations

from decimal import ROUND_HALF_UP, Decimal, localcontext

from leanvid import notation
from leanvid.facts import Fact, NotAFact

__all__ = [
    "RatioError",
    "digits",
    "factorial",
    "rounded",
    "sci",
    "share",
    "share_spoken",
    "spoken",
    "spoken_sci",
]

_WORDS_FROM = 10**6
"""Below this, `rounded` and `spoken` give the exact number."""
_SCI_FROM_EXP = 15
"""From 10¹⁵ up, the screen form is scientific and the spoken scale is built from "billion"."""

_SCALE = {0: "", 3: "thousand", 6: "million", 9: "billion", 12: "trillion"}

_ONES = (
    "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen "
    "fifteen sixteen seventeen eighteen nineteen"
).split()
_TENS = "_ _ twenty thirty forty fifty sixty seventy eighty ninety".split()


# --- input --------------------------------------------------------------------------------------


def _int(f: object) -> int | None:
    """The fact's integer value, or None for a value-less dev stub."""
    if not isinstance(f, Fact):
        raise NotAFact(f"fmt formats Facts, not {type(f).__name__} {f!r}; look the number up in facts.book()")
    if not f.has_value and f.is_stub:
        return None
    v = f.value  # raises MissingValue / NotAFact for statement-only or multi-role facts
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"{f.ref}: fmt formats integer facts; this one is {f.type}")
    return v


def _sign(v: int) -> str:
    return notation.MINUS if v < 0 else ""


# --- rounding -----------------------------------------------------------------------------------


def _round(n: int, sig: int) -> tuple[Decimal, int, bool]:
    """|n| as (mantissa in [1, 10) with `sig` significant digits, exponent, exact?). Half up."""
    if sig < 1:
        raise ValueError("sig must be at least 1")
    a = abs(n)
    if a == 0:
        return Decimal(0), 0, True
    with localcontext() as ctx:
        ctx.prec = max(64, len(str(a)) + sig + 4)
        e = len(str(a)) - 1
        q = Decimal(1).scaleb(-(sig - 1))
        m = Decimal(a).scaleb(-e).quantize(q, rounding=ROUND_HALF_UP)
        if m >= 10:
            e += 1
            m = Decimal(a).scaleb(-e).quantize(q, rounding=ROUND_HALF_UP)
        exact = m.scaleb(e) == a
    return m, e, exact


def _plain(d: Decimal) -> str:
    """Fixed-point text with trailing zeros dropped: 34.80 -> 34.8, 7.0 -> 7."""
    s = f"{d:f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return s


def _group(e: int) -> int:
    return e - e % 3


def _scale_words(g: int) -> str:
    """The spoken scale for 10^g, g a multiple of 3; never an -illion past trillion."""
    if g < _SCI_FROM_EXP:
        return _SCALE[g]
    k, r = divmod(g, 9)
    return " ".join(filter(None, [_SCALE[r], *["billion"] * k]))


# --- words --------------------------------------------------------------------------------------


def _below_100(n: int) -> str:
    if n < 20:
        return _ONES[n]
    t, o = divmod(n, 10)
    return _TENS[t] + (f"-{_ONES[o]}" if o else "")


def _below_1000(n: int) -> str:
    h, r = divmod(n, 100)
    if not h:
        return _below_100(r)
    return f"{_ONES[h]} hundred" + (f" and {_below_100(r)}" if r else "")


def _words(n: int) -> str:
    """0 <= n < 10**6 in words, British style."""
    if n < 1000:
        return _below_1000(n)
    t, r = divmod(n, 1000)
    out = f"{_below_1000(t)} thousand"
    if r:
        out += (" and " if r < 100 else " ") + _below_1000(r)
    return out


def _say_decimal(d: Decimal) -> str:
    whole, _, frac = _plain(d).partition(".")
    out = _words(int(whole))
    if frac:
        out += " point " + " ".join(_ONES[int(c)] for c in frac)
    return out


# --- the exits ----------------------------------------------------------------------------------


def digits(f: Fact) -> str:
    """The exact value with thousands separators: `34,828,517,376,000`."""
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    return f"{_sign(v)}{abs(v):,}"


def sci(f: Fact, sig: int = 2) -> str:
    """Scientific notation with Unicode superscripts: `7.6 × 10¹⁸`."""
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    if v == 0:
        return "0"
    m, e, _ = _round(v, sig)
    return f"{_sign(v)}{_plain(m)} {notation.TIMES} 10{notation.superscript(str(e))}"


def rounded(f: Fact, sig: int = 3, sci_sig: int = 2) -> str:
    """The on-screen form after the first mention.

    Exact digits below a million; words to `sig` significant figures below 10¹⁵ (`34.8 trillion`);
    `sci(f, sci_sig)` from there up (`7.6 × 10¹⁸`).
    """
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    if abs(v) < _WORDS_FROM:
        return digits(f)
    m, e, _ = _round(v, sig)
    if e >= _SCI_FROM_EXP:
        return sci(f, sci_sig)
    g = _group(e)
    return f"{_sign(v)}{_plain(m.scaleb(e - g))} {_SCALE[g]}"


def spoken_sci(f: Fact, sig: int = 2) -> str:
    """The narration form of a rounded number: `about seven point six billion billion`."""
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    m, e, exact = _round(v, sig)
    g = _group(e)
    out = " ".join(filter(None, [_say_decimal(m.scaleb(e - g)), _scale_words(g)]))
    if v < 0:
        out = f"minus {out}"
    return out if exact else f"about {out}"


def spoken(f: Fact, sig: int = 3) -> str:
    """The narration form, matching `rounded`.

    Exact words below a million (`four thousand three hundred and twenty-one`); rounded words below 10¹⁵
    (`thirty-four point eight trillion`, with `about` when inexact); `spoken_sci(f)` from there up.
    """
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    if abs(v) < _WORDS_FROM:
        return ("minus " if v < 0 else "") + _words(abs(v))
    _, e, _ = _round(v, sig)
    if e >= _SCI_FROM_EXP:
        return spoken_sci(f)
    return spoken_sci(f, sig)


def factorial(f: Fact, aloud: bool = False) -> str:
    """`n!` for a fact whose value is n: `30!`, or spoken `thirty factorial`."""
    v = _int(f)
    if v is None:
        return notation.missing(f.ref)
    if v < 0:
        raise ValueError(f"{f.ref}: factorial of a negative number")
    if aloud:
        return f"{spoken(f)} factorial"
    return notation.factorial_of(digits(f))


# --- shares -------------------------------------------------------------------------------------


class RatioError(ValueError):
    """A share that cannot be formed: a denominator that is not positive, or an absurdly large percent."""


def _percent(num: Fact, den: Fact, places: int) -> tuple[int, bool] | str:
    """`num / den` as a percent in units of 10^-places, rounded half up on the magnitude: (signed integer, exact?).

    Returns the visible placeholder instead when either fact is a value-less dev stub.
    """
    if places < 0:
        raise ValueError("places must not be negative")
    n, d = _int(num), _int(den)
    if n is None:
        return notation.missing(num.ref)
    if d is None:
        return notation.missing(den.ref)
    if d <= 0:
        raise RatioError(f"{num.ref} / {den.ref}: the denominator must be positive, not {d}")
    top = abs(n) * 100 * 10**places
    q = (2 * top + d) // (2 * d)  # round half up, on the magnitude
    if q >= _WORDS_FROM * 10**places:
        raise RatioError(f"{num.ref} / {den.ref}: a share of a million percent or more is not a share")
    return (q if n >= 0 else -q), top % d == 0


def _scaled(num: Fact, den: Fact, places: int) -> tuple[bool, Decimal, bool] | str:
    """(negative?, |percent| as a Decimal, exact?), or the stub placeholder."""
    p = _percent(num, den, places)
    if isinstance(p, str):
        return p
    q, exact = p
    with localcontext() as ctx:
        ctx.prec = len(str(abs(q))) + 8  # the default 28 digits would round a long quotient
        return q < 0, Decimal(abs(q)).scaleb(-places), exact


def share(num: Fact, den: Fact, places: int = 1) -> str:
    """`num / den` as a percent to `places` decimals: `share(D, fact)` is `36.8%`, an even half is `50%`."""
    s = _scaled(num, den, places)
    if isinstance(s, str):
        return s
    neg, d, _ = s
    return f"{notation.MINUS if neg else ''}{_plain(d)}%"


def share_spoken(num: Fact, den: Fact, places: int = 0) -> str:
    """The share aloud: `about thirty-seven percent`, or `fifty percent` when nothing was lost."""
    s = _scaled(num, den, places)
    if isinstance(s, str):
        return s
    neg, d, exact = s
    out = f"{'minus ' if neg else ''}{_say_decimal(d)} percent"
    return out if exact else f"about {out}"
