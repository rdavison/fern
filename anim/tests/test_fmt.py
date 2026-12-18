"""fmt: the only number-to-string exit, and its rounding conventions.

Exact strings are checked on synthetic values chosen for their shape. The demo export is checked by
form only, so no exported result is typed here.
"""

from __future__ import annotations

import re

import pytest
from conftest import doc_with, eval_fact, stub_fact

from leanvid import fmt
from leanvid.facts import MissingValue, NotAFact

SUPERS = "⁰¹²³⁴⁵⁶⁷⁸⁹"
BANNED = ("quintillion", "quadrillion", "sextillion", "septillion", "octillion", "nonillion")


@pytest.mark.parametrize(
    "v, want",
    [(0, "0"), (7, "7"), (1234, "1,234"), (12_345_678, "12,345,678"), (-4321, "−4,321")],
)
def test_digits(nat, v, want):
    assert fmt.digits(nat(v)) == want


@pytest.mark.parametrize(
    "v, sig, want",
    [
        (4_321_000_000_000_000_000, 2, "4.3 × 10¹⁸"),
        (4_351_000_000_000_000_000, 2, "4.4 × 10¹⁸"),  # half up
        (9_960_000_000_000_000_000, 2, "1 × 10¹⁹"),  # carries into the exponent
        (1_000_000_000, 2, "1 × 10⁹"),
        (12, 2, "1.2 × 10¹"),
        (123_456_789_012_345_678_901_234_567_890_123, 3, "1.23 × 10³²"),  # beyond float precision
        (-25_000, 2, "−2.5 × 10⁴"),
        (0, 2, "0"),
    ],
)
def test_sci(nat, v, sig, want):
    assert fmt.sci(nat(v), sig) == want


@pytest.mark.parametrize(
    "v, want",
    [
        (987_654, "987,654"),  # below a million: exact digits
        (1_234_567, "1.23 million"),
        (12_345_678_901, "12.3 billion"),
        (12_345_678_901_234, "12.3 trillion"),
        (2_000_000_000_000, "2 trillion"),
        (999_999_999_999_999, "1 × 10¹⁵"),  # rounds up past the words range
        (4_321_000_000_000_000_000, "4.3 × 10¹⁸"),
    ],
)
def test_rounded(nat, v, want):
    assert fmt.rounded(nat(v)) == want


@pytest.mark.parametrize(
    "v, want",
    [
        (0, "zero"),
        (13, "thirteen"),
        (42, "forty-two"),
        (100, "one hundred"),
        (305, "three hundred and five"),
        (1001, "one thousand and one"),
        (4321, "four thousand three hundred and twenty-one"),
        (987_654, "nine hundred and eighty-seven thousand six hundred and fifty-four"),
        (-12, "minus twelve"),
        (12_345_678_901_234, "about twelve point three trillion"),
        (2_000_000_000_000, "two trillion"),  # exact: no "about"
        (4_321_000_000_000_000_000, "about four point three billion billion"),
    ],
)
def test_spoken(nat, v, want):
    assert fmt.spoken(nat(v)) == want


@pytest.mark.parametrize(
    "v, want",
    [
        (4_321_000_000_000_000_000, "about four point three billion billion"),
        (4_300_000_000_000_000_000, "four point three billion billion"),
        (43_210_000_000_000_000, "about forty-three million billion"),
        (12_345_678_901_234, "about twelve trillion"),
        (5_000, "five thousand"),
    ],
)
def test_spoken_sci(nat, v, want):
    assert fmt.spoken_sci(nat(v)) == want


def test_never_quintillion(nat):
    for e in range(0, 40):
        f = nat(7 * 10**e + 3)
        for out in (fmt.rounded(f), fmt.spoken(f), fmt.spoken_sci(f), fmt.sci(f)):
            assert not any(b in out for b in BANNED), out


def test_factorial(nat):
    f = nat(12)
    assert fmt.factorial(f) == "12!"
    assert fmt.factorial(f, aloud=True) == "twelve factorial"


def test_bare_values_are_refused():
    for bare in (6701, 7.6, "6701", None):
        with pytest.raises(NotAFact):
            fmt.digits(bare)


def test_non_integer_facts_are_refused(make_book):
    b = make_book([eval_fact("c", "Char", "e"), eval_fact("l", "List Nat", ["1"])])
    with pytest.raises(TypeError):
        fmt.digits(b["c"])
    with pytest.raises(TypeError):
        fmt.digits(b["l"])


def test_statement_only_facts_are_refused(book):
    with pytest.raises(MissingValue):
        fmt.digits(book["handshakes"])
    with pytest.raises(NotAFact):
        fmt.digits(book["handshakes_ten"])  # two roles: say which


def test_value_less_stub_formats_as_placeholder(make_book):
    from conftest import doc_with

    b = make_book([eval_fact("n", "Nat", "1")], stub=doc_with([stub_fact("later")]))
    for fn in (fmt.digits, fmt.rounded, fmt.sci, fmt.spoken, fmt.spoken_sci, fmt.factorial):
        assert fn(b["later"]) == "⟨later⟩"


# --- the demo export, by form --------------------------------------------------------------------


def test_demo_digits_round_trip(book):
    for f in (book["two_mul_handshakes"], book["handshakes_eleven"], book.fact("handshakes_big", "value")):
        assert fmt.digits(f).replace(",", "") == str(f.value)


def test_demo_millions_are_words(book):
    f = book.fact("handshakes_big", "value")
    assert re.fullmatch(r"[0-9]+(\.[0-9]+)? million", fmt.rounded(f))
    assert fmt.spoken(f).endswith(" million")


def test_demo_factorial_from_role(book):
    n = book.fact("handshakes_ten", "people")
    assert fmt.factorial(n) == fmt.digits(n) + "!"


# --- shares ---------------------------------------------------------------------------------------


@pytest.fixture
def pair(make_book):
    """Two Facts, `num` and `den`, with the given integer values."""

    def make(n: int, d: int):
        t = lambda v: "Int" if v < 0 else "Nat"  # noqa: E731
        b = make_book([eval_fact("num", t(n), str(n)), eval_fact("den", t(d), str(d))])
        return b["num"], b["den"]

    return make


@pytest.mark.parametrize(
    "n, d, pct, pct0, said, said1",
    [
        (368, 1000, "36.8%", "37%", "about thirty-seven percent", "thirty-six point eight percent"),  # exact at one place: no "about"
        (1, 2, "50%", "50%", "fifty percent", "fifty percent"),  # exact: no "about", no ".0"
        (1, 3, "33.3%", "33%", "about thirty-three percent", "about thirty-three point three percent"),
        (2, 3, "66.7%", "67%", "about sixty-seven percent", "about sixty-six point seven percent"),
        (1, 8, "12.5%", "13%", "about thirteen percent", "twelve point five percent"),  # half up
        (1, 16, "6.3%", "6%", "about six percent", "about six point three percent"),
        (0, 7, "0%", "0%", "zero percent", "zero percent"),
        (7, 7, "100%", "100%", "one hundred percent", "one hundred percent"),
        (3, 2, "150%", "150%", "one hundred and fifty percent", "one hundred and fifty percent"),
        (-1, 3, "−33.3%", "−33%", "about minus thirty-three percent", "about minus thirty-three point three percent"),
    ],
)
def test_share(pair, n, d, pct, pct0, said, said1):
    num, den = pair(n, d)
    assert fmt.share(num, den) == pct
    assert fmt.share(num, den, places=0) == pct0
    assert fmt.share_spoken(num, den) == said
    assert fmt.share_spoken(num, den, places=1) == said1


def test_share_places(pair):
    num, den = pair(1, 7)
    assert [fmt.share(num, den, places=p) for p in (0, 1, 2, 3)] == ["14%", "14.3%", "14.29%", "14.286%"]


def test_share_is_exact_past_float_precision(pair):
    # 1 - 10**-40 of the whole: a float quotient would round it to exactly 100.
    d = 10**40
    num, den = pair(d - 1, d)
    assert fmt.share(num, den, places=38) == "99." + "9" * 38 + "%"
    assert fmt.share(num, den, places=1) == "100%"
    # ... and halves that only exact arithmetic sees.
    num, den = pair(5 * 10**27, 10**30)
    assert fmt.share(num, den, places=1) == "0.5%"
    num, den = pair(5 * 10**27 - 1, 10**30)  # just under 0.5%: rounds down to 0 places
    assert fmt.share(num, den, places=0) == "0%" and fmt.share(num, den, places=2) == "0.5%"
    num, den = pair(5 * 10**27, 10**30)
    assert fmt.share(num, den, places=0) == "1%"  # exactly half: up


def test_share_of_two_big_factorial_sized_numbers(pair):
    import math

    n = 30
    f = math.factorial(n)
    d = round(f / math.e)  # about f/e; the quotient is about 36.8%
    num, den = pair(d, f)
    assert fmt.share(num, den) == "36.8%"
    assert fmt.share_spoken(num, den) == "about thirty-seven percent"


def test_share_refuses_a_bad_denominator(pair):
    for d in (0, -5):
        num, den = pair(1, d)
        with pytest.raises(fmt.RatioError, match="denominator"):
            fmt.share(num, den)
        with pytest.raises(fmt.RatioError):
            fmt.share_spoken(num, den)
    num, den = pair(10**9, 1)
    with pytest.raises(fmt.RatioError, match="million percent"):
        fmt.share(num, den)


def test_share_refuses_bare_values_and_wrong_types(pair, make_book):
    num, den = pair(1, 2)
    for bad in ((1, den), (num, 2), (0.5, den)):
        with pytest.raises(NotAFact):
            fmt.share(*bad)
        with pytest.raises(NotAFact):
            fmt.share_spoken(*bad)
    b = make_book([eval_fact("c", "Char", "e")])
    with pytest.raises(TypeError):
        fmt.share(b["c"], den)
    with pytest.raises(ValueError):
        fmt.share(num, den, places=-1)


def test_share_of_value_less_stubs_is_the_placeholder(make_book, pair):
    b = make_book([eval_fact("n", "Nat", "1")], stub=doc_with([stub_fact("later")]))
    _, den = pair(1, 2)
    assert fmt.share(b["later"], den) == "⟨later⟩"
    assert fmt.share_spoken(den, b["later"]) == "⟨later⟩"


def test_demo_share_by_form(book):
    num, den = book["handshakes_eleven"], book.fact("handshakes_ten", "value")
    assert re.fullmatch(r"[0-9]+(\.[0-9])?%", fmt.share(num, den))
    assert fmt.share_spoken(num, den).endswith(" percent")
