"""Script parsing, placeholder resolution, the digits-once rule and beat timing."""

from __future__ import annotations

import pytest

from leanvid import fmt, script
from conftest import eval_fact

from leanvid.script import DigitsOnceError, ScriptError


def toml(*beats: str, title: str = "Test") -> str:
    head = f'[episode]\nid = "t"\ntitle = "{title}"\n'
    return head + "".join(f"\n[[beat]]\n{b}\n" for b in beats)


def beat(bid: str, say: str = "", facts: list[str] | None = None, kind: str = "content", hold: float | None = None) -> str:
    out = f'id = "{bid}"\nkind = "{kind}"\nsay = "{say}"\n'
    if hold is not None:
        out += f"hold = {hold}\n"
    if facts is not None:
        out += "facts = [" + ", ".join(f'"{f}"' for f in facts) + "]\n"
    return out


def parse(*beats: str, book):
    return script.parse(toml(*beats), book=book)


# --- parsing ------------------------------------------------------------------------------------


def test_parses_beats_in_order(book):
    s = parse(beat("a", "hello there", kind="content", hold=0.5), beat("b", "again", kind="recap"), book=book)
    assert s.episode == "t" and s.title == "Test"
    assert [b.id for b in s.beats] == ["a", "b"]
    assert s.beats[0].hold == 0.5 and s.beats[1].hold == 0.0
    assert s.beats[1].overhead and not s.beats[0].overhead
    assert s.beat("b").method == "beat_b"


def test_kinds_include_overhead_kinds():
    assert set(script.KINDS) >= {"content", "recap", "model", "qualifier"}
    assert script.OVERHEAD_KINDS == {"recap", "model", "qualifier"}


@pytest.mark.parametrize(
    "bad",
    [
        beat("a", kind="padding"),
        beat("A-b"),
        'id = "a"\nkind = "content"\nsay = "x"\nextra = 1\n',
        'id = "a"\nkind = "content"\nhold = -1\n',
    ],
)
def test_rejects_malformed_beats(book, bad):
    with pytest.raises(ScriptError):
        parse(bad, book=book)


def test_rejects_duplicate_ids(book):
    with pytest.raises(ScriptError, match="duplicate"):
        parse(beat("a"), beat("a"), book=book)


def test_rejects_missing_episode_table(book):
    with pytest.raises(ScriptError):
        script.parse('[[beat]]\nid = "a"\nkind = "content"\n', book=book)


def test_load_from_path(tmp_path, book):
    p = tmp_path / "script.toml"
    p.write_text(toml(beat("a", "hi")), encoding="utf-8")
    s = script.load(p, book=book)
    assert s.path == p and s.beats[0].text == "hi"


# --- placeholders -------------------------------------------------------------------------------


def test_placeholders_resolve_through_fmt(book):
    s = parse(
        beat("a", "{f:two_mul_handshakes|spoken} hands, {f:handshakes_eleven|digits} handshakes", facts=["two_mul_handshakes", "handshakes_eleven"]),
        book=book,
    )
    expected = f"{fmt.spoken(book['two_mul_handshakes'])} hands, {fmt.digits(book['handshakes_eleven'])} handshakes"
    assert s.beats[0].text == expected
    assert s.beats[0].facts == ("two_mul_handshakes", "handshakes_eleven")


def test_role_and_index_refs(book):
    s = parse(
        beat("a", "{f:handshakes_ten#people|rounded} and {f:handshakes_up_to[3]|rounded}",
             facts=["handshakes_ten#people", "handshakes_up_to[3]"]),
        book=book,
    )
    runner = book.fact("handshakes_ten", "people")
    first = book["handshakes_up_to"][3]
    assert s.beats[0].text == f"{fmt.rounded(runner)} and {fmt.rounded(first)}"
    assert s.beats[0].facts == (runner.ref, first.ref)


@pytest.mark.parametrize(
    "say, facts, match",
    [
        ("{f:handshakes_eleven} slots", ["handshakes_eleven"], "needs a style"),
        ("{f:handshakes_eleven|loud} slots", ["handshakes_eleven"], "unknown style"),
        ("{f:handshakes_eleven|spoken} slots", [], "does not list"),
        ("{f:no_such_fact|spoken}", ["no_such_fact"], "no fact"),
        ("there are 96 slots", [], "digit"),
        ("a stray { brace", [], "brace"),
    ],
)
def test_placeholder_errors(book, say, facts, match):
    with pytest.raises(ScriptError, match=match):
        parse(beat("a", say, facts=facts), book=book)


def test_facts_entry_style_is_checked(book):
    with pytest.raises(ScriptError, match="unknown style"):
        parse(beat("a", facts=["handshakes_eleven|huge"]), book=book)
    s = parse(beat("a", facts=["handshakes_eleven|digits"]), book=book)
    assert s.beats[0].screen_styles == {"handshakes_eleven": frozenset({"digits"})}


def test_a_list_fact_style_applies_to_each_element(book):
    parse(beat("a", facts=["handshakes_up_to|rounded"]), book=book)
    with pytest.raises(ScriptError, match="cannot be drawn"):
        parse(beat("a", facts=["small_party_guard|digits"]), book=book)  # a flag, not a number


# --- exact digits once --------------------------------------------------------------------------


def test_digits_on_first_mention_then_rounded_is_fine(book):
    s = parse(
        beat("a", "{f:handshakes_big#value|digits}", facts=["handshakes_big#value|digits"]),
        beat("b", "{f:handshakes_big#value|spoken_sci}", facts=["handshakes_big#value|rounded"]),
        beat("c", "{f:handshakes_big#value|spoken}", facts=["handshakes_big#value|sci"]),
        book=book,
    )
    a, b, _ = s.beats
    assert s.first_beat["handshakes_big#value"] == 0
    assert s.digits_allowed("handshakes_big#value", a) and not s.digits_allowed("handshakes_big#value", b)


def test_digits_twice_in_one_beat_is_one_mention(book):
    parse(beat("a", "{f:handshakes_big#value|digits}", facts=["handshakes_big#value|digits"]), book=book)


def test_digits_in_a_later_beat_is_refused(book):
    with pytest.raises(DigitsOnceError, match="'a'"):
        parse(
            beat("a", "{f:handshakes_big#value|digits}", facts=["handshakes_big#value"]),
            beat("b", "{f:handshakes_big#value|digits}", facts=["handshakes_big#value"]),
            book=book,
        )


def test_digits_after_a_rounded_first_mention_is_refused(book):
    with pytest.raises(DigitsOnceError):
        parse(
            beat("a", "{f:handshakes_big#value|rounded}", facts=["handshakes_big#value"]),
            beat("b", facts=["handshakes_big#value|digits"]),
            book=book,
        )


def test_a_bare_facts_listing_counts_as_a_mention(book):
    with pytest.raises(DigitsOnceError):
        parse(beat("a", facts=["handshakes_eleven"]), beat("b", facts=["handshakes_eleven|digits"]), book=book)


def test_roles_are_separate_facts(book):
    parse(
        beat("a", "{f:handshakes_ten#people|digits}", facts=["handshakes_ten#people"]),
        beat("b", "{f:handshakes_ten#value|digits}", facts=["handshakes_ten#value"]),
        book=book,
    )


# --- ratios ---------------------------------------------------------------------------------------


@pytest.fixture
def share_book(make_book):
    """`part` out of `whole` is 368 / 1000 (36.8%); `zero` is a zero denominator, `flag` is no number."""
    return make_book(
        [
            eval_fact("part", "Nat", "368"),
            eval_fact("whole", "Nat", "1000"),
            eval_fact("zero", "Nat", "0"),
            eval_fact("flag", "Bool", True),
            eval_fact("parts", "List Nat", ["1", "2", "3"]),
        ]
    )


def test_ratio_placeholder(share_book):
    s = parse(
        beat(
            "a",
            "It is {f:part/whole|pct}, that is {f:part/whole|pct_spoken}, or {f:part/whole|pct0} and {f:part/whole|pct_spoken1}.",
            facts=["part", "whole"],
        ),
        book=share_book,
    )
    b = s.beats[0]
    assert b.text == "It is 36.8%, that is about thirty-seven percent, or 37% and thirty-six point eight percent."
    assert b.facts == ("part", "whole")
    assert [(m.ref, m.style, m.spoken) for m in b.mentions[2:4]] == [("part", "pct", True), ("whole", "pct", True)]


def test_ratio_facts_entry_lists_both_operands(share_book):
    s = parse(beat("a", "About {f:part/whole|pct_spoken}.", facts=["part/whole|pct"]), book=share_book)
    b = s.beats[0]
    assert b.facts == ("part", "whole")
    assert b.screen_styles == {"part/whole": frozenset({"pct"})}
    assert s.first_beat == {"part": 0, "whole": 0}


def test_ratio_refs_may_carry_roles_and_indices(book):
    s = parse(
        beat(
            "a",
            "{f:handshakes_ten#value/handshakes_big#value|pct}",
            facts=["handshakes_ten#value", "handshakes_big#value"],
        ),
        book=book,
    )
    n, d = book.fact("handshakes_ten", "value"), book.fact("handshakes_big", "value")
    assert s.beats[0].text == fmt.share(n, d)
    s = parse(
        beat("a", "{f:handshakes_up_to[3]/handshakes_up_to[5]|pct0}", facts=["handshakes_up_to[3]", "handshakes_up_to[5]"]),
        book=book,
    )
    assert len(s.beats[0].facts) == 2
    assert s.beats[0].text == fmt.share(book["handshakes_up_to"][3], book["handshakes_up_to"][5], places=0)


@pytest.mark.parametrize(
    "say, facts, match",
    [
        ("{f:part/whole|pct}", ["part"], "'whole', which `facts` does not list"),
        ("{f:part/whole|pct}", ["whole"], "'part', which `facts` does not list"),
        ("{f:part/whole}", ["part", "whole"], "needs a style"),
        ("{f:part/whole|spoken}", ["part", "whole"], "unknown ratio style.*plain style takes one fact"),
        ("{f:part|pct}", ["part"], "unknown style.*ratio style takes NUM/DEN"),
        ("{f:part/whole|loud}", ["part", "whole"], "unknown ratio style"),
        ("{f:part/whole/part|pct}", ["part", "whole"], "bad ratio reference"),
        ("{f:part/|pct}", ["part"], "bad ratio reference"),
        ("{f:part/nothing|pct}", ["part", "nothing"], "no fact"),
        ("{f:part/zero|pct}", ["part", "zero"], "denominator must be positive"),
        ("{f:part/flag|pct}", ["part", "flag"], "cannot be drawn"),
        ("{f:parts/whole|pct}", ["parts", "whole"], "is a list"),
        ("{f:part/whole|pct}", ["part/whole"], "needs a style"),
    ],
)
def test_ratio_errors(share_book, say, facts, match):
    with pytest.raises(ScriptError, match=match):
        parse(beat("a", say, facts=facts), book=share_book)


def test_ratio_facts_entry_errors(share_book):
    with pytest.raises(ScriptError, match="unknown ratio style"):
        parse(beat("a", facts=["part/whole|digits"]), book=share_book)
    with pytest.raises(ScriptError, match="no fact"):
        parse(beat("a", facts=["part/nothing|pct"]), book=share_book)


def test_a_ratio_mention_is_a_mention_for_digits_once(share_book):
    with pytest.raises(DigitsOnceError):
        parse(
            beat("a", "{f:part/whole|pct}", facts=["part", "whole"]),
            beat("b", facts=["part|digits"]),
            book=share_book,
        )


def test_ratio_resolves_in_a_description_and_the_helpers(share_book):
    assert script.format_ref(share_book, "part/whole", "pct") == "36.8%"
    assert script.format_ref(share_book, "part", "digits") == "368"
    assert script.is_ratio("a/b") and not script.is_ratio("a#b[3]")
    assert set(script.RATIO_STYLES).isdisjoint(script.STYLES)


# --- timing -------------------------------------------------------------------------------------


def test_words_and_duration(book):
    s = parse(beat("a", "one two three-four five", hold=1.5), book=book)
    b = s.beats[0]
    assert b.words == 5  # the hyphenated word is two spoken words
    assert b.speech(60) == pytest.approx(5.0)
    assert b.duration(60) == pytest.approx(6.5)
    assert s.total(60) == pytest.approx(6.5)


def test_words_count_the_resolved_text(book):
    s = parse(beat("a", "{f:handshakes_eleven|spoken}", facts=["handshakes_eleven"]), book=book)
    assert s.beats[0].words == len(fmt.spoken(book["handshakes_eleven"]).replace("-", " ").split())
