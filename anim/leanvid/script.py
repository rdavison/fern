"""Episode scripts: `episodes/eNN/script.toml`, parsed, resolved and checked.

Format
------

    [episode]
    id = "e01"
    title = "Every hand, once"

    [[beat]]
    id = "party"                       # [a-z][a-z0-9_]*, unique; BeatScene calls beat_party()
    kind = "content"                   # content | recap | model | qualifier
    say = "That makes {f:handshakes_ten#value|spoken} handshakes."
    hold = 0.5                         # seconds of silence after the speech (default 0)
    facts = ["handshakes_ten#value|digits"]   # facts this beat uses, on screen or aloud

`say` is the narration. A placeholder `{f:REF|STYLE}` is replaced by the fact `REF` formatted by
`fmt.STYLE`. `REF` is a fact key, optionally with a role and element indices:
`handshakes_ten#people`, `handshakes_up_to[3]`. STYLE is one of `STYLES`
(`digits rounded sci spoken spoken_sci factorial factorial_spoken`) and is required. Outside
placeholders, `say` may not contain a digit: every number comes from a fact.

Ratios
------

A share of one fact in another, like D(n) / n!, is written with two refs and a slash:

    say = "About {f:derangements#value/orderings#value|pct_spoken} of orderings leave nobody home."
    facts = ["derangements#value/orderings#value|pct"]    # lists both facts, on-screen style pct

`{f:NUM/DEN|STYLE}` formats NUM over DEN (each a single integer fact: `key`, `key#role`, `key[3]`,
never a list) in one of `RATIO_STYLES`: `pct` (`36.8%`), `pct0` (`37%`), `pct_spoken` (`about
thirty-seven percent`) and `pct_spoken1` (`about thirty-six point eight percent`). The quotient is
rounded exactly in integer arithmetic (`fmt.share`); the denominator must be positive. Both refs
follow the rules of any fact ref: each must be listed in `facts` (a `NUM/DEN|STYLE` entry lists both
and checks the style), each counts as mentioned in this beat, and a ratio style is refused on a
single ref, a plain style on a ratio. `BeatScene.ratio(num, den, style)` is the on-screen form.

`facts` lists every fact the beat uses. Each entry is `REF` or `REF|STYLE`; the style says how the
fact is drawn on screen (a `BigNumber` in digits declares `REF|digits`). Every placeholder's `REF`
must be listed. `BeatScene.fact(ref, style)` refuses an on-screen use the beat did not declare.

Kinds: `content`, plus the overhead kinds `recap`, `model` and `qualifier`, which `leanvid budget`
sums from `cues.json`.

Exact digits once
---------------------------------

A fact may be shown or said in the `digits` style only in the beat where the episode first mentions
it. Every later beat must use `rounded`, `sci`, `spoken` or `spoken_sci` (below a million `rounded`
renders the same digits, so small numbers lose nothing). A mention is any placeholder or `facts`
entry; mentions are ordered by beat, and one beat counts as one moment (its narration and its
picture may both carry the digits). Facts are identified by their full ref, so two roles of one
theorem are two facts. `parse` raises `DigitsOnceError` naming the beat that broke the rule.

Timing
------

`Beat.words` counts the resolved narration's words (whitespace- and hyphen-separated, so
"thirty-four" is two). `Beat.speech(wpm)` is `words / wpm` minutes, and `Beat.duration(wpm)` adds
`hold`. `wpm` is `config.toml`'s inclusive rate.
"""

from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

from leanvid import ANIM, fmt
from leanvid.facts import Fact, FactBook, FactError, FactList
from leanvid.facts import book as default_book

__all__ = [
    "EPISODES",
    "KINDS",
    "OVERHEAD_KINDS",
    "RATIO_STYLES",
    "STYLES",
    "Beat",
    "DigitsOnceError",
    "Mention",
    "Script",
    "ScriptError",
    "check_ratio_style",
    "check_style",
    "format_fact",
    "format_ratio",
    "format_ref",
    "is_ratio",
    "load",
    "parse",
    "resolve_ratio",
    "resolve_ref",
    "script_path",
]

EPISODES = ANIM / "episodes"

KINDS = ("content", "recap", "model", "qualifier")
OVERHEAD_KINDS = frozenset({"recap", "model", "qualifier"})

STYLES: dict[str, Callable[[Fact], str]] = {
    "digits": fmt.digits,
    "rounded": fmt.rounded,
    "sci": fmt.sci,
    "spoken": fmt.spoken,
    "spoken_sci": fmt.spoken_sci,
    "factorial": fmt.factorial,
    "factorial_spoken": lambda f: fmt.factorial(f, aloud=True),
}

RATIO_STYLES: dict[str, Callable[[Fact, Fact], str]] = {
    "pct": fmt.share,
    "pct0": lambda n, d: fmt.share(n, d, places=0),
    "pct_spoken": fmt.share_spoken,
    "pct_spoken1": lambda n, d: fmt.share_spoken(n, d, places=1),
}
"""Styles that take `NUM/DEN` (two facts), written `{f:NUM/DEN|STYLE}`; disjoint from `STYLES`."""

_ID = re.compile(r"[a-z][a-z0-9_]*")
_REF = re.compile(r"(?P<key>[A-Za-z_][A-Za-z0-9_.]*)(?:#(?P<role>[A-Za-z_][A-Za-z0-9_]*))?(?P<idx>(?:\[[0-9]+\])*)")
_PLACEHOLDER = re.compile(r"\{f:(?P<ref>[^|{}]*)(?:\|(?P<style>[^{}]*))?\}")
_WORD = re.compile(r"[^\s\-–—]+")
_BEAT_FIELDS = {"id", "kind", "say", "hold", "facts"}


class ScriptError(Exception):
    """A malformed script, an unknown fact or style, or a broken rule."""


class DigitsOnceError(ScriptError):
    """A fact in the `digits` style after the beat of its first mention."""


def resolve_ref(book: FactBook, ref: str) -> Fact:
    """`key`, `key#role`, `key[3]`, `key#role[0][1]` -> the Fact."""
    m = _REF.fullmatch(ref.strip())
    if not m:
        raise ScriptError(f"bad fact reference {ref!r}")
    try:
        f = book.fact(m["key"], m["role"])
        for i in re.findall(r"\[([0-9]+)\]", m["idx"]):
            f = f[int(i)]  # type: ignore[index]
    except (FactError, TypeError) as e:
        raise ScriptError(f"{ref}: {e}") from e
    return f


def is_ratio(ref: str) -> bool:
    """True for a `NUM/DEN` reference."""
    return "/" in ref


def resolve_ratio(book: FactBook, ref: str) -> tuple[Fact, Fact]:
    """`num/den` -> (numerator Fact, denominator Fact). Each side is a `resolve_ref` ref naming one fact."""
    parts = ref.split("/")
    if len(parts) != 2 or not all(p.strip() for p in parts):
        raise ScriptError(f"bad ratio reference {ref!r}: write NUM/DEN, one slash, two fact refs")
    num, den = (resolve_ref(book, p) for p in parts)
    for f in (num, den):
        if isinstance(f, FactList):
            raise ScriptError(f"{ref}: {f.ref} is a list; a ratio takes single facts (index one: key[3])")
    return num, den


def format_ratio(num: Fact, den: Fact, style: str) -> str:
    try:
        fn = RATIO_STYLES[style]
    except KeyError:
        hint = " (a plain style takes one fact, not NUM/DEN)" if style in STYLES else ""
        raise ScriptError(
            f"{num.ref}/{den.ref}: unknown ratio style {style!r} (ratio styles: {list(RATIO_STYLES)}){hint}"
        ) from None
    try:
        return fn(num, den)
    except (TypeError, FactError, fmt.RatioError) as e:
        raise ScriptError(f"{num.ref}/{den.ref}: cannot be drawn in the {style} style: {e}") from e


def check_ratio_style(num: Fact, den: Fact, style: str) -> None:
    """Raise `ScriptError` unless `style` is a ratio style that formats `num / den`."""
    format_ratio(num, den, style)


def format_ref(book: FactBook, ref: str, style: str) -> str:
    """A placeholder's output: the fact `ref` (or the ratio `NUM/DEN`) in `style`."""
    if is_ratio(ref):
        return format_ratio(*resolve_ratio(book, ref), style)
    return format_fact(resolve_ref(book, ref), style)


def format_fact(f: Fact, style: str) -> str:
    try:
        fn = STYLES[style]
    except KeyError:
        hint = " (a ratio style takes NUM/DEN: {f:NUM/DEN|%s})" % style if style in RATIO_STYLES else ""
        raise ScriptError(f"{f.ref}: unknown style {style!r} (styles: {list(STYLES)}){hint}") from None
    try:
        return fn(f)
    except (TypeError, FactError) as e:
        raise ScriptError(f"{f.ref}: cannot be drawn in the {style} style: {e}") from e


def check_style(f: Fact, style: str) -> None:
    """Raise `ScriptError` unless `style` formats `f`, or, for a list fact, each of its elements."""
    if isinstance(f, FactList):
        for e in f:
            check_style(e, style)
    else:
        format_fact(f, style)


@dataclass(frozen=True)
class Mention:
    ref: str  # the resolved Fact.ref, e.g. "handshakes_ten#people"
    style: str | None  # None: listed in `facts` without an on-screen style
    spoken: bool  # True for a `say` placeholder


@dataclass(frozen=True)
class Beat:
    id: str
    kind: str
    say: str
    """The narration as written, placeholders intact."""
    text: str
    """The narration with placeholders resolved."""
    hold: float
    facts: tuple[str, ...]
    """Resolved refs of every fact the beat uses, in `facts` order."""
    screen_styles: dict[str, frozenset[str]]
    """For each ref, the on-screen styles the beat declared (`REF|STYLE` entries); a ratio entry is
    keyed `NUM/DEN` by the two resolved refs."""
    mentions: tuple[Mention, ...]
    index: int

    @property
    def method(self) -> str:
        """The `BeatScene` method that draws this beat."""
        return f"beat_{self.id}"

    @property
    def overhead(self) -> bool:
        return self.kind in OVERHEAD_KINDS

    @property
    def words(self) -> int:
        return len(_WORD.findall(self.text))

    def speech(self, wpm: float) -> float:
        """Estimated seconds of narration at `wpm` words per minute (pauses included)."""
        return self.words * 60.0 / wpm  # seconds per minute

    def duration(self, wpm: float) -> float:
        return self.speech(wpm) + self.hold


@dataclass(frozen=True)
class Script:
    episode: str
    title: str
    beats: tuple[Beat, ...]
    first_beat: dict[str, int]
    """For each fact ref, the index of the beat that first mentions it."""
    path: Path | None = None

    def beat(self, beat_id: str) -> Beat:
        for b in self.beats:
            if b.id == beat_id:
                return b
        raise ScriptError(f"no beat {beat_id!r} in {self.episode}")

    def digits_allowed(self, ref: str, beat: Beat) -> bool:
        """True when `ref` may appear in the digits style in `beat` (its first-mention beat)."""
        return self.first_beat.get(ref) == beat.index

    def total(self, wpm: float) -> float:
        return sum(b.duration(wpm) for b in self.beats)


def _entry(raw: object, where: str) -> tuple[str, str | None]:
    if not isinstance(raw, str) or not raw.strip():
        raise ScriptError(f"{where}: facts entries are non-empty strings")
    ref, sep, style = raw.partition("|")
    return ref.strip(), (style.strip() if sep else None)


def parse(source: str, *, book: FactBook | None = None, path: Path | None = None) -> Script:
    """Parse a script from TOML text; resolve its facts and check every rule above."""
    where = str(path) if path else "<script>"
    try:
        doc = tomllib.loads(source)
    except tomllib.TOMLDecodeError as e:
        raise ScriptError(f"{where}: {e}") from e
    book = book if book is not None else default_book()

    if unknown := set(doc) - {"episode", "beat"}:
        raise ScriptError(f"{where}: unknown top-level keys {sorted(unknown)}")
    ep = doc.get("episode")
    if not isinstance(ep, dict) or set(ep) != {"id", "title"}:
        raise ScriptError(f"{where}: [episode] needs exactly `id` and `title`")
    if not all(isinstance(ep[k], str) and ep[k] for k in ep):
        raise ScriptError(f"{where}: [episode] id and title are non-empty strings")
    raw_beats = doc.get("beat")
    if not isinstance(raw_beats, list) or not raw_beats:
        raise ScriptError(f"{where}: no [[beat]] entries")

    beats: list[Beat] = []
    first: dict[str, int] = {}
    seen: set[str] = set()
    for i, raw in enumerate(raw_beats):
        bw = f"{where}: beat {i + 1}"
        if not isinstance(raw, dict):
            raise ScriptError(f"{bw}: not a table")
        if unknown := set(raw) - _BEAT_FIELDS:
            raise ScriptError(f"{bw}: unknown fields {sorted(unknown)}")
        bid = raw.get("id")
        if not isinstance(bid, str) or not _ID.fullmatch(bid):
            raise ScriptError(f"{bw}: id {bid!r} must match [a-z][a-z0-9_]*")
        if bid in seen:
            raise ScriptError(f"{bw}: duplicate id {bid!r}")
        seen.add(bid)
        bw = f"{where}: beat {bid!r}"
        kind = raw.get("kind")
        if kind not in KINDS:
            raise ScriptError(f"{bw}: kind {kind!r} is not one of {KINDS}")
        say = raw.get("say", "")
        if not isinstance(say, str):
            raise ScriptError(f"{bw}: say must be a string")
        hold = raw.get("hold", 0)
        if not isinstance(hold, (int, float)) or isinstance(hold, bool) or hold < 0:
            raise ScriptError(f"{bw}: hold must be a non-negative number of seconds")
        facts_raw = raw.get("facts", [])
        if not isinstance(facts_raw, list):
            raise ScriptError(f"{bw}: facts must be a list")

        mentions: list[Mention] = []
        refs: list[str] = []
        screen: dict[str, set[str]] = {}
        for entry in facts_raw:
            ref, style = _entry(entry, bw)
            if is_ratio(ref):
                num, den = resolve_ratio(book, ref)
                if style is None:
                    raise ScriptError(f"{bw}: ratio entry {entry!r} needs a style (|pct, ...)")
                check_ratio_style(num, den, style)
                screen.setdefault(f"{num.ref}/{den.ref}", set()).add(style)
                for f in (num, den):
                    if f.ref not in refs:
                        refs.append(f.ref)
                    mentions.append(Mention(f.ref, style, spoken=False))
                continue
            f = resolve_ref(book, ref)
            if style is not None:
                check_style(f, style)  # the style exists and applies (to each element of a list)
                screen.setdefault(f.ref, set()).add(style)
            if f.ref not in refs:
                refs.append(f.ref)
            mentions.append(Mention(f.ref, style, spoken=False))

        def sub(m: re.Match) -> str:
            if m["style"] is None or not m["style"].strip():
                raise ScriptError(f"{bw}: placeholder {m[0]!r} needs a style (|digits, |spoken, ...)")
            style = m["style"].strip()
            if is_ratio(m["ref"]):
                num, den = resolve_ratio(book, m["ref"])
                for f in (num, den):
                    if f.ref not in refs:
                        raise ScriptError(f"{bw}: placeholder {m[0]!r} uses {f.ref!r}, which `facts` does not list")
                out = format_ratio(num, den, style)
                mentions.extend(Mention(f.ref, style, spoken=True) for f in (num, den))
                return out
            f = resolve_ref(book, m["ref"])
            if f.ref not in refs:
                raise ScriptError(f"{bw}: placeholder {m[0]!r} uses {f.ref!r}, which `facts` does not list")
            mentions.append(Mention(f.ref, style, spoken=True))
            return format_fact(f, style)

        bare = _PLACEHOLDER.sub("", say)
        if "{" in bare or "}" in bare:
            raise ScriptError(f"{bw}: stray brace in say (placeholders are {{f:REF|STYLE}})")
        if re.search(r"[0-9]", bare):
            raise ScriptError(f"{bw}: a digit outside a placeholder; numbers come from facts")
        text = _PLACEHOLDER.sub(sub, say)

        for mn in mentions:
            first.setdefault(mn.ref, i)
            if mn.style == "digits" and first[mn.ref] != i:
                raise DigitsOnceError(
                    f"{bw}: {mn.ref} in the digits style, but it was first mentioned in beat "
                    f"{beats[first[mn.ref]].id!r}; after the first mention use rounded/sci/spoken"
                )

        beats.append(
            Beat(
                id=bid,
                kind=kind,
                say=say,
                text=text,
                hold=float(hold),
                facts=tuple(refs),
                screen_styles={k: frozenset(v) for k, v in screen.items()},
                mentions=tuple(mentions),
                index=i,
            )
        )

    return Script(episode=ep["id"], title=ep["title"], beats=tuple(beats), first_beat=first, path=path)


def script_path(episode: str) -> Path:
    """`anim/episodes/<episode>/script.toml`."""
    return EPISODES / episode / "script.toml"


def load(episode_or_path: str | Path, *, book: FactBook | None = None) -> Script:
    """Load `episodes/<episode>/script.toml`, or a script at an explicit path."""
    p = Path(episode_or_path)
    path = p if p.suffix == ".toml" else script_path(str(episode_or_path))
    try:
        source = path.read_text(encoding="utf-8")
    except OSError as e:
        raise ScriptError(f"cannot read {path}: {e}") from e
    return parse(source, book=book, path=path)

