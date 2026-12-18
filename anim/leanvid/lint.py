"""`leanvid lint <ep>`: the vocabulary and numbers rules, enforced.

What it reads, for episode `eNN` under a project root (default `anim/`):

- `episodes/eNN/script.toml`: the narration (`say`), beat order and each beat's facts.
- `registry/eNN.toml`: this episode's term rows, meaning gates, keyed phrases and description.
  `registry/README.md` documents the format with a worked example. An episode with a script and no
  registry file fails with a single hint naming the file to create (a pilot starts that way).
- `registry/*.toml` of every *other* episode: terms and gates are series-wide, so a term named in a
  later episode is also checked here (using it now is using it before its `named_at`).
- `registry/lint.toml`: the series' own rules (meanings, banned phrases, signed aliases, the native
  qualifier). Missing: only the generic rules run.
- `registry/allowed_phrases.toml`: count-free idioms that contain number words ("one by one").
- `scenes/eNN.py`: parsed with `ast`, never imported. Display strings are attributed to beats.

Text units
----------

Every check runs over *units*, each at a position (episode, beat):

- `say`: a beat's narration with each `{f:REF|STYLE}` placeholder replaced by `#`. Placeholders are
  keyed numbers by construction, so their output is never checked for digits or number words; it
  is checked for terms and glyphs (`factorial_spoken` says "factorial").
- `fact`: the on-screen form of each `facts` entry that declares a style (`REF|sci` draws `×` and
  superscripts). Terms and glyphs only.
- `scene`: display strings in `scenes/eNN.py` (below).
- `title`: the script's `[episode] title`, at the registry's `title_at` beat (default: the first).
- `description`: the registry's `[description]` texts, positioned after the last beat.

Scene strings
-------------

A string literal in the scene module is a display string when it is the first argument (or `text=`)
of `Text`, `MarkupText`, `Code`, `Paragraph` or `theme.text`; an argument of `<…caption…>.show`;
the value of a `label`, `labels`, `total_label`, `title`, `caption` or `text` keyword; or any other
literal containing whitespace (prose). f-strings count by their literal parts. Docstrings are never
scanned, and neither are single words outside those contexts (slot names, fact refs, styles).

A string inside `beat_<id>` is at that beat. A string in a helper method, a module function or a
module/class constant is at the earliest beat that reaches it through references
(`self.helper`, `helper`, `CONSTANT`). One that no beat reaches is counted at the first beat.

Rules (generic: always on)
--------------------------

- **number**: a digit or number word not keyed. Keys are placeholders, `[[keyed]]` rows, and
  `allowed_phrases.toml` idioms. "one" and "a" are exempt. No number is ever typed by hand.
- **term** (show, then name): a registered term (or one of its `forms`) used before its
  `named_at`; a `description_only` term outside the description; a `shown_as` word after `named_at`
  that is not a listed alias. Glyphs are terms too: `!`, `×`, `÷`, superscripts, "n choose k"
  (`notation.choose`) and the open bracket (`OpenBracket`), from display strings, `notation`/`fmt`
  references, `"sci"`/`"factorial"` style names in scene code, and styled `facts` entries.
- **latex**: LaTeX-backed manim classes (`MathTex`, `Tex`, `Integer`, `DecimalNumber`, `Table`,
  `Brace`, `Title`, …) and `<sup>` in scene code. No LaTeX is assumed to be installed.
- **registry**, **script**, **scene**: malformed inputs.
- **value** (warning only): scene code reading `.value`. Components and tests are where a fact's
  value may be read; a scene that compares a drawn count with a fact's value is legitimate.

Rules (from `registry/lint.toml`)
---------------------------------

- **meaning**: the words of a `[[meaning]]` before a `[[gate]]` row opens it. A `[[keyed]]` row
  keying the word to a *different* source is a different meaning and passes; keying it to the
  gate's own fact does not open the gate early.
- **gated-fact**: a meaning's `fact` mentioned (said or shown) before its gate opens.
- **banned**: a `[[banned]]` pattern; `description_ok = true` allows it in the description only.
- **native**: a beat whose facts include a tier-N fact (one that trusts compiled code) and whose
  narration says a `[native].knowing` word must also say a `[native].qualifier` phrase.
- `[[alias]]` rows are pre-signed (term word, alias) pairs; any other alias needs `signed`.
"""

from __future__ import annotations

import ast
import re
import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable

from leanvid import ANIM
from leanvid.facts import FactBook, FactList
from leanvid.script import Script, ScriptError, format_fact, format_ratio, is_ratio, parse, resolve_ratio, resolve_ref

__all__ = [
    "Finding",
    "Gate",
    "Keyed",
    "Phrase",
    "Project",
    "Registry",
    "RegistryError",
    "Report",
    "Term",
    "lint",
    "load_allowed",
    "load_registry",
]

# --- rules ------------------------------------------------------------------------------------------

_D = r"[\s\-‐‑–—]+"  # a space or any dash between words


def _words(phrases: Iterable[str]) -> re.Pattern:
    """One pattern matching any of `phrases` as whole words, any space or dash between their words."""
    phrases = list(phrases)
    if not phrases:
        raise RegistryError("`words` must list at least one phrase")
    parts = []
    for p in phrases:
        tokens = [t for t in re.split(r"[\s\-‐‑–—]+", p.strip()) if t]
        if not tokens:
            raise RegistryError("empty phrase")
        parts.append(_D.join(re.escape(t) for t in tokens))
    return re.compile(rf"(?<![\w])(?:{'|'.join(parts)})(?![\w])", re.IGNORECASE)


@dataclass(frozen=True)
class Meaning:
    name: str
    fact: str | None  # the fact a gate row for this meaning must cite; None: any fact
    pattern: re.Pattern


@dataclass(frozen=True)
class Rules:
    """`registry/lint.toml`: the series' own vocabulary rules. Empty when the file is missing."""

    meanings: dict[str, Meaning] = field(default_factory=dict)
    banned: tuple[tuple[str, re.Pattern, bool], ...] = ()  # (label, pattern, allowed in the description)
    aliases: frozenset[tuple[str, str]] = frozenset()  # (a word in the term, the alias), lower case
    knowing: re.Pattern | None = None
    qualifier: re.Pattern | None = None


_UNITS = "two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen zero"
_TENS = "twenty thirty forty fifty sixty seventy eighty ninety"
_BIG = "hundreds? thousands? millions? billions? trillions? quadrillions? quintillions? dozens?"
_ORD = (
    "first second third fourth fifth sixth seventh eighth ninth tenth eleventh twelfth thirteenth "
    "fourteenth fifteenth sixteenth seventeenth eighteenth nineteenth twentieth thirtieth fortieth "
    "fiftieth sixtieth seventieth eightieth ninetieth hundredth thousandth millionth billionth"
)
NUMBER_WORD = re.compile(
    r"\b(?:" + "|".join((_UNITS + " " + _TENS + " " + _BIG + " " + _ORD + " twice thrice double half halves").split()) + r")\b",
    re.IGNORECASE,
)
"""Two…ninety, hundred, thousand, million, billion, trillion, quintillion, dozen, twice, double,
half, ordinals. "one" and "a" are exempt."""

DIGIT = re.compile(r"[0-9]+")

C10_NAMES = {
    "MathTex", "Tex", "SingleStringMathTex", "DecimalNumber", "Integer", "Variable", "Matrix",
    "IntegerMatrix", "DecimalMatrix", "BulletedList", "Title", "Brace", "BraceLabel", "BraceText",
    "BraceBetweenPoints", "Table", "MathTable", "IntegerTable", "DecimalTable", "MobjectTable",
    "add_coordinates", "get_text",
}
"""LaTeX-backed manim classes and helpers (rule `latex`)."""
C10_KWARGS = {"include_numbers"}

# Glyphs. Each is gated by a term row that lists it in `glyphs`.
GLYPHS = ("!", "×", "÷", "superscript", "choose", "open bracket")
_SUPERSCRIPTS = set("⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿ")
_FACTORIAL_MARK = re.compile(r"(?:[0-9)⁾]|\b[A-Za-z])!")
_CHOOSE_MARK = re.compile(r"\bC\(")
CODE_GLYPHS: dict[str, tuple[str, ...]] = {
    # notation / fmt names (attribute on `notation`/`fmt`, or a name imported from them)
    "TIMES": ("×",),
    "times": ("×",),
    "DIVIDE": ("÷",),
    "divide": ("÷",),
    "FACTORIAL": ("!",),
    "factorial_of": ("!",),
    "factorial": ("!",),
    "choose": ("choose",),
    "superscript": ("superscript",),
    "power": ("superscript",),
    "sci": ("×", "superscript"),
}
STYLE_GLYPHS = {"sci": ("×", "superscript"), "factorial": ("!",)}
"""A string constant equal to a style name, in scene code, draws these glyphs."""

DISPLAY_CALLS = {"Text", "MarkupText", "Code", "Paragraph", "text"}
DISPLAY_KWARGS = {"label", "labels", "total_label", "title", "caption", "text", "code"}

DESCRIPTION_BEAT = 10**6
"""The description's beat index: after every beat of its episode."""

_PLACEHOLDER = re.compile(r"\{f:(?P<ref>[^|{}]*)(?:\|(?P<style>[^{}]*))?\}")


# --- findings ---------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Finding:
    rule: str
    severity: str  # "error" | "warning"
    where: str
    message: str

    def __str__(self) -> str:
        return f"{self.severity.upper():7} {self.rule:10} {self.where}: {self.message}"


@dataclass
class Report:
    episode: str
    findings: list[Finding] = field(default_factory=list)

    def error(self, rule: str, where: str, message: str) -> None:
        self.findings.append(Finding(rule, "error", where, message))

    def warn(self, rule: str, where: str, message: str) -> None:
        self.findings.append(Finding(rule, "warning", where, message))

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "error"]

    @property
    def warnings(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "warning"]

    @property
    def ok(self) -> bool:
        return not self.errors

    def rules(self) -> set[str]:
        return {f.rule for f in self.errors}


# --- project layout ----------------------------------------------------------------------------------


@dataclass(frozen=True)
class Project:
    """Where an episode's files live. The root is `anim/`, or a test fixture laid out the same way."""

    root: Path = ANIM

    def script(self, ep: str) -> Path:
        return self.root / "episodes" / ep / "script.toml"

    def registry(self, ep: str) -> Path:
        return self.root / "registry" / f"{ep}.toml"

    def scene(self, ep: str) -> Path:
        return self.root / "scenes" / f"{ep}.py"

    @property
    def allowed(self) -> Path:
        return self.root / "registry" / "allowed_phrases.toml"

    @property
    def rules(self) -> Path:
        return self.root / "registry" / "lint.toml"

    @property
    def media(self) -> Path:
        return self.root / "media"

    def episodes(self) -> list[str]:
        """Every episode id with a script or a registry, in series order (sorted ids)."""
        ids = {p.parent.name for p in (self.root / "episodes").glob("*/script.toml")}
        ids |= {p.stem for p in (self.root / "registry").glob("e[0-9]*.toml")}
        return sorted(ids)


# --- registry ----------------------------------------------------------------------------------------


class RegistryError(Exception):
    """A malformed registry or allowed-phrases file."""


def _phrase_pattern(phrase: str, plural: bool = True) -> re.Pattern:
    tokens = [t for t in re.split(r"[\s\-‐‑–—]+", phrase.strip()) if t]
    if not tokens:
        raise RegistryError("empty phrase")
    body = _D.join(re.escape(t) for t in tokens)
    tail = r"(?:e?s)?" if plural else ""
    return re.compile(rf"(?<![\w]){body}{tail}(?![\w])", re.IGNORECASE)


@dataclass(frozen=True)
class Term:
    term: str
    episode: str
    source: str
    named_at: str | None
    shown_at: str | None = None
    forms: tuple[str, ...] = ()
    shown_as: tuple[str, ...] = ()
    aliases: tuple[str, ...] = ()
    glyphs: tuple[str, ...] = ()
    description_only: bool = False
    signed: str = ""

    def names(self) -> tuple[str, ...]:
        return (self.term, *self.forms)

    @property
    def pattern(self) -> re.Pattern:
        return _alternation(self.names())


@dataclass(frozen=True)
class Gate:
    meaning: str
    opens_at: str
    source: str
    episode: str


@dataclass(frozen=True)
class Keyed:
    phrase: str
    source: str
    where: tuple[str, ...] | None  # beat ids, "title", "description"; None: the whole episode
    reason: str
    episode: str

    @property
    def pattern(self) -> re.Pattern:
        return _phrase_pattern(self.phrase, plural=False)

    def applies(self, beat: str | None) -> bool:
        return self.where is None or beat in self.where


@dataclass(frozen=True)
class Phrase:
    text: str
    reason: str
    signed: str

    @property
    def pattern(self) -> re.Pattern:
        return _phrase_pattern(self.text, plural=False)


@dataclass(frozen=True)
class Registry:
    episode: str
    title_at: str | None
    terms: tuple[Term, ...]
    gates: tuple[Gate, ...]
    keyed: tuple[Keyed, ...]
    one_idea: str
    body: str
    path: Path | None = None


def _alternation(phrases: Iterable[str]) -> re.Pattern:
    parts = []
    for p in phrases:
        tokens = [t for t in re.split(r"[\s\-‐‑–—]+", p.strip()) if t]
        parts.append(_D.join(re.escape(t) for t in tokens))
    return re.compile(rf"(?<![\w])(?:{'|'.join(parts)})(?:e?s)?(?![\w])", re.IGNORECASE)


_TERM_KEYS = {"term", "forms", "shown_at", "named_at", "source", "shown_as", "aliases", "glyphs", "description_only", "signed", "note"}
_GATE_KEYS = {"meaning", "opens_at", "source", "note"}
_KEYED_KEYS = {"phrase", "source", "where", "reason"}


def _strs(row: dict, key: str, where: str) -> tuple[str, ...]:
    v = row.get(key, [])
    if not isinstance(v, list) or not all(isinstance(x, str) and x.strip() for x in v):
        raise RegistryError(f"{where}: `{key}` must be a list of non-empty strings")
    return tuple(v)


def _str(row: dict, key: str, where: str, required: bool = True) -> str | None:
    v = row.get(key)
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip():
        raise RegistryError(f"{where}: `{key}` must be a non-empty string")
    return v


def load_rules(path: Path) -> Rules:
    """`registry/lint.toml`. A missing file gives empty `Rules` (only the generic rules run)."""
    if not path.exists():
        return Rules()
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        raise RegistryError(f"{path}: {e}") from e
    if unknown := set(doc) - {"meaning", "banned", "alias", "native"}:
        raise RegistryError(f"{path.name}: unknown top-level keys {sorted(unknown)}")
    meanings: dict[str, Meaning] = {}
    for i, row in enumerate(doc.get("meaning", [])):
        w = f"{path.name} meaning {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - {"name", "fact", "words", "note"}):
            raise RegistryError(f"{w}: a table with keys name, fact, words, note")
        name = _str(row, "name", w)
        if name in meanings:
            raise RegistryError(f"{w}: meaning {name!r} defined twice")
        meanings[name] = Meaning(name, _str(row, "fact", w, required=False), _words(_strs(row, "words", w)))
    banned = []
    for i, row in enumerate(doc.get("banned", [])):
        w = f"{path.name} banned {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - {"label", "pattern", "words", "case", "description_ok", "note"}):
            raise RegistryError(f"{w}: a table with keys label, pattern or words, case, description_ok, note")
        label = _str(row, "label", w)
        if ("pattern" in row) == ("words" in row):
            raise RegistryError(f"{w}: give exactly one of `pattern` (a regex) or `words` (phrases)")
        if "words" in row:
            pat = _words(_strs(row, "words", w))
        else:
            try:
                pat = re.compile(_str(row, "pattern", w), 0 if row.get("case") else re.IGNORECASE)
            except re.error as e:
                raise RegistryError(f"{w}: bad pattern: {e}") from e
        banned.append((label, pat, bool(row.get("description_ok", False))))
    aliases = set()
    for i, row in enumerate(doc.get("alias", [])):
        w = f"{path.name} alias {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - {"term", "alias", "note"}):
            raise RegistryError(f"{w}: a table with keys term, alias, note")
        aliases.add((_str(row, "term", w).lower(), _str(row, "alias", w).lower()))
    native = doc.get("native", {})
    if not isinstance(native, dict) or (unknown := set(native) - {"knowing", "qualifier", "note"}):
        raise RegistryError(f"{path.name}: [native] takes knowing (phrases) and qualifier (phrases)")
    knowing = _words(_strs(native, "knowing", "[native]")) if native.get("knowing") else None
    qualifier = _words(_strs(native, "qualifier", "[native]")) if native.get("qualifier") else None
    if (knowing is None) != (qualifier is None):
        raise RegistryError(f"{path.name}: [native] needs both `knowing` and `qualifier`, or neither")
    return Rules(meanings, tuple(banned), frozenset(aliases), knowing, qualifier)


def load_registry(path: Path, episode: str | None = None, meanings: Iterable[str] | None = None) -> Registry:
    """Parse `registry/eNN.toml`. Structure only; `lint` checks it against the script and facts."""
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise RegistryError(f"{path}: {e}") from e
    if unknown := set(doc) - {"episode", "term", "gate", "keyed", "description"}:
        raise RegistryError(f"{path.name}: unknown top-level keys {sorted(unknown)}")
    ep_tab = doc.get("episode")
    if not isinstance(ep_tab, dict) or not isinstance(ep_tab.get("id"), str):
        raise RegistryError(f"{path.name}: needs [episode] with an `id`")
    if unknown := set(ep_tab) - {"id", "title_at"}:
        raise RegistryError(f"{path.name}: unknown keys in [episode]: {sorted(unknown)}")
    ep = ep_tab["id"]
    if episode is not None and ep != episode:
        raise RegistryError(f"{path.name}: [episode] id is {ep!r}, expected {episode!r}")
    title_at = _str(ep_tab, "title_at", f"{path.name} [episode]", required=False)

    terms = []
    for i, row in enumerate(doc.get("term", [])):
        w = f"{path.name} term {i + 1}"
        if not isinstance(row, dict):
            raise RegistryError(f"{w}: not a table")
        if unknown := set(row) - _TERM_KEYS:
            raise RegistryError(f"{w}: unknown keys {sorted(unknown)}")
        name = _str(row, "term", w)
        w = f"{path.name} term {name!r}"
        desc_only = row.get("description_only", False)
        if not isinstance(desc_only, bool):
            raise RegistryError(f"{w}: `description_only` must be true or false")
        glyphs = _strs(row, "glyphs", w)
        if bad := [g for g in glyphs if g not in GLYPHS]:
            raise RegistryError(f"{w}: unknown glyphs {bad}; glyphs are {list(GLYPHS)}")
        terms.append(
            Term(
                term=name,
                episode=ep,
                source=_str(row, "source", w),
                named_at=None if desc_only else _str(row, "named_at", w),
                shown_at=_str(row, "shown_at", w, required=False),
                forms=_strs(row, "forms", w),
                shown_as=_strs(row, "shown_as", w),
                aliases=_strs(row, "aliases", w),
                glyphs=glyphs,
                description_only=desc_only,
                signed=row.get("signed", "") or "",
            )
        )

    gates = []
    for i, row in enumerate(doc.get("gate", [])):
        w = f"{path.name} gate {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - _GATE_KEYS):
            raise RegistryError(f"{w}: a table with keys {sorted(_GATE_KEYS)}")
        meaning = _str(row, "meaning", w)
        if meanings is not None and meaning not in meanings:
            raise RegistryError(f"{w}: meaning {meaning!r} is not one of {sorted(meanings)} (registry/lint.toml)")
        gates.append(Gate(meaning, _str(row, "opens_at", w), _str(row, "source", w), ep))

    keyed = []
    for i, row in enumerate(doc.get("keyed", [])):
        w = f"{path.name} keyed {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - _KEYED_KEYS):
            raise RegistryError(f"{w}: a table with keys {sorted(_KEYED_KEYS)}")
        where = row.get("where")
        if where is not None:
            where = _strs(row, "where", w)
        keyed.append(Keyed(_str(row, "phrase", w), _str(row, "source", w), where, row.get("reason", "") or "", ep))

    desc = doc.get("description", {})
    if not isinstance(desc, dict) or (unknown := set(desc) - {"one_idea", "body"}):
        raise RegistryError(f"{path.name}: [description] takes `one_idea` and `body`")
    one_idea = desc.get("one_idea", "")
    body = desc.get("body", "")
    if not isinstance(one_idea, str) or not isinstance(body, str):
        raise RegistryError(f"{path.name}: [description] one_idea and body are strings")
    return Registry(ep, title_at, tuple(terms), tuple(gates), tuple(keyed), one_idea, body, path)


def load_allowed(path: Path) -> tuple[Phrase, ...]:
    """`registry/allowed_phrases.toml`: `[[phrase]] text, reason, signed`. A missing file is empty."""
    if not path.exists():
        return ()
    try:
        doc = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        raise RegistryError(f"{path}: {e}") from e
    if unknown := set(doc) - {"phrase"}:
        raise RegistryError(f"{path.name}: unknown top-level keys {sorted(unknown)}")
    out = []
    for i, row in enumerate(doc.get("phrase", [])):
        w = f"{path.name} phrase {i + 1}"
        if not isinstance(row, dict) or (unknown := set(row) - {"text", "reason", "signed", "source"}):
            raise RegistryError(f"{w}: a table with keys text, reason, signed, source")
        text = _str(row, "text", w)
        if DIGIT.search(text):
            raise RegistryError(f"{w}: {text!r} has a digit; the allow-list holds count-free idioms only")
        out.append(Phrase(text, _str(row, "reason", w), _str(row, "signed", w)))
    return tuple(out)


# --- scene code ----------------------------------------------------------------------------------------


@dataclass(frozen=True)
class SceneText:
    text: str
    line: int
    beat: int  # beat index the string is attributed to
    reached: bool  # False: no beat reaches it (counted at the first beat)


@dataclass
class SceneScan:
    texts: list[SceneText] = field(default_factory=list)
    glyphs: list[tuple[str, int, int]] = field(default_factory=list)  # (glyph, line, beat index)
    value_reads: list[int] = field(default_factory=list)
    latex: list[tuple[str, int]] = field(default_factory=list)
    methods: set[str] = field(default_factory=set)


def _docstrings(tree: ast.AST) -> set[int]:
    ids = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = node.body
            if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
                ids.add(id(body[0].value))
    return ids


def _call_name(func: ast.expr) -> str | None:
    if isinstance(func, ast.Name):
        return func.id
    if isinstance(func, ast.Attribute):
        return func.attr
    return None


def _strings_in(node: ast.AST) -> Iterable[ast.AST]:
    """String constants and f-strings directly in an argument (including list/tuple elements)."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        yield node
    elif isinstance(node, ast.JoinedStr):
        yield node
    elif isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        for e in node.elts:
            yield from _strings_in(e)


def _joined_text(node: ast.JoinedStr) -> str:
    return "".join(v.value if isinstance(v, ast.Constant) and isinstance(v.value, str) else " # " for v in node.values)


def scan_scene(source: str, beat_ids: list[str]) -> SceneScan:
    """Display strings, glyph uses, `.value` reads and latex hits, each attributed to a beat index."""
    tree = ast.parse(source)
    docs = _docstrings(tree)
    scan = SceneScan()

    # Owners: top-level functions, methods, and module/class-level assignments (by name).
    owners: dict[str, list[ast.AST]] = {}

    def add_owner(name: str, node: ast.AST) -> None:
        owners.setdefault(name, []).append(node)

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            add_owner(node.name, node)
        elif isinstance(node, ast.ClassDef):
            for item in node.body:
                if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    add_owner(item.name, item)
                    scan.methods.add(item.name)
                elif isinstance(item, (ast.Assign, ast.AnnAssign)):
                    for t in item.targets if isinstance(item, ast.Assign) else [item.target]:
                        if isinstance(t, ast.Name):
                            add_owner(t.id, item)
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            for t in node.targets if isinstance(node, ast.Assign) else [node.target]:
                if isinstance(t, ast.Name):
                    add_owner(t.id, node)

    def refs(node: ast.AST) -> set[str]:
        out = set()
        for n in ast.walk(node):
            if isinstance(n, ast.Name):
                out.add(n.id)
            elif isinstance(n, ast.Attribute):
                out.add(n.attr)
        return out

    # Earliest beat reaching each owner node.
    first: dict[int, int] = {}
    for bi, bid in enumerate(beat_ids):
        stack = list(owners.get(f"beat_{bid}", []))
        while stack:
            node = stack.pop()
            if id(node) in first:
                continue
            first[id(node)] = bi
            for name in refs(node):
                stack.extend(n for n in owners.get(name, []) if id(n) not in first)

    # Imported glyph names (from leanvid.notation / leanvid.fmt import X).
    imported_glyph: dict[str, str] = {}
    notation_names: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module in ("leanvid.notation", "leanvid.fmt"):
            for a in node.names:
                imported_glyph[a.asname or a.name] = a.name
                if node.module == "leanvid.notation":
                    notation_names.add(a.asname or a.name)

    # Display contexts.
    display: set[int] = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        name = _call_name(node.func)
        if name in DISPLAY_CALLS and node.args:
            display.update(id(s) for s in _strings_in(node.args[0]))
        on_notation = isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "notation"
        if on_notation or (isinstance(node.func, ast.Name) and node.func.id in notation_names):
            for a in node.args:  # notation combines strings that are drawn
                display.update(id(s) for s in _strings_in(a))
        if name == "show" and isinstance(node.func, ast.Attribute) and "caption" in ast.unparse(node.func.value).lower():
            for a in node.args:
                display.update(id(s) for s in _strings_in(a))
        for kw in node.keywords:
            if kw.arg in DISPLAY_KWARGS:
                display.update(id(s) for s in _strings_in(kw.value))
            if kw.arg in C10_KWARGS:
                scan.latex.append((f"{kw.arg}=", node.lineno))

    def walk_owned(node: ast.AST, beat: int, reached: bool) -> None:
        inner_strings: set[int] = set()
        for n in ast.walk(node):
            if isinstance(n, ast.JoinedStr):
                inner_strings.update(id(v) for v in n.values)
        for n in ast.walk(node):
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs and id(n) not in inner_strings:
                s = n.value
                if s in STYLE_GLYPHS:
                    for g in STYLE_GLYPHS[s]:
                        scan.glyphs.append((g, n.lineno, beat))
                if "<sup>" in s:
                    scan.latex.append(("<sup>", n.lineno))
                if id(n) in display or re.search(r"\S\s+\S", s):
                    scan.texts.append(SceneText(s, n.lineno, beat, reached))
            elif isinstance(n, ast.JoinedStr):
                s = _joined_text(n)
                if id(n) in display or re.search(r"[A-Za-z]\s+\S|\S\s+[A-Za-z]", s):
                    scan.texts.append(SceneText(s, n.lineno, beat, reached))
            elif isinstance(n, ast.Attribute):
                if n.attr == "value" and isinstance(n.ctx, ast.Load):
                    scan.value_reads.append(n.lineno)
                if isinstance(n.value, ast.Name) and n.value.id in ("notation", "fmt") and n.attr in CODE_GLYPHS:
                    for g in CODE_GLYPHS[n.attr]:
                        scan.glyphs.append((g, n.lineno, beat))
                if n.attr in C10_NAMES:
                    scan.latex.append((n.attr, n.lineno))
            elif isinstance(n, ast.Name):
                if n.id in imported_glyph and imported_glyph[n.id] in CODE_GLYPHS:
                    for g in CODE_GLYPHS[imported_glyph[n.id]]:
                        scan.glyphs.append((g, n.lineno, beat))
                if n.id == "OpenBracket":
                    scan.glyphs.append(("open bracket", n.lineno, beat))
                if n.id in C10_NAMES:
                    scan.latex.append((n.id, n.lineno))

    for name, nodes in owners.items():
        for node in nodes:
            beat = first.get(id(node))
            walk_owned(node, beat if beat is not None else 0, beat is not None)
    # The latex rule also applies to imports at the top of the module.
    for node in tree.body:
        if isinstance(node, ast.ImportFrom):
            for a in node.names:
                if a.name in C10_NAMES:
                    scan.latex.append((a.name, node.lineno))
    # Deduplicate (an owner listed under two names is walked once per name).
    scan.texts = list(dict.fromkeys(scan.texts))
    scan.glyphs = list(dict.fromkeys(scan.glyphs))
    scan.value_reads = sorted(set(scan.value_reads))
    scan.latex = sorted(set(scan.latex), key=lambda x: (x[1], x[0]))
    return scan


# --- units -----------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Unit:
    where: str
    text: str
    pos: tuple[int, int]  # (episode rank, beat index)
    beat: str | None  # beat id; "title" or "description" for those units
    scope: str  # say | fact | scene | title | description

    @property
    def full(self) -> bool:
        """All rules apply. `fact` units (formatted placeholders) get terms and glyphs only."""
        return self.scope != "fact"


def _norm(text: str) -> str:
    return re.sub(r"\s+", " ", text)


def _mask(text: str, patterns: Iterable[re.Pattern]) -> str:
    for p in patterns:
        text = p.sub(lambda m: " " * len(m[0]), text)
    return text


def _glyphs_in(text: str) -> set[str]:
    out = set()
    if "×" in text:
        out.add("×")
    if "÷" in text:
        out.add("÷")
    if _SUPERSCRIPTS & set(text):
        out.add("superscript")
    if _FACTORIAL_MARK.search(text):
        out.add("!")
    if _CHOOSE_MARK.search(text):
        out.add("choose")
    return out


def _fact_key(ref: str) -> str:
    return re.split(r"[#\[]", ref, maxsplit=1)[0]


def _source_ok(book: FactBook, source: str) -> tuple[bool, str]:
    """(valid, note). A source is a fact ref, or `decl:Name` / `def:Name` for a Lean declaration."""
    if source.startswith(("decl:", "def:")):
        name = source.split(":", 1)[1].strip()
        if not name:
            return False, "empty declaration name"
        decls = {book[k].decl for k in book.keys()}
        if any(d == name or d.endswith("." + name) for d in decls):
            return True, ""
        return True, f"declaration {name!r} is not in the export; confirm it by hand"
    try:
        resolve_ref(book, source)
        return True, ""
    except ScriptError as e:
        return False, str(e)


def _format_outputs(book: FactBook, ref: str, style: str) -> list[str]:
    """The fact (or each element of a list fact; or the ratio `NUM/DEN`) in `style`, as drawn or said."""
    if is_ratio(ref):
        return [format_ratio(*resolve_ratio(book, ref), style)]
    f = resolve_ref(book, ref)
    if isinstance(f, FactList):
        return [format_fact(e, style) for e in f]
    return [format_fact(f, style)]


def _signed_alias(rules: Rules, term: str, alias: str) -> bool:
    return any(t in term.lower() and a == alias.lower() for t, a in rules.aliases)


# --- the lint ----------------------------------------------------------------------------------------------


@dataclass
class _Series:
    order: list[str]
    registries: dict[str, Registry]
    scripts: dict[str, Script]

    def rank(self, ep: str) -> int:
        return self.order.index(ep)

    def pos(self, ep: str, beat: str | None) -> tuple[int, int]:
        """Position of `beat` in `ep`. An unknown beat or script counts as the episode's start."""
        s = self.scripts.get(ep)
        if beat is None or s is None:
            return (self.rank(ep), 0)
        for b in s.beats:
            if b.id == beat:
                return (self.rank(ep), b.index)
        return (self.rank(ep), 0)

    def describe_pos(self, pos: tuple[int, int]) -> str:
        ep = self.order[pos[0]]
        s = self.scripts.get(ep)
        if pos[1] >= DESCRIPTION_BEAT:
            return f"{ep} description"
        if s and pos[1] < len(s.beats):
            return f"{ep} beat {s.beats[pos[1]].id!r}"
        return ep


def lint(episode: str, project: Project | None = None, *, book: FactBook | None = None) -> Report:
    """Lint one episode. Returns a `Report`; `report.ok` is False when any error was found."""
    from leanvid.facts import book as default_book

    project = project or Project()
    book = book if book is not None else default_book()
    rep = Report(episode)

    # An episode with a script but no registry (a pilot, a new episode): one hint, not a pile of
    # findings that all come from the missing file.
    if project.script(episode).exists() and not project.registry(episode).exists():
        rep.error(
            "registry",
            f"registry/{episode}.toml",
            f"no registry for episode {episode!r}, so nothing else was checked: create it with "
            f"`[episode]` and `id = \"{episode}\"` (registry/README.md, \"Register a pilot\"), then re-run",
        )
        return rep

    # Script.
    try:
        script = parse(project.script(episode).read_text(encoding="utf-8"), book=book, path=project.script(episode))
    except OSError as e:
        rep.error("script", str(project.script(episode)), f"cannot read: {e}")
        return rep
    except ScriptError as e:
        rep.error("script", str(project.script(episode)), str(e))
        return rep
    beat_ids = [b.id for b in script.beats]

    # Allowed phrases and the series' rules.
    try:
        allowed = load_allowed(project.allowed)
    except RegistryError as e:
        rep.error("registry", str(project.allowed), str(e))
        allowed = ()
    try:
        rules = load_rules(project.rules)
    except RegistryError as e:
        rep.error("registry", str(project.rules), str(e))
        rules = Rules()
    MEANINGS = rules.meanings

    # Registries: this episode's (required) and every other's (for series-wide terms and gates).
    order = project.episodes()
    if episode not in order:
        order = sorted({*order, episode})
    series = _Series(order, {}, {episode: script})
    try:
        series.registries[episode] = load_registry(project.registry(episode), episode, MEANINGS)
    except RegistryError as e:
        rep.error("registry", str(project.registry(episode)), str(e))
        return rep
    for ep in order:
        if ep == episode or not project.registry(ep).exists():
            continue
        try:
            series.registries[ep] = load_registry(project.registry(ep), ep, MEANINGS)
        except RegistryError as e:
            rep.warn("registry", str(project.registry(ep)), f"unreadable, its terms are not checked: {e}")
        try:
            series.scripts[ep] = parse(project.script(ep).read_text(encoding="utf-8"), book=book)
        except (OSError, ScriptError):
            pass  # positions in that episode fall back to its start
    reg = series.registries[episode]
    rank = series.rank(episode)
    reg_where = project.registry(episode).name

    terms = [t for r in series.registries.values() for t in r.terms]
    gates: dict[str, Gate] = {}
    for r in series.registries.values():
        for g in r.gates:
            if MEANINGS[g.meaning].fact not in (None, _fact_key(g.source)):
                continue  # a gate keyed to the wrong fact never opens (reported by the registry check)
            if g.meaning in gates:
                if episode in (g.episode, gates[g.meaning].episode):
                    rep.error("registry", reg_where, f"the {g.meaning!r} gate is opened twice ({gates[g.meaning].episode}, {g.episode})")
                continue
            gates[g.meaning] = g
    gate_pos = {m: series.pos(g.episode, g.opens_at) for m, g in gates.items()}
    never = (len(order) + 1, 0)

    # Scene.
    scene_path = project.scene(episode)
    scan: SceneScan | None = None
    if scene_path.exists():
        try:
            scan = scan_scene(scene_path.read_text(encoding="utf-8"), beat_ids)
        except SyntaxError as e:
            rep.error("scene", str(scene_path), f"does not parse: {e}")
    else:
        rep.warn("scene", str(scene_path), "no scene file yet: on-screen strings were not checked")
    scene_rel = f"scenes/{scene_path.name}"
    if scan is not None:
        if missing := [f"beat_{b}" for b in beat_ids if f"beat_{b}" not in scan.methods]:
            rep.error("scene", scene_rel, f"no method for beats {missing}")
    scene_at: dict[int, list[str]] = {}
    for st in scan.texts if scan is not None else ():
        scene_at.setdefault(st.beat, []).append(st.text)
    _check_registry(rep, reg, script, series, book, reg_where, scene_at, rules)

    # Units.
    title_idx = series.pos(episode, reg.title_at)[1] if reg.title_at else 0
    units: list[Unit] = []
    glyph_uses: list[tuple[str, tuple[int, int], str]] = []
    for b in script.beats:
        pos = (rank, b.index)
        units.append(Unit(f"{episode} beat {b.id!r} say", _PLACEHOLDER.sub(" # ", b.say), pos, b.id, "say"))
        for m in _PLACEHOLDER.finditer(b.say):
            out = " ".join(_format_outputs(book, m["ref"].strip(), (m["style"] or "").strip()))
            units.append(Unit(f"{episode} beat {b.id!r} say {m[0]}", out, pos, b.id, "fact"))
        for ref, styles in b.screen_styles.items():
            for style in sorted(styles):
                out = " ".join(_format_outputs(book, ref, style))
                units.append(Unit(f"{episode} beat {b.id!r} facts {ref}|{style}", out, pos, b.id, "fact"))
    units.append(Unit(f"{episode} title", script.title, (rank, title_idx), "title", "title"))
    for name, text in (("one_idea", reg.one_idea), ("body", reg.body)):
        if text.strip():
            units.append(Unit(f"{episode} description {name}", _PLACEHOLDER.sub(" # ", text), (rank, DESCRIPTION_BEAT), "description", "description"))
            for m in _PLACEHOLDER.finditer(text):
                try:
                    out = " ".join(_format_outputs(book, m["ref"].strip(), (m["style"] or "").strip()))
                except ScriptError as e:
                    rep.error("registry", f"{reg_where} [description] {name}", str(e))
                    continue
                units.append(Unit(f"{episode} description {m[0]}", out, (rank, DESCRIPTION_BEAT), "description", "fact"))
    if scan is not None:
        for st in scan.texts:
            note = "" if st.reached else ", reached from no beat"
            units.append(Unit(f"{scene_rel}:{st.line} (beat {beat_ids[st.beat]!r}{note})", st.text, (rank, st.beat), beat_ids[st.beat], "scene"))
        for g, line, bi in scan.glyphs:
            glyph_uses.append((g, (rank, bi), f"{scene_rel}:{line} (beat {beat_ids[bi]!r})"))
        for line in scan.value_reads:
            rep.warn("value", f"{scene_rel}:{line}", "scene code reads `.value`; format with fmt.*, size with theme.scale, or compare drawn counts in a component")
        for name, line in scan.latex:
            rep.error("latex", f"{scene_rel}:{line}", f"{name} is banned (no LaTeX: use Text/MarkupText)")
    for u in units:
        if u.scope != "say":
            for g in _glyphs_in(u.text):
                glyph_uses.append((g, u.pos, u.where))

    # Masks. Allowed idioms mask number words only; keyed rows mask number words and meanings.
    allowed_pats = [p.pattern for p in allowed]
    gate_facts = {m.fact for m in MEANINGS.values() if m.fact}

    def keyed_for(u: Unit) -> list[Keyed]:
        return [k for k in reg.keyed if k.applies(u.beat)]

    # Beats that mention gated facts.
    mentions: dict[int, set[str]] = {b.index: {_fact_key(m.ref) for m in b.mentions} for b in script.beats}
    tiers: dict[int, set[str]] = {}
    for b in script.beats:
        tiers[b.index] = {resolve_ref(book, r).tier for r in b.facts}

    for b in script.beats:
        for key in sorted(mentions[b.index] & gate_facts):
            for meaning in (m for m in MEANINGS.values() if m.fact == key):
                if (rank, b.index) < gate_pos.get(meaning.name, never):
                    opens = series.describe_pos(gate_pos[meaning.name]) if meaning.name in gate_pos else "no registry opens it yet"
                    rep.error("gated-fact", f"{episode} beat {b.id!r}", f"mentions {key} before the {meaning.name!r} gate opens ({opens})")

    # Per-unit checks.
    for u in units:
        text = _norm(u.text)
        # Banned phrases.
        if u.full:
            for label, pat, desc_ok in rules.banned:
                if desc_ok and u.scope == "description":
                    continue
                if m := pat.search(text):
                    rep.error("banned", u.where, f"{m[0]!r}: {label} is banned" + (" outside the description" if desc_ok else ""))
        # Terms (all units, including formatted placeholders).
        for t in terms:
            hits = sorted({m[0] for m in t.pattern.finditer(text)})
            if hits:
                if t.description_only:
                    if u.scope != "description":
                        rep.error("term", u.where, f"{hits[0]!r} ({t.term}) is a description-only name")
                else:
                    npos = series.pos(t.episode, t.named_at)
                    if u.pos < npos:
                        rep.error("term", u.where, f"{hits[0]!r} is used before it is named ({t.term}: named_at {series.describe_pos(npos)})")
            if t.shown_as and not t.description_only:
                npos = series.pos(t.episode, t.named_at)
                if u.pos > npos:
                    aliases = _alternation(t.aliases) if t.aliases else None
                    for m in _alternation(t.shown_as).finditer(text):
                        if aliases is None or not aliases.fullmatch(m[0]):
                            rep.error("term", u.where, f"{m[0]!r} after {t.term!r} was named ({series.describe_pos(npos)}): say {t.term!r} or a registered alias")
                            break
        if not u.full:
            continue
        keyed = keyed_for(u)
        # Meaning gates.
        for meaning in MEANINGS.values():
            masked = _mask(text, [k.pattern for k in keyed if _fact_key(k.source) != meaning.fact])
            words = sorted({m[0] for m in meaning.pattern.finditer(masked)})
            if not words:
                continue
            opens = gate_pos.get(meaning.name, never)
            if u.pos >= opens:
                continue
            where_open = series.describe_pos(opens) if meaning.name in gates else "no registry opens it yet"
            rep.error("meaning", u.where, f"{words} carries the {meaning.name!r} meaning before its gate ({where_open}); key it to another source in [[keyed]] if it means something else")
        # Numbers: digits and number words.
        masked = _mask(text, [*allowed_pats, *(k.pattern for k in keyed)])
        nums = [m[0] for m in DIGIT.finditer(masked)] + [m[0] for m in NUMBER_WORD.finditer(masked)]
        if nums:
            rep.error("number", u.where, f"unkeyed number {sorted(set(nums), key=nums.index)}: use a {{f:REF|STYLE}} placeholder, fmt.* in scene code, or a [[keyed]] row")

    # Native: a claim of knowing about a fact that trusts compiled code says so.
    if rules.knowing is not None and rules.qualifier is not None:
        for b in script.beats:
            if "N" not in tiers[b.index]:
                continue
            said = _norm(_PLACEHOLDER.sub(" # ", b.say))
            if rules.knowing.search(said) and not rules.qualifier.search(said):
                rep.error("native", f"{episode} beat {b.id!r} say", "a verb of knowing about a native (N) fact without the [native] qualifier (registry/lint.toml)")

    # Glyphs.
    for g, pos, where in dict.fromkeys(glyph_uses):
        owners = [t for t in terms if g in t.glyphs]
        if not owners:
            rep.error("term", where, f"glyph {g!r} is drawn but no registry row names it")
            continue
        npos = min(series.pos(t.episode, t.named_at) for t in owners)
        if pos < npos:
            names = ", ".join(t.term for t in owners)
            rep.error("term", where, f"glyph {g!r} is drawn before it is named ({names}: {series.describe_pos(npos)})")

    return rep


def _check_registry(
    rep: Report, reg: Registry, script: Script, series: _Series, book: FactBook, where: str, scene_at: dict[int, list[str]], rules: Rules
) -> None:
    beats = {b.id: b for b in script.beats}

    def beat(name: str | None, what: str) -> int | None:
        if name is None:
            return None
        if name not in beats:
            rep.error("registry", where, f"{what}: no beat {name!r} in the script")
            return None
        return beats[name].index

    if reg.title_at is not None:
        beat(reg.title_at, "title_at")

    others = {t.term.lower(): t.episode for r in series.registries.values() if r.episode != reg.episode for t in r.terms}
    seen = set()
    for t in reg.terms:
        w = f"term {t.term!r}"
        if t.term.lower() in seen or t.term.lower() in others:
            rep.error("registry", where, f"{w} is registered twice ({others.get(t.term.lower(), reg.episode)})")
        seen.add(t.term.lower())
        ok, note = _source_ok(book, t.source)
        if not ok:
            rep.error("registry", where, f"{w}: source {t.source!r}: {note}")
        elif note:
            rep.warn("registry", where, f"{w}: source {t.source!r}: {note}")
        unsigned = [a for a in t.aliases if not _signed_alias(rules, t.term, a)]
        if unsigned and not t.signed.strip():
            rep.error("registry", where, f"{w}: aliases {unsigned} are not [[alias]] pairs in lint.toml; sign them (`signed`)")
        if t.description_only:
            continue
        n = beat(t.named_at, f"{w} named_at")
        s = beat(t.shown_at, f"{w} shown_at")
        if n is not None and s is not None and s > n:
            rep.error("registry", where, f"{w}: shown_at {t.shown_at!r} comes after named_at {t.named_at!r} (show, then name)")
        if n is not None:
            b = beats[t.named_at]
            texts = [b.text, *(o for r, sts in b.screen_styles.items() for st in sts for o in _format_outputs(book, r, st))]
            if reg.title_at == t.named_at or (reg.title_at is None and b.index == 0):
                texts.append(script.title)
            texts += scene_at.get(b.index, [])
            if not any(t.pattern.search(_norm(x)) for x in texts):
                rep.error("registry", where, f"{w}: the named_at beat {t.named_at!r} never says or shows the name")

    for g in reg.gates:
        w = f"gate {g.meaning!r}"
        need = rules.meanings[g.meaning].fact if g.meaning in rules.meanings else None
        if need is not None and g.source != need:
            rep.error("registry", where, f"{w}: source must be {need} (registry/lint.toml), not {g.source!r}")
        ok, note = _source_ok(book, g.source)
        if not ok:
            rep.error("registry", where, f"{w}: source {g.source!r}: {note}")
        n = beat(g.opens_at, f"{w} opens_at")
        if n is not None and ok and not g.source.startswith(("decl:", "def:")):
            key = resolve_ref(book, g.source).ref
            if key not in beats[g.opens_at].facts:
                rep.error("registry", where, f"{w}: beat {g.opens_at!r} must list {g.source} in its facts (the meaning is keyed to it)")

    for k in reg.keyed:
        w = f"keyed {k.phrase!r}"
        ok, note = _source_ok(book, k.source)
        if not ok:
            rep.error("registry", where, f"{w}: source {k.source!r}: {note}")
        elif note:
            rep.warn("registry", where, f"{w}: source {k.source!r}: {note}")
        for name in k.where or ():
            if name not in ("title", "description"):
                beat(name, f"{w} where")

