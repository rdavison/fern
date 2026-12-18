"""Facts exported from Lean: the only way a number enters Python.

Every number on screen, in narration, in titles and in visual encodings is a value in
`data/export.json` (schema `leanvid-export/1`, `leanvid/schema.json`, field semantics in
`export/README.md`). This module loads that file, validates it against the schema, applies the
dev/release rules, and hands out opaque `Fact` objects. Python never parses Lean and never computes
a result the export does not hold.

Usage
-----

    from leanvid import facts, fmt

    F = facts.book()                        # cached; mode from config.toml / LEANVID_MODE
    H = F["handshakes_ten"]                 # a Fact; unknown keys raise NotAFact
    H.roles                                 # ('value', 'people'): a theorem with two roles
    H.role("value").value                   # an int; H.value raises (ambiguous)
    F.fact("handshakes_ten", "people")      # the same as H.role("people")
    fmt.digits(F.fact("handshakes_ten", "value"))   # the only way to a string

    xs = F["handshakes_up_to"]              # a FactList (List Nat)
    len(xs)                                 # drawn counts are len(FactList)
    xs[3]                                   # an element Fact, formatted with fmt.*

What `.value` returns, by Lean type (the export's closed grammar):

    Nat, Int, UInt64, Fin n  -> int          Bool          -> bool
    Char, String             -> str          Option T      -> None or T's value
    List T, Finset T         -> tuple        T × U         -> 2-tuple

`Finset` values arrive in increasing order and stay in that order. `List`, `Finset` and pair
values are wrapped in a `FactList`: `len()`, iteration and indexing give element Facts.

A `theorem-role` fact (a number read from a theorem's statement) has named roles. With exactly one
role, the Fact *is* that role: `.value`, `len()` and `fmt.*` work on it directly. With several,
use `.role(name)`. With none (statement-only facts such as `handshakes`), `.value` raises; such
facts exist for `.statement`, `.axioms` and `.tier`.

Metadata on every Fact: `key`, `ref` (key plus role/index path), `provenance`, `decl`, `module`,
`statement`, `expr`, `check`, `method`, `axioms`, `tier`, `olean_fresh`, `concepts`, plus the
derived `checked` (check is `theorem` or `kernel`) and `is_stub`.

Opacity
-------

A Fact is not a number. It has no arithmetic or ordering, `int()`/`float()`/`index()` on it raise
`NotAFact`, and `str()`/`repr()` never show the value. Components take Facts, not ints; strings come
from `fmt.*`, lengths from `theme.scale(fact)`. `.value` is the typed escape hatch for those
exits and for tests. Narration and scene code should not read it directly.

Modes
-----

- **dev** (default): plain-eval (`tier: unchecked`) and stale (`olean_fresh: false`) facts load.
  `data/export.stub.json` is overlaid for keys the export lacks. Its facts must all be
  `check: stub`; a stub may carry no value, and `fmt.*` then renders a visible placeholder.
  `FactBook.marks()` gives the watermark texts (`DEV`, plus `STUB` once a stub fact was used).
  If the export gains a key a stub also has, the export wins and a warning names the stale stub.
- **release**: refused (`ReleaseRefused`, listing every offender) unless the export says
  `mode: release`, every fact is `check` theorem/kernel with tier K or N and a fresh olean, the Lean
  tree was clean, every `--import` library was fresh and `checks_sha` is set (export/README.md,
  "Release mode"). The stub file is never read, so a key that only a stub provides raises `NotAFact`.

The stub file
-------------

`data/export.stub.json` is a whole `leanvid-export/1` document (its header is placeholder zeros)
and is append-only: a ticket that needs a fact the exporter does not provide yet appends one record
with `check: "stub"`, `method: "hand-stub"`, `check_decl: null`, `axioms: null`,
`tier: "unchecked"`, and the other fields as for an exported fact of the same provenance. Leave
`value` null (`roles` empty for a theorem-role stub) rather than typing a number: a value-less stub
renders as `⟨key⟩` in dev, and release refuses every stub regardless.
"""

from __future__ import annotations

import json
import re
import warnings
from functools import cache
from pathlib import Path
from typing import Any, Iterator

import jsonschema

from leanvid import ANIM, MODES, Config, load_config

__all__ = [
    "EXPORT_PATH",
    "SCHEMA_PATH",
    "STUB_PATH",
    "Fact",
    "FactBook",
    "FactError",
    "FactList",
    "MissingValue",
    "NotAFact",
    "ReleaseRefused",
    "SchemaError",
    "book",
    "load",
    "parse_type",
]

SCHEMA_NAME = "leanvid-export/1"
EXPORT_PATH = ANIM / "data" / "export.json"
STUB_PATH = ANIM / "data" / "export.stub.json"
SCHEMA_PATH = Path(__file__).resolve().parent / "schema.json"

_CHECKED = frozenset({"theorem", "kernel"})


# --- errors -----------------------------------------------------------------------------------


class FactError(Exception):
    """Base class for every error this module raises."""


class NotAFact(FactError, LookupError, TypeError):
    """An unknown fact key or role, or a bare value where a Fact is required."""

    def __str__(self) -> str:  # LookupError would quote the message
        return str(self.args[0]) if self.args else ""


class MissingValue(NotAFact):
    """The fact exists but has no value: a value-less stub, or a statement-only theorem."""


class SchemaError(FactError):
    """The export (or the stub file) does not match `leanvid-export/1`."""


class ReleaseRefused(FactError):
    """A release load found facts or document fields that release refuses."""

    def __init__(self, offenders: list[str]):
        self.offenders = offenders
        shown = "\n  ".join(offenders[:25])
        more = f"\n  ... and {len(offenders) - 25} more" if len(offenders) > 25 else ""
        super().__init__(f"release refused ({len(offenders)} problems):\n  {shown}{more}")


# --- value types ------------------------------------------------------------------------------

# A parsed Lean type: ("Nat",), ("Fin", n), ("List", T), ("Finset", T), ("Option", T), ("Prod", A, B)
TypeNode = tuple

_BASE = frozenset({"Nat", "Int", "Bool", "Char", "String", "UInt64"})
_UNARY = frozenset({"List", "Option", "Finset"})
_SEQ = frozenset({"List", "Finset", "Prod"})
_TOKEN = re.compile(r"\s*(?:(\()|(\))|(×)|([A-Za-z0-9]+))")


def _tokens(s: str) -> list[str]:
    out, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = _TOKEN.match(s, pos)
        if not m:
            raise SchemaError(f"bad value type {s!r} at {pos}")
        out.append(m.group(m.lastindex))
        pos = m.end()
    return out


@cache
def parse_type(s: str) -> TypeNode:
    """Parse the export's value-type grammar (`export/README.md`, schema `valueType`).

    `T ::= Nat | Int | Bool | Char | String | UInt64 | Fin N | List T | Option T | Finset T | T × T`,
    compound arguments parenthesised; `×` associates to the right, as in Lean.
    """
    toks = _tokens(s)
    pos = 0

    def peek() -> str | None:
        return toks[pos] if pos < len(toks) else None

    def take() -> str:
        nonlocal pos
        if pos >= len(toks):
            raise SchemaError(f"bad value type {s!r}: unexpected end")
        pos += 1
        return toks[pos - 1]

    def atom() -> TypeNode:
        t = take()
        if t == "(":
            node = prod()
            if take() != ")":
                raise SchemaError(f"bad value type {s!r}: expected ')'")
            return node
        if t in _BASE:
            return (t,)
        if t == "Fin":
            n = take()
            if not n.isdigit():
                raise SchemaError(f"bad value type {s!r}: Fin needs a literal bound")
            return ("Fin", int(n))
        raise SchemaError(f"bad value type {s!r}: unexpected {t!r}")

    def app() -> TypeNode:
        if peek() in _UNARY:
            head = take()
            return (head, atom())
        return atom()

    def prod() -> TypeNode:
        left = app()
        if peek() == "×":
            take()
            return ("Prod", left, prod())
        return left

    node = prod()
    if pos != len(toks):
        raise SchemaError(f"bad value type {s!r}: trailing {toks[pos:]}")
    return node


def _show(node: TypeNode) -> str:
    def arg(n: TypeNode) -> str:
        return f"({_show(n)})" if len(n) > 1 else _show(n)

    head = node[0]
    if head == "Fin":
        return f"Fin {node[1]}"
    if head in _UNARY:
        return f"{head} {arg(node[1])}"
    if head == "Prod":
        left = f"({_show(node[1])})" if node[1][0] == "Prod" else arg(node[1])
        return f"{left} × {_show(node[2])}"
    return head


def _decode(node: TypeNode, dec: Any, where: str) -> Any:
    head = node[0]

    def bad() -> SchemaError:
        return SchemaError(f"{where}: {dec!r} is not a {_show(node)}")

    if head in ("Nat", "UInt64", "Int", "Fin"):
        pattern = r"-?[0-9]+" if head == "Int" else r"[0-9]+"
        if not isinstance(dec, str) or not re.fullmatch(pattern, dec):
            raise bad()
        n = int(dec)
        if head == "Fin" and n >= node[1]:
            raise bad()
        if head == "UInt64" and n >= 2**64:
            raise bad()
        return n
    if head == "Bool":
        if not isinstance(dec, bool):
            raise bad()
        return dec
    if head in ("Char", "String"):
        if not isinstance(dec, str) or (head == "Char" and len(dec) != 1):
            raise bad()
        return dec
    if head == "Option":
        return None if dec is None else _decode(node[1], dec, where)
    if head in ("List", "Finset"):
        if not isinstance(dec, list):
            raise bad()
        return tuple(_decode(node[1], x, f"{where}[{i}]") for i, x in enumerate(dec))
    if head == "Prod":
        if not isinstance(dec, list) or len(dec) != 2:
            raise bad()
        return (_decode(node[1], dec[0], f"{where}[0]"), _decode(node[2], dec[1], f"{where}[1]"))
    raise bad()


# --- facts ------------------------------------------------------------------------------------


class Fact:
    """One exported fact, or one role or element of one. Opaque: see the module docstring."""

    __slots__ = ("_rec", "_node", "_dec", "_path", "_role")

    def __init__(self, rec: dict, node: TypeNode | None, dec: Any, path: tuple, role: str | None):
        self._rec = rec
        self._node = node  # None: no value (statement-only, several roles, or value-less stub)
        self._dec = dec
        self._path = path
        self._role = role  # the role this Fact stands for, when it is one

    # metadata -------------------------------------------------------------------------------

    key: str = property(lambda self: self._rec["key"])  # type: ignore[assignment]
    provenance: str = property(lambda self: self._rec["provenance"])  # type: ignore[assignment]
    decl: str = property(lambda self: self._rec["decl"])  # type: ignore[assignment]
    module: str = property(lambda self: self._rec["module"])  # type: ignore[assignment]
    statement: str | None = property(lambda self: self._rec["statement"])  # type: ignore[assignment]
    expr: str | None = property(lambda self: self._rec["expr"])  # type: ignore[assignment]
    check: str = property(lambda self: self._rec["check"])  # type: ignore[assignment]
    method: str = property(lambda self: self._rec["method"])  # type: ignore[assignment]
    check_decl: str | None = property(lambda self: self._rec["check_decl"])  # type: ignore[assignment]
    tier: str = property(lambda self: self._rec["tier"])  # type: ignore[assignment]
    olean_fresh: bool = property(lambda self: self._rec["olean_fresh"])  # type: ignore[assignment]

    @property
    def axioms(self) -> tuple[str, ...] | None:
        ax = self._rec["axioms"]
        return None if ax is None else tuple(ax)

    @property
    def concepts(self) -> tuple[str, ...]:
        return tuple(self._rec["concepts"])

    @property
    def checked(self) -> bool:
        """Read from a theorem's statement, or kernel-checked (release); not plain eval or stub."""
        return self.check in _CHECKED

    @property
    def is_stub(self) -> bool:
        return self.check == "stub"

    @property
    def ref(self) -> str:
        """Display reference: `key`, `key#role`, `key[3]`, `key#role[0][1]`."""
        out = self.key
        for p in self._path:
            out += f"[{p}]" if isinstance(p, int) else f"#{p}"
        return out

    @property
    def roles(self) -> tuple[str, ...]:
        """Role names of a theorem-role fact (empty otherwise)."""
        return tuple(self._rec["roles"] or ())

    def role(self, name: str) -> Fact:
        """The Fact for one named role of a theorem-role fact."""
        roles = self._rec["roles"] or {}
        if self._path and self._path != (self._role,):
            raise NotAFact(f"{self.ref}: roles belong to the whole fact {self.key!r}")
        if name not in roles:
            raise NotAFact(f"{self.key}: no role {name!r} (roles: {list(roles) or 'none'})")
        r = roles[name]
        return _wrap(self._rec, parse_type(r["type"]), r["dec"], (name,), name)

    # value ----------------------------------------------------------------------------------

    @property
    def has_value(self) -> bool:
        return self._node is not None

    @property
    def type(self) -> str | None:
        """The Lean type of the value (`Nat`, `List (Fin 30)`, ...), or None without a value."""
        return None if self._node is None else _show(self._node)

    @property
    def value(self) -> Any:
        """The decoded value (see the module docstring for the type mapping)."""
        if self._node is None:
            roles = self.roles
            if self.is_stub:
                raise MissingValue(f"{self.ref}: stub fact with no value yet")
            if len(roles) > 1:
                raise NotAFact(f"{self.ref}: several roles {list(roles)}; use .role(name)")
            raise MissingValue(f"{self.ref}: statement only, no value (roles: none)")
        return _decode(self._node, self._dec, self.ref)

    # opacity --------------------------------------------------------------------------------

    def _refuse(self, *_: Any) -> Any:
        raise NotAFact(f"{self.ref}: a Fact is not a number; format it with fmt.* instead")

    __int__ = __float__ = __index__ = __complex__ = __round__ = __trunc__ = _refuse
    __floor__ = __ceil__ = _refuse

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Fact):
            return NotImplemented
        return self._rec is other._rec and self._path == other._path

    def __hash__(self) -> int:
        return hash((self.key, self._path))

    def __repr__(self) -> str:
        return f"<{type(self).__name__} {self.ref}: {self.type or 'no value'}, tier {self.tier}>"

    __str__ = __repr__

    def __format__(self, spec: str) -> str:
        if spec:
            self._refuse()
        return repr(self)


class FactList(Fact):
    """A List, Finset or pair-valued Fact. `len()`, iteration and indexing give element Facts."""

    __slots__ = ()

    def _items(self) -> list:
        if self._node is None or not isinstance(self._dec, list):
            raise MissingValue(f"{self.ref}: no value")
        return self._dec

    def _elem(self, i: int) -> Fact:
        node = self._node
        assert node is not None
        sub = node[1 + i] if node[0] == "Prod" else node[1]
        return _wrap(self._rec, sub, self._items()[i], (*self._path, i), None)

    def __len__(self) -> int:
        return len(self._items())

    def __iter__(self) -> Iterator[Fact]:
        return (self._elem(i) for i in range(len(self)))

    def __getitem__(self, i: int) -> Fact:
        if not isinstance(i, int) or isinstance(i, bool):
            raise NotAFact(f"{self.ref}: index with an int, not {i!r}")
        n = len(self)
        if not -n <= i < n:
            raise NotAFact(f"{self.ref}: index {i} out of range for {n} elements")
        return self._elem(i % n)

    def __bool__(self) -> bool:
        return True


def _wrap(rec: dict, node: TypeNode | None, dec: Any, path: tuple, role: str | None) -> Fact:
    if node is not None and node[0] in _SEQ:
        return FactList(rec, node, dec, path, role)
    if node is not None and node[0] == "Option" and dec is not None and node[1][0] in _SEQ:
        return FactList(rec, node[1], dec, path, role)
    return Fact(rec, node, dec, path, role)


def _top(rec: dict) -> Fact:
    """The Fact a key names: its value, or its only role, or the bare statement."""
    if rec["provenance"] == "theorem-role":
        roles = rec["roles"] or {}
        if len(roles) == 1:
            (name, r), = roles.items()
            return _wrap(rec, parse_type(r["type"]), r["dec"], (), name)
        return Fact(rec, None, None, (), None)
    v = rec["value"]
    if v is None:
        return Fact(rec, None, None, (), None)
    return _wrap(rec, parse_type(v["type"]), v["dec"], (), None)


# --- the book ---------------------------------------------------------------------------------


class FactBook:
    """All facts of one load, by key. Not a dict: unknown keys raise `NotAFact`, never a default."""

    def __init__(self, mode: str, config: Config, doc: dict, records: dict[str, dict], stubs: set[str]):
        self.mode = mode
        self.config = config
        self.document = {k: v for k, v in doc.items() if k != "facts"}
        """The export's top-level fields (`lean_rev`, `generated_at`, `parts`, ...)."""
        self._records = records
        self._stub_keys = frozenset(stubs)
        self._facts: dict[str, Fact] = {}
        self._used: set[str] = set()

    def __getitem__(self, key: str) -> Fact:
        if not isinstance(key, str):
            raise NotAFact(f"fact keys are strings, not {key!r}")
        rec = self._records.get(key)
        if rec is None:
            raise NotAFact(f"no fact {key!r} in the {self.mode} export")
        self._used.add(key)
        f = self._facts.get(key)
        if f is None:
            f = self._facts[key] = _top(rec)
        return f

    def fact(self, key: str, role: str | None = None) -> Fact:
        """`book[key]`, or one role of it."""
        f = self[key]
        return f if role is None else f.role(role)

    def __contains__(self, key: object) -> bool:
        return key in self._records

    def __iter__(self) -> Iterator[str]:
        return iter(self._records)

    def __len__(self) -> int:
        return len(self._records)

    def keys(self) -> list[str]:
        return list(self._records)

    @property
    def stub_keys(self) -> frozenset[str]:
        """Keys whose fact came from the stub file (dev only)."""
        return self._stub_keys

    @property
    def used(self) -> frozenset[str]:
        """Keys looked up so far through this book."""
        return frozenset(self._used)

    @property
    def used_stubs(self) -> frozenset[str]:
        return frozenset(k for k in self._used if self._records[k]["check"] == "stub")

    def marks(self) -> list[str]:
        """Watermark texts for frames rendered so far: none in release; DEV (+ STUB) in dev."""
        if self.mode == "release":
            return []
        out = [self.config.marks["dev"]]
        if self.used_stubs:
            out.append(self.config.marks["stub"])
        return out

    def __repr__(self) -> str:
        return f"<FactBook {self.mode}: {len(self)} facts, {len(self._stub_keys)} stubs>"


# --- loading ----------------------------------------------------------------------------------


@cache
def _validator() -> jsonschema.protocols.Validator:
    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    cls = jsonschema.validators.validator_for(schema)
    cls.check_schema(schema)
    return cls(schema)


def _read(path: Path) -> Any:
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except OSError as e:
        raise FactError(f"cannot read {path}: {e}") from e
    except json.JSONDecodeError as e:
        raise SchemaError(f"{path}: not JSON: {e}") from e


def validate(doc: Any, where: str = "export") -> None:
    """Validate a document against `leanvid/schema.json`; raise `SchemaError` if it fails.

    Also checks what JSON Schema cannot: fact keys are unique, and every value decodes.
    """
    errors = sorted(_validator().iter_errors(doc), key=lambda e: list(e.absolute_path))
    if errors:
        lines = [f"{'/'.join(map(str, e.absolute_path)) or '<root>'}: {e.message}" for e in errors[:10]]
        more = f"\n  ... and {len(errors) - 10} more" if len(errors) > 10 else ""
        raise SchemaError(f"{where} does not match {SCHEMA_NAME}:\n  " + "\n  ".join(lines) + more)
    seen: set[str] = set()
    for rec in doc["facts"]:
        key = rec["key"]
        if key in seen:
            raise SchemaError(f"{where}: duplicate fact key {key!r}")
        seen.add(key)
        values = [("", rec["value"])] if rec["value"] is not None else []
        values += [(f"#{n}", r) for n, r in (rec["roles"] or {}).items()]
        for suffix, v in values:
            _decode(parse_type(v["type"]), v["dec"], key + suffix)


def release_offenders(doc: Any, config: Config) -> list[str]:
    """Everything a release load refuses in `doc` (empty when it may be used for release).

    Reads defensively, so a malformed document still gets a useful list.
    """
    rules = config.release
    out: list[str] = []
    if not isinstance(doc, dict):
        return ["document: not a JSON object"]
    if rules.require_export_mode_release and doc.get("mode") != "release":
        out.append(f"document: mode is {doc.get('mode')!r}; release needs an export made with --mode release")
    if rules.require_clean_lean and doc.get("lean_dirty") is not False:
        out.append("document: lean_dirty is not false (uncommitted Lean changes)")
    if rules.require_imports_fresh and doc.get("imports_fresh") is False:
        out.append("document: imports_fresh is false; rebuild the --import libraries and re-export")
    if rules.require_checks_sha and not doc.get("checks_sha"):
        out.append("document: checks_sha is missing (ReleaseChecks.lean not generated)")
    for rec in doc.get("facts") or []:
        if not isinstance(rec, dict):
            out.append("fact: not a JSON object")
            continue
        key = rec.get("key", "<no key>")
        why = []
        if rec.get("check") in rules.refuse_checks:
            why.append(f"check {rec.get('check')}")
        if rec.get("tier") in rules.refuse_tiers:
            why.append(f"tier {rec.get('tier')}")
        if rules.require_olean_fresh and rec.get("olean_fresh") is not True:
            why.append("stale olean")
        if why:
            out.append(f"fact {key}: {', '.join(why)}")
    return out


def load(
    mode: str | None = None,
    *,
    export_path: Path | str = EXPORT_PATH,
    stub_path: Path | str | None = STUB_PATH,
    config: Config | None = None,
) -> FactBook:
    """Load, validate and check the export. Prefer `book()`, which caches.

    `mode` defaults to the config's (`config.toml`, overridden by `LEANVID_MODE`).
    """
    config = config if config is not None else load_config()
    mode = mode if mode is not None else config.mode
    if mode not in MODES:
        raise FactError(f"mode must be one of {MODES}, got {mode!r}")

    doc = _read(Path(export_path))
    if mode == "release":
        offenders = release_offenders(doc, config)
        if offenders:
            raise ReleaseRefused(offenders)
    validate(doc, str(export_path))
    if doc["schema"] != SCHEMA_NAME:  # the schema pins it; kept explicit for the reader
        raise SchemaError(f"{export_path}: schema {doc['schema']!r} is not {SCHEMA_NAME}")

    records = {rec["key"]: rec for rec in doc["facts"]}
    stubs: set[str] = set()
    if mode == "dev" and stub_path is not None and Path(stub_path).exists():
        stub_doc = _read(Path(stub_path))
        validate(stub_doc, str(stub_path))
        shadowed = []
        for rec in stub_doc["facts"]:
            if rec["check"] != "stub":
                raise SchemaError(f"{stub_path}: fact {rec['key']!r} has check {rec['check']!r}; the stub file holds stubs only")
            if rec["key"] in records:
                shadowed.append(rec["key"])
                continue
            records[rec["key"]] = rec
            stubs.add(rec["key"])
        if shadowed:
            warnings.warn(f"{stub_path}: the export now provides {shadowed}; those stubs are ignored", stacklevel=2)
    return FactBook(mode, config, doc, records, stubs)


@cache
def _book(mode: str, config_path: Path) -> FactBook:
    return load(mode, config=load_config(config_path, env={"LEANVID_MODE": mode}))


def book(mode: str | None = None) -> FactBook:
    """The process-wide FactBook for `mode` (default: the configured mode), loaded once."""
    config = load_config()
    return _book(mode if mode is not None else config.mode, config.path)
