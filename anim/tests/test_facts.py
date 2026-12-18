"""Loading, schema validation, release refusal and the opaque Fact API (on the demo export)."""

from __future__ import annotations

import copy
import json

import pytest
from conftest import (
    DEMO_DEV,
    DEMO_RELEASE,
    doc_with,
    eval_fact,
    header,
    kernel_fact,
    stub_fact,
    theorem_fact,
    write,
)

from leanvid import facts
from leanvid.facts import (
    Fact,
    FactList,
    MissingValue,
    NotAFact,
    ReleaseRefused,
    SchemaError,
    parse_type,
)

DEMO = DEMO_DEV
RELEASE = DEMO_RELEASE


def _doc(path=DEMO):
    return json.loads(path.read_text(encoding="utf-8"))


# --- the fixture exports -------------------------------------------------------------------------


def test_demo_exports_validate():
    for path in (DEMO, RELEASE):
        doc = _doc(path)
        facts.validate(doc)
        assert doc["schema"] == "leanvid-export/1"


def test_demo_export_loads_in_dev(book):
    assert book.mode == "dev"
    assert len(book) == len(_doc()["facts"])
    assert book.document["schema"] == "leanvid-export/1"


def test_every_demo_fact_decodes(book):
    for key in book:
        f = book[key]
        assert f.key == key
        if f.has_value:
            f.value  # decodes without error
        for name in f.roles:
            f.role(name).value


def test_book_caches_per_mode(monkeypatch):
    monkeypatch.delenv("LEANVID_MODE", raising=False)
    assert facts.book("dev") is facts.book("dev")


# --- the Fact API --------------------------------------------------------------------------------


def test_single_role_theorem_is_its_role(book):
    d = book["two_mul_handshakes"]
    assert type(d.value) is int
    assert d.roles == ("factor",)
    assert d.role("factor").value == d.value
    assert d.provenance == "theorem-role" and d.checked and d.tier == "K"
    assert d.statement and d.axioms is not None


def test_multi_role_theorem_needs_a_role(book):
    u = book["handshakes_ten"]
    assert len(u.roles) > 1
    with pytest.raises(NotAFact, match="several roles"):
        u.value
    people = book.fact("handshakes_ten", "people")
    assert people == u.role("people")
    assert people.ref == "handshakes_ten#people"
    assert type(people.value) is int
    with pytest.raises(NotAFact, match="no role"):
        u.role("nope")


def test_statement_only_fact_has_no_value(book):
    f = book["handshakes"]
    assert f.roles == () and not f.has_value
    with pytest.raises(MissingValue):
        f.value


def test_unknown_key_is_not_a_fact(book):
    with pytest.raises(NotAFact, match="no fact 'nope'"):
        book["nope"]
    with pytest.raises(NotAFact):
        book[96]
    assert "nope" not in book and "handshakes" in book


def test_list_facts_are_fact_lists(book):
    xs = book["handshakes_up_to"]
    assert isinstance(xs, FactList)
    assert xs.type == "List Nat"
    assert len(xs) == len(xs.value)
    first = xs[0]
    assert isinstance(first, Fact) and first.ref == "handshakes_up_to[0]"
    assert first.value == xs.value[0]
    assert [e.value for e in xs] == list(xs.value)
    assert xs[-1].value == xs.value[-1]
    with pytest.raises(NotAFact, match="out of range"):
        xs[len(xs)]


def test_table_expands_to_input_facts(book):
    keys = [k for k in book if k.startswith("met.")]
    names = sorted({k.split(".")[1] for k in keys})
    assert len(keys) == len(names) ** 2
    assert all(book[k].provenance == "input" for k in keys)


def test_native_fact_is_tier_n(book):
    big = book["handshakes_big"]
    assert big.tier == "N" and big.checked
    assert any("native" in a for a in big.axioms)


def test_fact_is_opaque(book):
    f = book["handshakes_eleven"]
    for conv in (int, float, complex, round):
        with pytest.raises(NotAFact):
            conv(f)
    with pytest.raises(NotAFact):
        [0, 1][f]  # __index__
    with pytest.raises(TypeError):
        f + 1
    with pytest.raises(TypeError):
        f < f
    with pytest.raises(NotAFact):
        f"{f:,}"
    shown = str(f) + repr(f) + f"{f}"
    assert str(f.value) not in shown
    assert f != f.value


def test_usage_tracking_and_marks(book):
    book["handshakes_eleven"]
    assert "handshakes_eleven" in book.used
    assert book.marks() == [book.config.marks["dev"]]


# --- type grammar ---------------------------------------------------------------------------------


@pytest.mark.parametrize(
    "s, node",
    [
        ("Nat", ("Nat",)),
        ("Fin 30", ("Fin", 30)),
        ("List (Fin 30)", ("List", ("Fin", 30))),
        ("List (List (Fin 30))", ("List", ("List", ("Fin", 30)))),
        ("Nat × Bool", ("Prod", ("Nat",), ("Bool",))),
        ("Nat × Int × Char", ("Prod", ("Nat",), ("Prod", ("Int",), ("Char",)))),
        ("List (Nat × Nat)", ("List", ("Prod", ("Nat",), ("Nat",)))),
        ("Option (Finset (Fin 8))", ("Option", ("Finset", ("Fin", 8)))),
    ],
)
def test_parse_type(s, node):
    assert parse_type(s) == node
    assert facts._show(node) == s


@pytest.mark.parametrize("s", ["Float", "List", "Fin n", "(Nat", "Nat ×", "Nat Nat"])
def test_parse_type_rejects(s):
    with pytest.raises(SchemaError):
        parse_type(s)


def test_decodes_every_value_shape(make_book):
    b = make_book(
        [
            eval_fact("int", "Int", "-7"),
            eval_fact("bool", "Bool", True),
            eval_fact("char", "Char", "e"),
            eval_fact("str", "String", "ed"),
            eval_fact("u64", "UInt64", "21"),
            eval_fact("pair", "Nat × Bool", ["3", False]),
            eval_fact("pairs", "List (Nat × Nat)", [["1", "2"], ["3", "4"]]),
            eval_fact("fs", "Finset (Fin 30)", ["2", "5"]),
            eval_fact("none", "Option Nat", None),
            eval_fact("some", "Option Nat", "4"),
            eval_fact("raw", "Nat", "9", provenance="input"),
        ]
    )
    assert b["int"].value == -7
    assert b["bool"].value is True
    assert b["char"].value == "e" and b["str"].value == "ed"
    assert b["u64"].value == 21
    assert b["pair"].value == (3, False) and len(b["pair"]) == 2
    assert b["pairs"].value == ((1, 2), (3, 4)) and b["pairs"][1][0].value == 3
    assert b["fs"].value == (2, 5)
    assert b["none"].value is None and b["some"].value == 4
    assert b["raw"].provenance == "input"


def test_fin_out_of_range_is_rejected(make_book):
    with pytest.raises(SchemaError, match="not a Fin 30"):
        make_book([eval_fact("k", "Fin 30", "30")])


# --- schema validation ----------------------------------------------------------------------------


def test_hand_edited_tier_fails_validation():
    doc = _doc()
    f = next(f for f in doc["facts"] if f["provenance"] != "theorem-role")
    f["tier"] = "K" if f["tier"] == "unchecked" else "unchecked"  # wrong in a dev or release export
    with pytest.raises(SchemaError):
        facts.validate(doc)


def test_native_axiom_must_be_tier_n():
    doc = _doc(RELEASE)
    f = next(f for f in doc["facts"] if f["tier"] == "N")
    f["tier"] = "K"
    with pytest.raises(SchemaError):
        facts.validate(doc)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda d: d.pop("lean_rev"),
        lambda d: d.update(schema="leanvid-export/2"),
        lambda d: d.update(mode="preview"),
        lambda d: d["facts"][0].update(surprise=1),
        lambda d: d["facts"][0].pop("tier"),
        lambda d: d["facts"].append(copy.deepcopy(d["facts"][0])),  # duplicate key
    ],
    ids=["missing-field", "schema-version", "mode", "extra-field", "missing-tier", "duplicate-key"],
)
def test_malformed_documents_fail(mutate):
    doc = _doc()
    mutate(doc)
    with pytest.raises(SchemaError):
        facts.validate(doc)


def test_nat_value_must_be_a_decimal_string(make_book):
    with pytest.raises(SchemaError):
        make_book([eval_fact("n", "Nat", 5)])


def test_load_rejects_invalid_export(tmp_path, config):
    doc = header()
    doc["facts"] = [eval_fact("n", "Nat", "1")]
    doc["facts"][0]["check"] = "theorem"
    path = write(tmp_path / "bad.json", doc)
    with pytest.raises(SchemaError):
        facts.load("dev", export_path=path, stub_path=None, config=config)


# --- release refusal ------------------------------------------------------------------------------


def test_release_refuses_the_dev_export(config):
    with pytest.raises(ReleaseRefused) as e:
        facts.load("release", export_path=DEMO, stub_path=None, config=config)
    offenders = e.value.offenders
    assert any(o.startswith("document: mode is 'dev'") for o in offenders)
    assert any(o.startswith("document: checks_sha") for o in offenders)
    assert any(o.startswith("fact handshakes_eleven: check eval, tier unchecked") for o in offenders)


def test_release_accepts_the_demo_release_export(release_book):
    assert release_book.mode == "release" and release_book.marks() == []
    assert release_book["handshakes_eleven"].check == "kernel"


def test_release_accepts_a_checked_release_export(make_book):
    records = [
        kernel_fact("n", "Nat", "12"),
        theorem_fact("t", {"value": ("Nat", "3")}),
        theorem_fact("nt", {"value": ("Nat", "4")}, tier="N"),
    ]
    b = make_book(doc_with(records, "release"), mode="release")
    assert b.mode == "release" and b["n"].value == 12 and b["nt"].tier == "N"
    assert b.marks() == []


@pytest.mark.parametrize(
    "record, why",
    [
        (eval_fact("n", "Nat", "1"), "check eval"),
        (stub_fact("n", ("Nat", "1")), "check stub"),
        ({**kernel_fact("n", "Nat", "1"), "olean_fresh": False}, "stale olean"),
        (
            {**theorem_fact("n", {}), "axioms": ["sorryAx"], "tier": "other"},
            "tier other",
        ),
    ],
    ids=["eval", "stub", "stale", "other-axiom"],
)
def test_release_refuses_unchecked_facts(make_book, record, why):
    with pytest.raises(ReleaseRefused, match=why):
        make_book(doc_with([record], "release"), mode="release")


@pytest.mark.parametrize(
    "field, value, why",
    [
        ("mode", "dev", "mode is 'dev'"),
        ("lean_dirty", True, "lean_dirty"),
        ("imports_fresh", False, "imports_fresh"),
        ("checks_sha", None, "checks_sha"),
    ],
)
def test_release_refuses_document_flags(make_book, field, value, why):
    doc = doc_with([kernel_fact("n", "Nat", "1")], "release")
    doc[field] = value
    with pytest.raises(ReleaseRefused, match=why):
        make_book(doc, mode="release")


def test_release_never_reads_the_stub_file(make_book):
    doc = doc_with([kernel_fact("n", "Nat", "1")], "release")
    stub = doc_with([stub_fact("later", ("Nat", "2"))])
    b = make_book(doc, mode="release", stub=stub)
    assert b.stub_keys == frozenset()
    with pytest.raises(NotAFact):
        b["later"]


def test_mode_must_be_known(config):
    with pytest.raises(facts.FactError):
        facts.load("preview", export_path=DEMO, config=config)


# --- dev stubs ------------------------------------------------------------------------------------


def test_dev_overlays_stubs_and_marks_them(make_book):
    stub = doc_with([stub_fact("later"), stub_fact("soon", ("Nat", "5"))])
    b = make_book([eval_fact("n", "Nat", "1")], stub=stub)
    assert b.stub_keys == {"later", "soon"}
    assert b["soon"].is_stub and b["soon"].value == 5
    assert b.marks() == [b.config.marks["dev"], b.config.marks["stub"]]
    with pytest.raises(MissingValue, match="stub"):
        b["later"].value


def test_real_export_wins_over_a_stale_stub(make_book):
    stub = doc_with([stub_fact("n", ("Nat", "9"))])
    with pytest.warns(UserWarning, match="ignored"):
        b = make_book([eval_fact("n", "Nat", "1")], stub=stub)
    assert b["n"].value == 1 and not b["n"].is_stub


def test_stub_file_may_hold_only_stubs(make_book):
    stub = doc_with([eval_fact("x", "Nat", "1")])
    with pytest.raises(SchemaError, match="stubs only"):
        make_book([eval_fact("n", "Nat", "1")], stub=stub)
