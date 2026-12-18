"""`leanvid lint`: each rule on small synthetic episodes, plus the good and bad fixtures.

Synthetic episodes are written to a temporary tree laid out like `anim/`, with the fixture rules
`fixtures/rules/lint.toml` as their `registry/lint.toml`. Their narration exercises the rules; it is
not series narration. Fact keys are the demo export's, but no test types a fact's value.
"""

from __future__ import annotations

import shutil
import textwrap
from pathlib import Path

import pytest

from leanvid import cli
from leanvid.lint import Project, RegistryError, lint, load_allowed, load_rules, scan_scene

FIXTURES = Path(__file__).parent / "fixtures"
RULES = FIXTURES / "rules" / "lint.toml"


def beat(id: str, say: str = "", kind: str = "content", facts: list[str] | None = None) -> str:
    facts_line = f"\nfacts = {facts!r}".replace("'", '"') if facts else ""
    say = say.replace('"', '\\"')
    return f'\n[[beat]]\nid = "{id}"\nkind = "{kind}"\nsay = "{say}"{facts_line}\n'


def script(ep: str, *beats: str, title: str = "A fixture") -> str:
    return f'[episode]\nid = "{ep}"\ntitle = "{title}"\n' + "".join(beats)


def scene(ep: str, *methods: str, extra: str = "") -> str:
    body = "\n".join(textwrap.indent(textwrap.dedent(m).strip(), "    ") for m in methods)
    return f"from leanvid import fmt, notation, theme\nfrom leanvid.beat import BeatScene\n{extra}\n\nclass S(BeatScene):\n    SCRIPT = '{ep}'\n\n{body}\n"


def method(name: str, *lines: str) -> str:
    return f"def beat_{name}(self, beat):\n" + "\n".join("    " + ln for ln in (lines or ("pass",)))


class Tree:
    def __init__(self, root: Path, rules: bool = True):
        self.root = root
        (root / "registry").mkdir(parents=True, exist_ok=True)
        (root / "scenes").mkdir(exist_ok=True)
        if rules:
            shutil.copy(RULES, root / "registry" / "lint.toml")

    def episode(self, ep: str, script_text: str, registry: str = "", scene_text: str | None = None) -> "Tree":
        d = self.root / "episodes" / ep
        d.mkdir(parents=True, exist_ok=True)
        (d / "script.toml").write_text(script_text)
        (self.root / "registry" / f"{ep}.toml").write_text(f'[episode]\nid = "{ep}"\n' + textwrap.dedent(registry))
        if scene_text is not None:
            (self.root / "scenes" / f"{ep}.py").write_text(scene_text)
        return self

    def allowed(self, text: str) -> "Tree":
        (self.root / "registry" / "allowed_phrases.toml").write_text(textwrap.dedent(text))
        return self

    def lint(self, ep: str, book):
        return lint(ep, Project(self.root), book=book)


@pytest.fixture
def tree(tmp_path):
    return Tree(tmp_path)


def errors(rep, rule: str) -> list[str]:
    return [f.message for f in rep.errors if f.rule == rule]


def plain_scene(ep: str, *ids: str) -> str:
    return scene(ep, *(method(i) for i in ids))


# --- the fixtures ------------------------------------------------------------------------------------


def test_good_fixture_passes(book):
    rep = lint("e01", Project(FIXTURES / "good"), book=book)
    assert rep.ok, "\n".join(map(str, rep.errors))


def test_bad_fixture_shows_every_failure_kind(book):
    rep = lint("e01", Project(FIXTURES / "bad"), book=book)
    assert rep.rules() == {"scene", "registry", "latex", "gated-fact", "number", "term", "meaning", "banned", "native"}
    assert any(f.rule == "value" for f in rep.warnings)


def test_cli_exit_codes(capsys, monkeypatch, book):
    monkeypatch.setattr("leanvid.facts.book", lambda mode=None: book)
    assert cli.main(["lint", "e01", "--root", str(FIXTURES / "good")]) == 0
    assert cli.main(["lint", "e01", "--root", str(FIXTURES / "bad")]) == 1
    out = capsys.readouterr().out
    assert "FAIL" in out and "PASS" in out


# --- the rules file ------------------------------------------------------------------------------------


def test_rules_file_loads():
    rules = load_rules(RULES)
    assert set(rules.meanings) == {"least", "only", "knowing"}
    assert rules.meanings["least"].fact == "handshakes_eleven"
    assert rules.banned and rules.aliases and rules.knowing and rules.qualifier


def test_missing_rules_file_runs_only_the_generic_rules(tmp_path, book):
    t = Tree(tmp_path, rules=False)
    rep = t.episode("e01", script("e01", beat("a", "The fewest. Do not stumble. Lean proved it.")), "", plain_scene("e01", "a")).lint("e01", book)
    assert rep.ok, rep.errors
    rep = t.episode("e01", script("e01", beat("a", "Eight of them.")), "", plain_scene("e01", "a")).lint("e01", book)
    assert errors(rep, "number")


@pytest.mark.parametrize(
    "body, why",
    [
        ('[[meaning]]\nname = "x"\n', "words"),
        ('[[banned]]\nlabel = "x"\n', "exactly one of"),
        ('[[banned]]\nlabel = "x"\npattern = "("\n', "bad pattern"),
        ('[native]\nknowing = ["proved"]\n', "both"),
        ('surprise = 1\n', "unknown"),
    ],
)
def test_rules_file_rejects(tmp_path, body, why):
    p = tmp_path / "lint.toml"
    p.write_text(body)
    with pytest.raises(RegistryError, match=why):
        load_rules(p)


def test_gate_for_an_undeclared_meaning(tree, book):
    reg = '[[gate]]\nmeaning = "nonsense"\nopens_at = "a"\nsource = "handshakes_eleven"\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert any("not one of" in m for m in errors(rep, "registry"))


# --- terms: show, then name ----------------------------------------------------------------------------

TERM = """
[[term]]
term = "invariant"
shown_at = "show"
named_at = "name"
source = "handshakes_eleven"
"""


def test_term_before_named_at(tree, book):
    s = script("e01", beat("early", "It is an invariant."), beat("show", "The count stays put."), beat("name", "We call it an invariant."))
    rep = tree.episode("e01", s, TERM, plain_scene("e01", "early", "show", "name")).lint("e01", book)
    assert len(errors(rep, "term")) == 1 and "named_at e01 beat 'name'" in errors(rep, "term")[0]


def test_term_after_named_at_passes(tree, book):
    s = script("e01", beat("show", "The count stays put."), beat("name", "We call it an invariant."), beat("later", "Invariants again."))
    rep = tree.episode("e01", s, TERM, plain_scene("e01", "show", "name", "later")).lint("e01", book)
    assert rep.ok, rep.errors


def test_term_named_in_a_later_episode(tree, book):
    tree.episode("e02", script("e02", beat("orbit", "This is an orbit.")), '[[term]]\nterm = "orbit"\nnamed_at = "orbit"\nsource = "handshakes"\n')
    rep = tree.episode("e01", script("e01", beat("a", "Every orbit has the same size.")), "", plain_scene("e01", "a")).lint("e01", book)
    assert any("named_at e02 beat 'orbit'" in m for m in errors(rep, "term"))


def test_named_at_beat_must_say_the_name(tree, book):
    s = script("e01", beat("show", "The count stays put."), beat("name", "Nothing here names it."))
    rep = tree.episode("e01", s, TERM, plain_scene("e01", "show", "name")).lint("e01", book)
    assert any("never says or shows the name" in m for m in errors(rep, "registry"))


def test_shown_after_named(tree, book):
    reg = TERM + "shown_as = [\"never moves\"]\n"
    s = script("e01", beat("show", "A count that never moves."), beat("name", "It is an invariant."), beat("later", "It never moves."))
    rep = tree.episode("e01", s, reg, plain_scene("e01", "show", "name", "later")).lint("e01", book)
    assert len(errors(rep, "term")) == 1 and "'never moves' after 'invariant'" in errors(rep, "term")[0]


def test_signed_alias_from_rules_stays_legal(tree, book):
    reg = '[[term]]\nterm = "orbit"\nnamed_at = "name"\nsource = "handshakes"\nshown_as = ["family"]\naliases = ["family", "families"]\n'
    s = script("e01", beat("show", "A family of arrangements."), beat("name", "Each family is an orbit."), beat("later", "Every family has the same size."))
    rep = tree.episode("e01", s, reg, plain_scene("e01", "show", "name", "later")).lint("e01", book)
    assert rep.ok, rep.errors


def test_unsigned_alias(tree, book):
    reg = TERM + 'aliases = ["constant"]\n'
    s = script("e01", beat("show", "It stays put."), beat("name", "An invariant."))
    rep = tree.episode("e01", s, reg, plain_scene("e01", "show", "name")).lint("e01", book)
    assert any("not [[alias]] pairs" in m for m in errors(rep, "registry"))
    rep = tree.episode("e01", s, reg + 'signed = "reviewer"\n', plain_scene("e01", "show", "name")).lint("e01", book)
    assert not errors(rep, "registry")


def test_shown_at_after_named_at(tree, book):
    reg = '[[term]]\nterm = "invariant"\nshown_at = "name"\nnamed_at = "show"\nsource = "handshakes_eleven"\n'
    s = script("e01", beat("show", "An invariant."), beat("name", "It stays put."))
    rep = tree.episode("e01", s, reg, plain_scene("e01", "show", "name")).lint("e01", book)
    assert any("show, then name" in m for m in errors(rep, "registry"))


def test_description_only_term(tree, book):
    reg = """
    [[term]]
    term = "triangular number"
    description_only = true
    source = "handshakes"

    [description]
    body = "This is a triangular number in disguise."
    """
    rep = tree.episode("e01", script("e01", beat("a", "Nothing to see.")), reg, plain_scene("e01", "a")).lint("e01", book)
    assert rep.ok, rep.errors
    rep = tree.episode("e01", script("e01", beat("a", "A triangular number.")), reg, plain_scene("e01", "a")).lint("e01", book)
    assert any("description-only" in m for m in errors(rep, "term"))


def test_bad_source(tree, book):
    reg = '[[term]]\nterm = "invariant"\nnamed_at = "a"\nsource = "no_such_fact"\n'
    rep = tree.episode("e01", script("e01", beat("a", "An invariant.")), reg, plain_scene("e01", "a")).lint("e01", book)
    assert any("no_such_fact" in m for m in errors(rep, "registry"))


# --- glyphs ----------------------------------------------------------------------------------------------

GLYPH_TERM = '[[term]]\nterm = "factorial"\nnamed_at = "name"\nsource = "handshakes_ten#people"\nglyphs = ["!"]\n'


def test_glyph_from_a_styled_fact_before_its_name(tree, book):
    s = script("e01", beat("early", "Arrangements.", facts=["handshakes_ten#people|factorial"]), beat("name", "That is a factorial."))
    rep = tree.episode("e01", s, GLYPH_TERM, plain_scene("e01", "early", "name")).lint("e01", book)
    assert any("glyph '!' is drawn before it is named" in m for m in errors(rep, "term"))


def test_glyph_after_its_name(tree, book):
    s = script("e01", beat("name", "That is a factorial."), beat("later", "Arrangements.", facts=["handshakes_ten#people|factorial"]))
    rep = tree.episode("e01", s, GLYPH_TERM, plain_scene("e01", "name", "later")).lint("e01", book)
    assert rep.ok, rep.errors


def test_glyph_from_scene_code_without_a_row(tree, book):
    sc = scene("e01", method("a", "self.add(theme.text(notation.TIMES, 'body'))"))
    rep = tree.episode("e01", script("e01", beat("a", "Choices multiply.")), "", sc).lint("e01", book)
    assert any("glyph '×' is drawn but no registry row names it" in m for m in errors(rep, "term"))


def test_glyph_from_sci_style_name(tree, book):
    sc = scene("e01", method("a", "self.add(BigNumber(self.fact('handshakes_eleven'), 'sci'))"))
    rep = tree.episode("e01", script("e01", beat("a", "Many.", facts=["handshakes_eleven"])), "", sc).lint("e01", book)
    msgs = errors(rep, "term")
    assert any("'×'" in m for m in msgs) and any("'superscript'" in m for m in msgs)


# --- meaning gates ---------------------------------------------------------------------------------------

LEAST_GATE = '[[gate]]\nmeaning = "least"\nopens_at = "result"\nsource = "handshakes_eleven"\n'


def test_least_word_before_its_gate(tree, book):
    s = script("e02", beat("a", "The fewest pairs win."), beat("result", "{f:handshakes_eleven|spoken}.", facts=["handshakes_eleven"]))
    rep = tree.episode("e02", s, LEAST_GATE, plain_scene("e02", "a", "result")).lint("e02", book)
    assert len(errors(rep, "meaning")) == 1 and "'least'" in errors(rep, "meaning")[0]


def test_least_word_after_its_gate(tree, book):
    s = script("e02", beat("result", "This is the fewest: {f:handshakes_eleven|spoken}.", facts=["handshakes_eleven"]), beat("b", "Nothing goes lower."))
    rep = tree.episode("e02", s, LEAST_GATE, plain_scene("e02", "result", "b")).lint("e02", book)
    assert rep.ok, rep.errors


def test_gate_opens_series_wide(tree, book):
    tree.episode("e01", script("e01", beat("result", "{f:handshakes_eleven|spoken}.", facts=["handshakes_eleven"])), LEAST_GATE)
    rep = tree.episode("e02", script("e02", beat("a", "The lowest count.")), "", plain_scene("e02", "a")).lint("e02", book)
    assert not errors(rep, "meaning")


def test_gate_with_wrong_source_never_opens(tree, book):
    gate = '[[gate]]\nmeaning = "least"\nopens_at = "result"\nsource = "two_mul_handshakes"\n'
    s = script("e02", beat("result", "{f:two_mul_handshakes|spoken}.", facts=["two_mul_handshakes"]), beat("b", "The fewest."))
    rep = tree.episode("e02", s, gate, plain_scene("e02", "result", "b")).lint("e02", book)
    assert any("must be handshakes_eleven" in m for m in errors(rep, "registry"))
    assert errors(rep, "meaning")


def test_gate_beat_must_list_its_fact(tree, book):
    s = script("e02", beat("result", "Here."))
    rep = tree.episode("e02", s, LEAST_GATE, plain_scene("e02", "result")).lint("e02", book)
    assert any("must list handshakes_eleven" in m for m in errors(rep, "registry"))


def test_keyed_to_another_source_is_another_meaning(tree, book):
    reg = '[[keyed]]\nphrase = "only the pairs"\nsource = "handshakes"\n'
    s = script("e02", beat("a", "The count sees only the pairs."))
    rep = tree.episode("e02", s, reg, plain_scene("e02", "a")).lint("e02", book)
    assert rep.ok, rep.errors


def test_keyed_to_the_gate_fact_does_not_open_it(tree, book):
    reg = '[[keyed]]\nphrase = "the fewest"\nsource = "handshakes_eleven"\n'
    rep = tree.episode("e02", script("e02", beat("a", "This is the fewest.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert errors(rep, "meaning")


@pytest.mark.parametrize("word", ["proved", "checked", "known", "Lean shows"])
def test_verbs_of_knowing(tree, book, word):
    rep = tree.episode("e02", script("e02", beat("a", f"It is {word} here.")), "", plain_scene("e02", "a")).lint("e02", book)
    assert any("'knowing'" in m for m in errors(rep, "meaning"))


def test_gated_fact_before_its_gate(tree, book):
    s = script("e01", beat("a", "Here is {f:handshakes_eleven|spoken}.", facts=["handshakes_eleven"]))
    rep = tree.episode("e01", s, "", plain_scene("e01", "a")).lint("e01", book)
    assert any("handshakes_eleven before the 'least' gate" in m for m in errors(rep, "gated-fact"))


# --- banned phrases ----------------------------------------------------------------------------------------


@pytest.mark.parametrize("say", ["Do not stumble.", "Not the best party.", "Its order is fixed.", "It ran for years.", "It needs memory."])
def test_banned(tree, book, say):
    rep = tree.episode("e02", script("e02", beat("a", say)), "", plain_scene("e02", "a")).lint("e02", book)
    assert errors(rep, "banned"), say


def test_banned_description_exception(tree, book):
    reg = '[description]\nbody = "The order of the guests does not matter."\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert not errors(rep, "banned"), errors(rep, "banned")
    reg = '[description]\nbody = "Do not stumble."\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert errors(rep, "banned")


def test_banned_in_scene_strings(tree, book):
    sc = scene("e02", method("a", "self.play(self.caption.show('a little stumble'))"))
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), "", sc).lint("e02", book)
    assert any("stumble" in m for m in errors(rep, "banned"))


# --- native facts --------------------------------------------------------------------------------------------

KNOWING_GATE = '[[gate]]\nmeaning = "knowing"\nopens_at = "result"\nsource = "handshakes_big"\n'


def test_native_claim_needs_the_qualifier(tree, book):
    s = script("e05", beat("result", "Lean proved it is {f:handshakes_big#value|spoken}.", facts=["handshakes_big", "handshakes_big#value"]))
    rep = tree.episode("e05", s, KNOWING_GATE, plain_scene("e05", "result")).lint("e05", book)
    assert errors(rep, "native")
    s = script("e05", beat("result", "Running compiled code, Lean proved it is {f:handshakes_big#value|spoken}.", facts=["handshakes_big", "handshakes_big#value"]))
    rep = tree.episode("e05", s, KNOWING_GATE, plain_scene("e05", "result")).lint("e05", book)
    assert rep.ok, rep.errors


def test_kernel_claim_needs_no_qualifier(tree, book):
    gate = '[[gate]]\nmeaning = "knowing"\nopens_at = "result"\nsource = "handshakes_ten"\n'
    s = script("e05", beat("result", "Lean proved it is {f:handshakes_ten#value|spoken}.", facts=["handshakes_ten", "handshakes_ten#value"]))
    rep = tree.episode("e05", s, gate, plain_scene("e05", "result")).lint("e05", book)
    assert rep.ok, rep.errors


# --- numbers -----------------------------------------------------------------------------------------------


@pytest.mark.parametrize("say", ["Eight guests.", "Twice as many.", "The second guest.", "A dozen guests.", "Thirty-four."])
def test_number_words_in_narration(tree, book, say):
    rep = tree.episode("e02", script("e02", beat("a", say)), "", plain_scene("e02", "a")).lint("e02", book)
    assert errors(rep, "number"), say


def test_placeholders_and_one_are_keyed(tree, book):
    s = script("e02", beat("a", "There are {f:handshakes_ten#people|spoken} guests, one per chair.", facts=["handshakes_ten#people"]))
    rep = tree.episode("e02", s, "", plain_scene("e02", "a")).lint("e02", book)
    assert rep.ok, rep.errors


def test_title_is_linted(tree, book):
    rep = tree.episode("e02", script("e02", beat("a", "Fine."), title="Shake twice"), "", plain_scene("e02", "a")).lint("e02", book)
    assert any("twice" in m for m in errors(rep, "number"))
    reg = '[[keyed]]\nphrase = "twice"\nsource = "two_mul_handshakes"\nwhere = ["title"]\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine."), title="Shake twice"), reg, plain_scene("e02", "a")).lint("e02", book)
    assert not errors(rep, "number")


def test_keyed_where_is_scoped(tree, book):
    reg = '[[keyed]]\nphrase = "ten guests"\nsource = "handshakes_ten#people"\nwhere = ["a"]\n'
    s = script("e02", beat("a", "Ten guests."), beat("b", "Ten guests."))
    rep = tree.episode("e02", s, reg, plain_scene("e02", "a", "b")).lint("e02", book)
    assert len(errors(rep, "number")) == 1


def test_allowed_phrase_masks_number_words(tree, book):
    tree.allowed('[[phrase]]\ntext = "second nature"\nreason = "idiom"\nsigned = "reviewer"\n')
    rep = tree.episode("e02", script("e02", beat("a", "It becomes second nature.")), "", plain_scene("e02", "a")).lint("e02", book)
    assert rep.ok, rep.errors


def test_allowed_phrases_hold_no_digits(tmp_path):
    p = tmp_path / "allowed_phrases.toml"
    p.write_text('[[phrase]]\ntext = "top 10"\nreason = "x"\nsigned = "reviewer"\n')
    with pytest.raises(Exception, match="digit"):
        load_allowed(p)


def test_shipped_registry_files_load():
    from leanvid import ANIM

    rows = load_allowed(ANIM / "registry" / "allowed_phrases.toml")
    assert all(r.signed and r.reason for r in rows)
    load_rules(ANIM / "registry" / "lint.toml")


def test_scene_digits_and_fmt(tree, book):
    good = method("a", "n = self.fact('handshakes_ten#people')", "self.add(theme.text(f'{fmt.digits(n)} guests', 'body'))")
    rep = tree.episode("e02", script("e02", beat("a", "Guests.", facts=["handshakes_ten#people"])), "", scene("e02", good)).lint("e02", book)
    assert rep.ok, rep.errors
    bad = method("a", "self.add(theme.text('12 guests', 'body'))")
    rep = tree.episode("e02", script("e02", beat("a", "Guests.")), "", scene("e02", bad)).lint("e02", book)
    assert errors(rep, "number")


def test_description_numbers(tree, book):
    reg = '[description]\none_idea = "There are {f:handshakes_ten#people|digits} guests and eight chairs."\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert [f.where for f in rep.errors if f.rule == "number"] == ["e02 description one_idea"]


# --- scene code -------------------------------------------------------------------------------------------


def test_scene_strings_are_attributed_to_the_reaching_beat():
    src = scene(
        "e01",
        method("a", "pass"),
        method("b", "self.helper()"),
        "def helper(self):\n    self.add(theme.text(LABEL, 'body'))",
        extra="LABEL = 'a label here'",
    )
    scan = scan_scene(src, ["a", "b"])
    assert [(t.text, t.beat, t.reached) for t in scan.texts] == [("a label here", 1, True)]


def test_unreached_strings_count_at_the_first_beat():
    src = scene("e01", method("a", "pass"), method("b", "pass"), "def unused(self):\n    return 'some words'")
    scan = scan_scene(src, ["a", "b"])
    assert [(t.text, t.beat, t.reached) for t in scan.texts] == [("some words", 0, False)]


def test_docstrings_and_identifiers_are_not_scanned():
    src = scene("e01", method("a", "'''A docstring with 42 and a stumble.'''", "self.slots.place('main', self.fact('handshakes_up_to[0]'))"))
    scan = scan_scene(src, ["a"])
    assert scan.texts == []


def test_value_read_is_a_warning(tree, book):
    sc = scene("e02", method("a", "n = self.fact('handshakes_ten#people')", "assert n.value"))
    rep = tree.episode("e02", script("e02", beat("a", "Guests.", facts=["handshakes_ten#people"])), "", sc).lint("e02", book)
    assert rep.ok and [f.rule for f in rep.warnings] == ["value"]


@pytest.mark.parametrize("name", ["MathTex", "Tex", "Integer", "DecimalNumber", "Table", "Brace", "Title"])
def test_latex_classes(tree, book, name):
    sc = scene("e02", method("a", f"self.add({name}('x'))"), extra=f"from manim import {name}")
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), "", sc).lint("e02", book)
    assert len(errors(rep, "latex")) == 2


def test_missing_beat_method(tree, book):
    rep = tree.episode("e02", script("e02", beat("a", "Fine."), beat("b", "Fine.")), "", plain_scene("e02", "a")).lint("e02", book)
    assert any("beat_b" in m for m in errors(rep, "scene"))


def test_script_error_stops_the_lint(tree, book):
    rep = tree.episode("e02", script("e02", beat("a", "There are 7 guests.")), "", plain_scene("e02", "a")).lint("e02", book)
    assert [f.rule for f in rep.errors] == ["script"]


# --- ratios: `{f:NUM/DEN|STYLE}` ----------------------------------------------------------------------------

RATIO_FACTS = ["handshakes_ten#value", "handshakes_ten#people"]


def test_ratio_placeholder_lints_like_any_fact_ref(tree, book):
    s = script("e02", beat("a", "That is {f:handshakes_ten#value/handshakes_ten#people|pct_spoken} of them.", facts=RATIO_FACTS))
    rep = tree.episode("e02", s, "", plain_scene("e02", "a")).lint("e02", book)
    assert rep.ok, rep.errors


def test_ratio_output_is_checked_for_terms(tree, book):
    # the formatted output ("… percent") is a unit like any placeholder's: a term it contains may
    # not be said before the term is named
    s = script(
        "e02",
        beat("a", "That is {f:handshakes_ten#value/handshakes_ten#people|pct_spoken} of them.", facts=RATIO_FACTS),
        beat("b", "Percent is the word.", facts=RATIO_FACTS),
    )
    reg = '[[term]]\nterm = "percent"\nnamed_at = "b"\nsource = "decl:Demo.handshakes_ten"\n'
    rep = tree.episode("e02", s, reg, plain_scene("e02", "a", "b")).lint("e02", book)
    assert any("before it is named" in m for m in errors(rep, "term"))


def test_ratio_operand_not_listed_in_facts_is_an_error(tree, book):
    s = script("e02", beat("a", "That is {f:handshakes_ten#value/handshakes_ten#people|pct}.", facts=["handshakes_ten#value"]))
    rep = tree.episode("e02", s, "", plain_scene("e02", "a")).lint("e02", book)
    assert [f.rule for f in rep.errors] == ["script"] and "handshakes_ten#people" in rep.errors[0].message


def test_ratio_with_a_plain_style_or_a_missing_fact_is_an_error(tree, book):
    for say, why in (
        ("{f:handshakes_ten#value/handshakes_ten#people|spoken}", "unknown ratio style"),
        ("{f:handshakes_ten#value/no_such_fact|pct}", "no fact"),
    ):
        rep = tree.episode("e02", script("e02", beat("a", say, facts=RATIO_FACTS)), "", plain_scene("e02", "a")).lint("e02", book)
        assert [f.rule for f in rep.errors] == ["script"] and why in rep.errors[0].message


def test_ratio_facts_entry_is_linted_and_a_ratio_is_not_a_registry_source(tree, book):
    s = script("e02", beat("a", "Fine.", facts=["handshakes_ten#value/handshakes_ten#people|pct"]))
    assert tree.episode("e02", s, "", plain_scene("e02", "a")).lint("e02", book).ok
    reg = '[[term]]\nterm = "handshake"\nnamed_at = "a"\nsource = "handshakes_ten#value/handshakes_ten#people"\n'
    rep = tree.episode("e02", script("e02", beat("a", "A handshake.", facts=RATIO_FACTS)), reg, plain_scene("e02", "a")).lint("e02", book)
    assert any("source" in m for m in errors(rep, "registry"))


def test_a_gated_operand_is_still_gated(tree, book):
    # handshakes_eleven is the fixture rules' `least` fact: a ratio mentions it like any placeholder
    s = script("e02", beat("a", "That is {f:handshakes_eleven/handshakes_ten#value|pct}.", facts=["handshakes_eleven", "handshakes_ten#value"]))
    rep = tree.episode("e02", s, "", plain_scene("e02", "a")).lint("e02", book)
    assert any("handshakes_eleven" in m for m in errors(rep, "gated-fact"))


def test_ratio_in_the_description(tree, book):
    reg = '[description]\none_idea = "About {f:handshakes_ten#value/handshakes_ten#people|pct_spoken} of them."\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert rep.ok, rep.errors
    reg = '[description]\none_idea = "About {f:handshakes_ten#value/handshakes_ten#people|nope} of them."\n'
    rep = tree.episode("e02", script("e02", beat("a", "Fine.")), reg, plain_scene("e02", "a")).lint("e02", book)
    assert any("unknown ratio style" in m for m in errors(rep, "registry"))


def test_a_native_operand_triggers_the_native_rule(tree, book):
    s = script("e05", beat("result", "Lean proved about {f:handshakes_big#value/handshakes_big#people|pct0} of it.", facts=["handshakes_big#value", "handshakes_big#people"]))
    rep = tree.episode("e05", s, "", plain_scene("e05", "result")).lint("e05", book)
    assert errors(rep, "native")


def test_scene_ratio_call_is_not_a_hand_typed_number(tree, book):
    sc = scene("e02", method("a", "self.add(theme.text(self.ratio('handshakes_ten#value', 'handshakes_ten#people', 'pct'), 'body'))"))
    rep = tree.episode("e02", script("e02", beat("a", "Fine.", facts=RATIO_FACTS)), "", sc).lint("e02", book)
    assert rep.ok, rep.errors


# --- an episode without a registry file ---------------------------------------------------------------------


def test_missing_registry_is_one_hint(tmp_path, book):
    t = Tree(tmp_path)
    (tmp_path / "episodes" / "p1").mkdir(parents=True)
    # a script that would give several findings on its own: a hand-typed number word, a missing scene
    (tmp_path / "episodes" / "p1" / "script.toml").write_text(script("p1", beat("a", "Eight of them, and ×.", facts=["nothing_here"])))
    rep = t.lint("p1", book)
    assert len(rep.findings) == 1
    f = rep.findings[0]
    assert (f.rule, f.severity, f.where) == ("registry", "error", "registry/p1.toml")
    assert 'id = "p1"' in f.message and "registry/README.md" in f.message and "\n" not in f.message


def test_missing_registry_hint_then_a_minimal_registry_lints(tmp_path, book):
    t = Tree(tmp_path)
    t.episode("p1", script("p1", beat("a", "Fine.")), "", plain_scene("p1", "a"))
    (tmp_path / "registry" / "p1.toml").unlink()
    assert len(t.lint("p1", book).findings) == 1
    (tmp_path / "registry" / "p1.toml").write_text('[episode]\nid = "p1"\n')
    rep = t.lint("p1", book)
    assert rep.ok and not rep.findings


def test_cli_prints_the_registry_hint(capsys, monkeypatch, book, tmp_path):
    monkeypatch.setattr("leanvid.facts.book", lambda mode=None: book)
    Tree(tmp_path)
    (tmp_path / "episodes" / "p1").mkdir(parents=True)
    (tmp_path / "episodes" / "p1" / "script.toml").write_text(script("p1", beat("a", "Fine.")))
    assert cli.main(["lint", "p1", "--root", str(tmp_path)]) == 1
    out = capsys.readouterr().out.splitlines()
    assert len(out) == 3 and "no registry for episode 'p1'" in out[1] and out[2].strip().endswith("FAIL")


def test_a_missing_script_is_still_a_script_error(tree, book):
    rep = tree.lint("e07", book)
    assert [f.rule for f in rep.errors] == ["script"]
