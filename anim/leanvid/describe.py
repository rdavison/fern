"""`leanvid describe <ep>`: the video description, from the script, the registry and the facts.

Layout:

    <title>

    <one idea>                 registry [description] one_idea
    <body>                     registry [description] body

    Named in this episode: …   the episode's term rows, in the order they are named
    Standard names: …          description-only rows (names the video never says)
    Also touches: …            `concepts` of the facts the episode uses, if any

    Where the numbers come from: …   each Lean declaration behind a fact the episode uses, with
                                     whether the kernel checked it (K) or compiled code (N)

`one_idea` and `body` take the same `{f:REF|STYLE}` placeholders as narration, so every number in
the description is a fact. The description is linted with the episode (it is where
`description_only` terms and `[[banned]]` rows marked `description_ok` may appear); `describe`
refuses to print a description the lint rejects.
"""

from __future__ import annotations

import re

from leanvid.facts import FactBook
from leanvid.lint import Project, lint, load_registry
from leanvid.script import format_ref, load, resolve_ref

__all__ = ["DescribeError", "describe"]

_PLACEHOLDER = re.compile(r"\{f:(?P<ref>[^|{}]*)(?:\|(?P<style>[^{}]*))?\}")

TIER_WORDS = {"K": "kernel-checked", "N": "computed by compiled code (native_decide), trusted", "unchecked": "evaluated, not yet kernel-checked (dev)"}


class DescribeError(Exception):
    """The description fails the lint, or a placeholder does not resolve."""


def _fill(book: FactBook, text: str) -> str:
    def sub(m: re.Match) -> str:
        return format_ref(book, m["ref"].strip(), (m["style"] or "").strip())

    return _PLACEHOLDER.sub(sub, text.strip())


def describe(episode: str, project: Project | None = None, *, book: FactBook | None = None, check: bool = True) -> str:
    from leanvid.facts import book as default_book

    project = project or Project()
    book = book if book is not None else default_book()
    if check:
        rep = lint(episode, project, book=book)
        bad = [f for f in rep.errors if "description" in f.where or f.rule in ("script", "registry")]
        if bad:
            raise DescribeError("the description fails the lint:\n" + "\n".join(str(f) for f in bad))
    script = load(project.script(episode), book=book)
    reg = load_registry(project.registry(episode), episode)
    order = {b.id: b.index for b in script.beats}

    parts = [script.title, ""]
    if reg.one_idea.strip():
        parts += [_fill(book, reg.one_idea), ""]
    if reg.body.strip():
        parts += [" ".join(_fill(book, reg.body).split()), ""]

    named = sorted((t for t in reg.terms if not t.description_only), key=lambda t: order.get(t.named_at or "", 0))
    if named:
        parts.append("Named in this episode: " + ", ".join(t.term for t in named) + ".")
    standard = [t.term for t in reg.terms if t.description_only]
    if standard:
        parts.append("Standard names (not said in the video): " + ", ".join(standard) + ".")

    refs = list(dict.fromkeys(r for b in script.beats for r in b.facts))
    facts = [resolve_ref(book, r) for r in refs]
    concepts = list(dict.fromkeys(c for f in facts for c in f.concepts))
    if concepts:
        parts.append("Also touches: " + ", ".join(concepts) + ".")

    decls: dict[str, str] = {}
    for f in facts:
        decls.setdefault(f.decl, f.tier)
    if decls:
        parts += ["", "Where the numbers come from (Lean declarations):"]
        parts += [f"- {d}: {TIER_WORDS.get(t, t)}" for d, t in decls.items()]
    return "\n".join(parts).rstrip() + "\n"
