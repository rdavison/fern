"""`FactorStrip`: rows of factors multiplied out to a total, every number a fact.

    strip = FactorStrip([
        StripRow("first way", [(a, "factorial"), (b, "digits")], (total, "digits")),
        StripRow("second way", [(c, "digits"), (d, "digits")], (other, "digits")),
    ])
    self.play(strip.reveal(0))

Each factor is a fact and a style (`script.STYLES`). In the `factorial` style the factor stands for
`n!` of its fact's value, otherwise for the value itself. The strip multiplies the factors' values
and refuses to draw a row whose product is not its total's value: it never shows a total it worked
out itself, so every drawn equation is one the facts make true.

Built on `LabelledRows`: labels right-aligned in one column, the products after them.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import factorial, prod
from typing import Sequence

from manim import RIGHT, AnimationGroup, FadeIn, Mobject, VGroup

from leanvid import notation, theme
from leanvid.facts import Fact, NotAFact
from leanvid.layout import LabelledRows
from leanvid.script import format_fact

__all__ = ["FactorStrip", "StripError", "StripRow"]

SIGN_BUFF = 0.18  # space around × and =, scene units


class StripError(Exception):
    """A row's factors do not multiply to its total."""


@dataclass(frozen=True)
class StripRow:
    label: str
    factors: Sequence[tuple[Fact, str]]
    total: tuple[Fact, str]


def _worth(f: Fact, style: str) -> int:
    if not isinstance(f, Fact):
        raise NotAFact(f"FactorStrip takes Facts, not {type(f).__name__}")
    v = f.value
    if isinstance(v, bool) or not isinstance(v, int):
        raise TypeError(f"{f.ref}: a factor must be an integer fact")
    return factorial(v) if style == "factorial" else v


class FactorStrip(VGroup):
    """Parts per row i: `labels[i]`, `factors[i]` (the factor Texts), `signs[i]` (the × marks),
    `equals[i]`, `totals[i]`."""

    def __init__(
        self,
        rows: Sequence[StripRow],
        *,
        size: str | int = "body",
        color: str = theme.TEXT,
        total_color: str = theme.TEXT,
        label_size: str | int = "small",
    ):
        super().__init__()
        self.factors, self.signs, self.equals, self.totals = [], [], [], []
        contents = []
        for row in rows:
            got = prod(_worth(f, s) for f, s in row.factors)
            want = _worth(*row.total)
            if got != want:
                raise StripError(f"{row.label!r}: the factors do not multiply to {row.total[0].ref}")
            factors = [theme.text(format_fact(f, s), size, color) for f, s in row.factors]
            signs = [theme.text(notation.TIMES, size, theme.MUTED) for _ in factors[1:]]
            eq = theme.text(notation.EQUALS, size, theme.MUTED)
            total = theme.text(format_fact(*row.total), size, total_color)
            parts: list[Mobject] = []
            for i, fm in enumerate(factors):
                if i:
                    parts.append(signs[i - 1])
                parts.append(fm)
            parts += [eq, total]
            line = VGroup(*parts).arrange(RIGHT, buff=SIGN_BUFF)
            self.factors.append(VGroup(*factors))
            self.signs.append(VGroup(*signs))
            self.equals.append(eq)
            self.totals.append(total)
            contents.append(line)
        self.table = LabelledRows([(r.label, c) for r, c in zip(rows, contents)], label_size=label_size)
        self.labels = self.table.labels
        self.add(self.table)

    def reveal(self, i: int, run_time: float = 2.4) -> AnimationGroup:
        """Row `i`: its label, the factors one after the other, then the total."""
        third = run_time / 3  # label and factors share two thirds, the total gets the last
        factors = AnimationGroup(
            *[FadeIn(VGroup(s, f)) for s, f in zip([VGroup(), *self.signs[i]], self.factors[i])],
            lag_ratio=0.5,
            run_time=third * 1.5,
        )
        return AnimationGroup(
            FadeIn(self.labels[i], run_time=third / 2),
            factors,
            FadeIn(VGroup(self.equals[i], self.totals[i]), run_time=third),
            lag_ratio=1,
        )

    def factor_parts(self, i: int) -> list[Mobject]:
        """Row `i`'s factors with the × before each (none before the first), for custom pacing."""
        return [VGroup(s, f) for s, f in zip([VGroup(), *self.signs[i]], self.factors[i])]
