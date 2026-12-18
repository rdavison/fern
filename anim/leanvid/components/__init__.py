"""Shared components, one per file, data-driven: every count they draw is `len(FactList)` or a fact.

Each takes Facts (never ints), formats them with `leanvid.fmt` (through `script.format_fact`), and
refuses to draw a picture its facts contradict. Add your project's own components here, one file
each, in the same style.
"""

from leanvid.components.big_number import BigNumber
from leanvid.components.caption import Caption
from leanvid.components.dot_strip import DotStrip, StripError
from leanvid.components.factor_strip import FactorStrip, StripRow
from leanvid.components.lean_card import CardError, LeanCard, statement_text
from leanvid.components.number_ladder import NumberLadder
from leanvid.components.open_bracket import BracketError, OpenBracket
from leanvid.components.theorem_card import TheoremCard

__all__ = [
    "BigNumber",
    "BracketError",
    "Caption",
    "CardError",
    "DotStrip",
    "FactorStrip",
    "LeanCard",
    "NumberLadder",
    "OpenBracket",
    "StripError",
    "StripRow",
    "TheoremCard",
    "statement_text",
]
