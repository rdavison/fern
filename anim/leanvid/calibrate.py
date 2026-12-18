"""`leanvid calibrate`: the manager's timed read, which sets `wpm` in `config.toml`.

`calibration.txt` is a neutral passage of about a minute (no numbers, no series vocabulary). The
manager reads it aloud at narration pace, pauses included, and times it. Then

    words per minute = words × 60 / seconds

where `words` is counted the way scripts count narration (`Beat.words`: split on whitespace and
hyphens, so "thirty-four" is two words). `leanvid calibrate` prints the passage, its word count and
these instructions. `leanvid calibrate --wpm N` writes `wpm = N` into `config.toml`, keeping the rest of
the file, and nothing else ever writes it.

After recording, re-render: renders keep the rate they were made at (`cues.json` stores it), and
`leanvid budget` points out a render made at an older rate.
"""

from __future__ import annotations

import datetime
import re
from pathlib import Path

from leanvid import ANIM, CONFIG_PATH, ConfigError, load_config

__all__ = ["CALIBRATION_PATH", "WPM_RANGE", "CalibrateError", "instructions", "record", "words"]

CALIBRATION_PATH = ANIM / "calibration.txt"
WPM_RANGE = (60.0, 300.0)
"""A measured rate outside this range is almost certainly a typo (seconds for minutes, say)."""

_WORD = re.compile(r"[^\s\-–—]+")  # the same split as leanvid.script (Beat.words)
_WPM_LINE = re.compile(r"^wpm\s*=.*$", re.MULTILINE)


class CalibrateError(Exception):
    pass


def passage(path: Path = CALIBRATION_PATH) -> str:
    """The passage: `calibration.txt` without its `#` comment lines."""
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as e:
        raise CalibrateError(f"cannot read {path}: {e}") from e
    return "\n".join(line for line in text.splitlines() if not line.startswith("#")).strip()


def words(text: str) -> int:
    return len(_WORD.findall(text))


def instructions(path: Path = CALIBRATION_PATH, config: Path = CONFIG_PATH) -> str:
    text = passage(path)
    n = words(text)
    current = load_config(config, env={}).wpm
    return "\n".join(
        [
            f"Calibration passage ({path.name}, {n} words):",
            "",
            text,
            "",
            "1. Read it aloud at narration pace, pauses between sentences included, and time it.",
            f"2. words per minute = {n} × 60 / your seconds.",
            "3. Record it: leanvid calibrate --wpm N",
            "",
            f"config.toml says wpm = {current:g} now.",
        ]
    )


def record(wpm: float, config: Path = CONFIG_PATH, today: datetime.date | None = None) -> str:
    """Write `wpm` into `config`, keeping every other line. Returns the new line."""
    lo, hi = WPM_RANGE
    if not lo <= wpm <= hi:
        raise CalibrateError(f"{wpm:g} wpm is outside {lo:g}–{hi:g}; check the arithmetic")
    old = config.read_text(encoding="utf-8")
    if not _WPM_LINE.search(old):
        raise CalibrateError(f"{config}: no `wpm = …` line to replace")
    day = (today or datetime.date.today()).isoformat()
    value = f"{wpm:g}"
    line = f"wpm = {value}  # measured: the manager's timed read of calibration.txt, {day} (leanvid calibrate)"
    new = _WPM_LINE.sub(line, old, count=1)
    config.write_text(new, encoding="utf-8")
    try:
        if load_config(config, env={}).wpm != float(value):
            raise ConfigError("wpm did not round-trip")
    except ConfigError as e:
        config.write_text(old, encoding="utf-8")
        raise CalibrateError(f"{config} was restored: {e}") from e
    return line
