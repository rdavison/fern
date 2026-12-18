"""`leanvid subs <ep>`: an SRT subtitle file from the script and a render's cues.

Each beat's narration (placeholders resolved, as it will be spoken) starts at the beat's cue `start`
and runs for its recorded speech time (words / wpm for older cues). It is cut into
cards exactly as the dev subtitle band cuts it (`leanvid.beat.Subtitles`): greedy wrap at
`LINE_CHARS` characters, `LINES` lines per card, each card on screen for a share of the speech time
proportional to its words. Silent beats get no cue. Holds stay silent, so the last card of a beat
ends when its speech does.

Default output: `<Scene>.srt` next to the cues file (and the movie).
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from leanvid.budget import BudgetError, find_cues, read_cues
from leanvid.lint import Project
from leanvid.script import Script, load

__all__ = ["LINES", "LINE_CHARS", "Cue", "build", "cards", "render_srt", "subs", "timestamp", "wrap"]

LINE_CHARS = 64  # must match leanvid.beat._SUB_LINE_CHARS (tests check it)
LINES = 2  # must match leanvid.beat._SUB_LINES


def wrap(text: str, width: int = LINE_CHARS) -> list[str]:
    """Greedy word wrap; the same algorithm as `leanvid.beat.wrap` (which imports manim)."""
    lines: list[str] = []
    cur = ""
    for word in text.split():
        if cur and len(cur) + 1 + len(word) > width:
            lines.append(cur)
            cur = word
        else:
            cur = f"{cur} {word}" if cur else word
    if cur:
        lines.append(cur)
    return lines


def cards(text: str) -> list[str]:
    """Prefer sentence boundaries over a final card containing a few words."""
    lines = wrap(text)
    if LINES < len(lines) <= 2 * LINES:
        words = text.split()
        breaks = sorted(range(1, len(words)), key=lambda i: (
            not words[i-1].endswith(('.', '?', '!')), abs(2*i - len(words))))
        for i in breaks:
            if min(i, len(words)-i) < len(words) / 4:
                continue
            halves = [wrap(' '.join(part)) for part in (words[:i], words[i:])]
            if all(len(part) <= LINES for part in halves):
                return ['\n'.join(part) for part in halves]
    return ["\n".join(lines[i : i + LINES]) for i in range(0, len(lines), LINES)]


@dataclass(frozen=True)
class Cue:
    start: float
    end: float
    text: str


def timestamp(seconds: float) -> str:
    ms = max(0, round(seconds * 1000))
    h, ms = divmod(ms, 3_600_000)
    m, ms = divmod(ms, 60_000)
    s, ms = divmod(ms, 1000)
    return f"{h:02d}:{m:02d}:{s:02d},{ms:03d}"


def card_ends(parts: list[str], speech: float) -> list[float]:
    words = [max(1, len(c.split())) for c in parts]
    total = sum(words)
    ends = []
    count = 0
    for w in words:
        count += w
        ends.append(speech * count / total)
    return ends


def build(script: Script, cues: dict) -> list[Cue]:
    by_id = {c["id"]: c for c in cues["beats"]}
    wpm = float(cues.get("wpm") or 0)
    if wpm <= 0:
        raise BudgetError("cues carry no `wpm`; re-render with the current BeatScene")
    out: list[Cue] = []
    for b in script.beats:
        if not b.text.strip():
            continue
        if b.id not in by_id:
            raise BudgetError(f"no cue for beat {b.id!r} (stale render?)")
        start = float(by_id[b.id]["start"])
        speech = by_id[b.id]['speech'] if 'speech' in by_id[b.id] else b.speech(wpm)
        cs = cards(b.text)
        ends = by_id[b.id].get('card_ends') or card_ends(cs, speech)
        t = start
        for c, offset in zip(cs, ends, strict=True):
            end = start + offset
            out.append(Cue(t, end, c))
            t = end
    return out


def render_srt(cues: list[Cue]) -> str:
    blocks = [f"{i}\n{timestamp(c.start)} --> {timestamp(c.end)}\n{c.text}\n" for i, c in enumerate(cues, 1)]
    return "\n".join(blocks)


def subs(episode: str, project: Project | None = None, *, cues: Path | None = None, out: Path | None = None) -> Path:
    """Write the SRT and return its path."""
    project = project or Project()
    script = load(project.script(episode))
    path = Path(cues) if cues is not None else find_cues(episode, project)
    doc = read_cues(path)
    srt = render_srt(build(script, doc))
    target = Path(out) if out is not None else path.with_name(path.name.removesuffix(".cues.json") + ".srt")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(srt, encoding="utf-8")
    return target
