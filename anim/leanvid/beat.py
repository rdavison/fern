"""`BeatScene`: a manim Scene driven by an episode script, one section per beat.

    class E01(BeatScene):
        SCRIPT = "e01"                     # anim/episodes/e01/script.toml (or a path, or a Script)

        def beat_party(self, beat):        # one method per beat id
            n = self.fact("handshakes_ten#value", "digits")
            self.play(FadeIn(self.slots.place("main", BigNumber(n, "digits"))))

For each beat in script order, `construct`:

1. starts a manim section named after the beat (`next_section`), so each beat is its own clip;
2. in dev mode, shows the beat's narration in the reserved `subtitle` band, paced over the
   estimated speech time, and refreshes the DEV/STUB watermark in the `mark` slot;
3. calls `beat_<id>(beat)`;
4. pads with `wait` until the beat has lasted its estimate: words at `config.toml`'s `wpm`, plus
   `hold`. A beat whose animations run longer is not cut; it is logged and its cue says so.

At the end it writes `<Scene>.cues.json` next to the rendered movie (the scene's media folder when
no movie is written): per beat `id`, `kind`, `start`, `end` (seconds from the scene's start),
`estimate` and `overrun`. `leanvid budget` reads it for the length window and the overhead rule.

`self.fact(ref, style)` is how a beat gets a fact to draw. The ref must be in the beat's `facts`
list, and a `digits` style must be declared there (`REF|digits`) and allowed by the digits-once
rule (`script.py`). `self.ratio(num_ref, den_ref, style)` is the same for a share of one fact in
another (`"36.8%"`): it returns the string, both facts must be listed. `self.slots` is the scene's
`SlotManager`.
"""

from __future__ import annotations

import json
import logging
import os
import wave
from pathlib import Path
from typing import ClassVar

from manim import RIGHT, FadeIn, FadeOut, Mobject, Scene, VGroup, config

from leanvid import load_config, script as script_mod, subs, theme
from leanvid.facts import Fact, FactBook, book as default_book
from leanvid.layout import SlotManager
from leanvid.script import Beat, Script, ScriptError

__all__ = ["BeatScene", "Subtitles", "wrap"]

log = logging.getLogger("leanvid.beat")

_MIN_WAIT = 1e-3  # seconds; shorter pads are skipped (below one frame at any frame rate)
_OVERRUN_FRAMES = 1.5  # each play rounds to whole frames, so a beat may end this many frames late
_SUB_LINE_CHARS = 64  # characters per subtitle line, layout constant
_SUB_LINES = 2  # lines per subtitle card, layout constant
_SUB_FADE = 0.2  # seconds to fade the subtitle band out at the end of a beat


def wrap(text: str, width: int = _SUB_LINE_CHARS) -> list[str]:
    """Greedy word wrap to lines of at most `width` characters (a longer word gets its own line)."""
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


class Subtitles(VGroup):
    """The dev subtitle band: the narration in cards of `_SUB_LINES` lines, paced by word count.

    An updater advances the cards with scene time, so it keeps pace during any `play` or `wait`.
    """

    def __init__(self, text: str, speech: float, slots: SlotManager, ends=None):
        super().__init__()
        self.cards = subs.cards(text)
        self.ends = ends or subs.card_ends(self.cards, speech)
        self.box = slots.box("subtitle")
        self.slots = slots
        self.elapsed = 0.0
        self.shown = -1
        self._show(0)
        self.add_updater(Subtitles._tick)

    def _card(self, i: int) -> Mobject:
        t = theme.text(self.cards[i], "subtitle", theme.MUTED, line_spacing=0.8)
        return self.slots.fit(t, self.box)

    def _show(self, i: int) -> None:
        if i == self.shown or i >= len(self.cards):
            return
        self.shown = i
        self.become(VGroup(self._card(i)))

    def _tick(self, dt: float) -> None:
        self.elapsed += dt
        i = next((k for k, end in enumerate(self.ends) if self.elapsed < end), len(self.cards) - 1)
        self._show(i)


def _cue_path(scene: Scene) -> Path:
    name = f"{type(scene).__name__}.cues.json"
    try:
        movie = Path(scene.renderer.file_writer.movie_file_path)
        return movie.with_name(name)
    except (AttributeError, TypeError):
        return Path(config.media_dir) / "cues" / name


class BeatScene(Scene):
    """A Scene that plays a script beat by beat. See the module docstring."""

    SCRIPT: ClassVar[str | Path | Script]
    """Episode id (`"e01"`), a path to a `script.toml`, or an already-parsed `Script`."""

    SUBTITLES: ClassVar[bool | None] = None
    """Show the narration in the subtitle band. None: in dev mode only."""

    BOOK: ClassVar[FactBook | None] = None
    """The facts to draw from. None: `facts.book()` (the configured mode's `data/export.json`)."""

    def setup(self) -> None:
        super().setup()
        theme.register_fonts()
        self.camera.background_color = theme.BG
        self.config = load_config()
        self.book: FactBook = self.BOOK if self.BOOK is not None else default_book()
        src = self.SCRIPT
        self.script: Script = src if isinstance(src, Script) else script_mod.load(src, book=self.book)
        missing = [b.method for b in self.script.beats if not callable(getattr(self, b.method, None))]
        if missing:
            raise ScriptError(f"{type(self).__name__} has no method for beats: {missing}")
        self.slots = SlotManager()
        self.cues: list[dict] = []
        self._beat: Beat | None = None
        self._mark: Mobject | None = None
        self._mark_text = ""
        self._subtitles = self.config.mode == "dev" if self.SUBTITLES is None else self.SUBTITLES

    # --- facts -----------------------------------------------------------------------------------

    @property
    def beat(self) -> Beat:
        if self._beat is None:
            raise ScriptError("no beat is playing")
        return self._beat

    def fact(self, ref: str, style: str | None = None) -> Fact:
        """The fact `ref` for drawing in the current beat, checked against the script.

        `style` is how it will be drawn. `digits` must be declared in the beat's `facts`
        (`REF|digits`) and allowed by the digits-once rule.
        """
        beat = self.beat
        f = script_mod.resolve_ref(self.book, ref)
        if f.ref not in beat.facts:
            raise ScriptError(f"beat {beat.id!r} draws {f.ref!r}, which its `facts` does not list")
        if style is not None:
            script_mod.check_style(f, style)
        if style == "digits":
            if "digits" not in beat.screen_styles.get(f.ref, ()):
                raise ScriptError(f"beat {beat.id!r} draws {f.ref!r} in digits; declare '{f.ref}|digits' in facts")
            if not self.script.digits_allowed(f.ref, beat):
                raise script_mod.DigitsOnceError(f"beat {beat.id!r}: {f.ref!r} in digits after its first mention")
        return f

    def ratio(self, num_ref: str, den_ref: str, style: str = "pct") -> str:
        """`num_ref / den_ref` in a ratio style (`script.RATIO_STYLES`), for drawing in the current beat.

        Both facts must be in the beat's `facts` (a `NUM/DEN|STYLE` entry lists both). The result is a
        string, formatted by `fmt`; draw it with `theme.text`.
        """
        beat = self.beat
        num, den = script_mod.resolve_ratio(self.book, f"{num_ref}/{den_ref}")
        for f in (num, den):
            if f.ref not in beat.facts:
                raise ScriptError(f"beat {beat.id!r} draws {f.ref!r}, which its `facts` does not list")
        return script_mod.format_ratio(num, den, style)

    # --- the beat loop ---------------------------------------------------------------------------

    def _refresh_mark(self) -> None:
        text = " · ".join(self.book.marks())
        if text == self._mark_text:
            return
        if self._mark is not None:
            self.slots.release(self._mark)
            self.remove(self._mark)
            self._mark = None
        self._mark_text = text
        if text:
            self._mark = self.slots.place("mark", theme.text(text, "mark", theme.MUTED), align=RIGHT)
            self.add(self._mark)

    def construct(self) -> None:
        wpm = self.config.wpm
        voice = os.environ.get('LEANVID_VOICE', 'captions')
        for beat in self.script.beats:
            self.next_section(beat.id)
            self._beat = beat
            start = self.renderer.time
            speech = beat.speech(wpm)
            card_times = None
            if voice in ('recording', 'tts'):
                audio = Path('episodes') / self.script.episode / f'{beat.id}.wav'
                with wave.open(str(audio)) as track:
                    speech = track.getnframes() / track.getframerate()
                if not speech:
                    raise ScriptError(f'{audio}: empty narration')
                if voice == 'tts':
                    timing = json.loads(audio.with_suffix('.timing.json').read_text())
                    card_times = timing['ends']
                    if (timing['text'] != beat.text or len(card_times) != len(subs.cards(beat.text))
                            or abs(card_times[-1] - speech) > .001):
                        raise ScriptError(f'{audio}: stale narration. Run narrate.py again.')
                self.add_sound(str(audio.resolve()))
            estimate = speech + beat.hold
            self._refresh_mark()
            band = None
            if self._subtitles and beat.text.strip():
                band = Subtitles(beat.text, speech, self.slots, card_times)
                self.slots.claim("subtitle", band, within=self.slots.box("subtitle"))
                self.add(band)
            getattr(self, beat.method)(beat)
            self._refresh_mark()
            spent = self.renderer.time - start
            tail = _SUB_FADE if band is not None else 0.0
            if estimate - spent - tail > _MIN_WAIT:
                self.wait(estimate - spent - tail)
            if band is not None:
                band.clear_updaters()
                self.slots.release(band)
                self.play(FadeOut(band, run_time=_SUB_FADE))
            end = self.renderer.time
            overrun = max(0.0, (end - start) - estimate)
            if overrun > _OVERRUN_FRAMES / config.frame_rate:
                log.warning("beat %s: animations ran %.2fs over the %.2fs estimate", beat.id, overrun, estimate)
            self.cues.append(
                {
                    "id": beat.id,
                    "kind": beat.kind,
                    "start": round(start, 3),  # milliseconds are enough for a cue
                    "end": round(end, 3),
                    "estimate": round(estimate, 3),
                    "speech": round(speech, 3),
                    "card_ends": card_times,
                    "overrun": round(overrun, 3),
                }
            )
        self._beat = None
        self.write_cues()

    def write_cues(self) -> Path:
        path = _cue_path(self)
        path.parent.mkdir(parents=True, exist_ok=True)
        doc = {
            "scene": type(self).__name__,
            "episode": self.script.episode,
            "mode": self.config.mode,
            "wpm": self.config.wpm,
            "voice": os.environ.get('LEANVID_VOICE', 'captions'),
            "beats": self.cues,
        }
        path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        log.info("cues written to %s", path)
        return path

    # --- helpers for beats -----------------------------------------------------------------------

    def show(self, slot: str, mob: Mobject, *, run_time: float = 0.6, **place) -> Mobject:
        """Place `mob` in `slot` and fade it in."""
        self.slots.place(slot, mob, **place)
        self.play(FadeIn(mob, run_time=run_time))
        return mob

    def clear_slot(self, *slots: str, run_time: float = 0.5) -> None:
        """Fade out and release everything in the given slots."""
        mobs = [m for s in slots for m in self.slots.release_slot(s)]
        if mobs:
            self.play(*[FadeOut(m) for m in mobs], run_time=run_time)

