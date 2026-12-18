"""Keyboard tiles, source panels and locally synthesized key sounds."""

from functools import cache
from pathlib import Path
import wave
import textwrap

import numpy as np
from manim import (
    BOLD, DOWN, LEFT, RIGHT, UP, FadeIn, FadeOut, Line, RoundedRectangle,
    Succession, VGroup, config,
)

from leanvid import theme
from leanvid.beat import BeatScene

INK = '#0C1D22'
PAPER = '#F7F3DF'
MINT = '#92E9BA'
BLUE = '#9DCFFF'
HOT = '#FF947B'
GOLD = '#FFDB76'
DIM = '#ACC5BF'
RIM = '#345155'
PANEL = '#152F35'
COLORS = [BLUE, MINT, '#D8B4FA', GOLD, HOT, '#96E4EF', '#F2B8CF', '#C7E590']
REGIONS = (0, 1, 2, 3, 3, 4, 4, 5, 6, 7)


def at(x, y):
    return RIGHT * x + UP * y


def label(s, size, color=PAPER, *, mono=False, bold=False):
    return theme.text(s, size, color, font=theme.MONO if mono else theme.SANS,
                      weight=BOLD if bold else 'NORMAL')


def box(w, h, fill, border=None, r=.17):
    return RoundedRectangle(width=w, height=h, corner_radius=r, fill_color=fill,
                            fill_opacity=1, stroke_width=2 if border else 0,
                            stroke_color=border or fill)


def cap(letter, color=PAPER):
    edge = box(1.28, 1.26, '#060F13').shift(DOWN * .09)
    base = box(1.26, 1.23, color).set_fill(opacity=.64)
    face = box(1.26, 1.13, color).shift(UP * .06)
    glyph = label(letter, 48, INK, bold=True).shift(UP * .07)
    tile = VGroup(edge, base, face, glyph).set_z_index(2)
    glyph.set_z_index(3)
    return tile


class Board(VGroup):
    def __init__(self, fact, *, coloured=True):
        super().__init__()
        self.letters = fact.value.upper()
        self.groups = [VGroup() for _ in COLORS]
        for n, letter in enumerate(self.letters):
            row, col = divmod(n, 10)
            finger = REGIONS[col]
            tile = cap(letter, COLORS[finger] if coloured else PAPER).scale(.56)
            tile.move_to(at((col - 4.5) * .84, 1.05 + (1 - row) * .82))
            self.groups[finger].add(tile)
            self.add(tile)

    def key(self, letter):
        return self[self.letters.index(letter)]

    def tint(self, fingers):
        return [tile[2].animate.set_fill(COLORS[i] if i in fingers else '#60767A')
                for i, group in enumerate(self.groups) for tile in group]


def citation(fact, *, tall=False):
    # Preserve every binder and hypothesis. Only whitespace changes for the frame.
    name = fact.decl.removeprefix('Fern.').removeprefix('Ortholinear.').removeprefix('Solver.')
    source = fact.module.replace('.', '/') + '.lean'
    lines = [line for paragraph in fact.statement.splitlines()
             for line in textwrap.wrap(paragraph.strip(), width=62, break_long_words=False)]
    code = VGroup(*(label(line, 22, PAPER, mono=True) for line in lines)).arrange(DOWN, buff=.11, aligned_edge=LEFT)
    if code.width > 12.2:
        code.scale_to_fit_width(12.2)
    header = label(name, 20, MINT, mono=True, bold=True)
    ref = label(source, 16, DIM, mono=True)
    h = max(1.55, code.height + .96)
    panel = box(13, h, PANEL, RIM)
    header.move_to(at(-6.10, h/2-.33), aligned_edge=LEFT)
    ref.move_to(at(6.10, h/2-.33), aligned_edge=RIGHT)
    code.move_to(at(-6.10, -.24), aligned_edge=LEFT)
    return VGroup(panel, header, ref, code).move_to(at(0, -.12 if tall else -1.62))


class Lesson(BeatScene):
    def setup(self):
        super().setup()
        self.camera.background_color = INK
        self.add(box(config.frame_width, 1.18, '#07151B', r=0).move_to(at(0, -3.42)),
                 Line(at(-6.6, -2.83), at(6.6, -2.83), color=RIM, stroke_width=1.5),
                 label('FERN   /   KEYBOARD THEORY', 15, MINT, mono=True).move_to(at(-5.10, 3.56)))
        self.title = label(self.script.title, 35, bold=True).move_to(at(0, 2.94))
        self.add(self.title)
        self.panel = None

    def click(self, offset=0, note='key'):
        self.add_sound(sound(note), time_offset=offset, gain=-12)

    def heading(self, title):
        new = label(title, 35, bold=True).move_to(at(0, 2.94))
        old, self.title = self.title, new
        return Succession(FadeOut(old, shift=UP * .08), FadeIn(new, shift=UP * .08))

    def cite(self, key, *, tall=False):
        new = citation(self.fact(key), tall=tall)
        old, self.panel = self.panel, new
        if old is None:
            return FadeIn(new, shift=UP * .12)
        return Succession(FadeOut(old), FadeIn(new, shift=UP * .12))


def keys(row):
    return ''.join(chr(row[i].value) for i in range(6)).upper()


@cache
def sound(note):
    path = Path(config.media_dir).resolve() / 'sounds' / f'{note}.wav'
    path.parent.mkdir(parents=True, exist_ok=True)
    rate = 44100
    t = np.arange(rate) / rate
    if note == 'key':
        noise = np.random.default_rng(34).normal(0, .11, len(t))
        signal = (noise + .16 * np.sin(2 * np.pi * 730 * t)) * np.exp(-t * 165)
        signal += .12 * np.sin(2 * np.pi * 249 * t) * np.exp(-t * 47)
    else:
        pitches = (147, 110) if note == 'low' else (392, 494, 587)
        signal = np.zeros_like(t)
        for i, freq in enumerate(pitches):
            u = np.maximum(0, t - i * .095)
            signal += .1 * np.sin(2 * np.pi * freq * u) * np.exp(-u * 6) * (1 - np.exp(-u * 210))
    with wave.open(str(path), 'wb') as out:
        out.setparams((1, 2, rate, 0, 'NONE', ''))
        out.writeframes((signal * 32767).astype('<i2').tobytes())
    return str(path)
