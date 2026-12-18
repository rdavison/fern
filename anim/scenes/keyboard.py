"""From a physical reach to a score on finger groups."""

from manim import (
    DOWN, LEFT, RIGHT, UP, Circumscribe, FadeIn, FadeOut, LaggedStart,
    Line, Succession, VGroup, there_and_back,
)

from leanvid import fmt
from leanvid.components.spore import (
    BLUE, COLORS, DIM, GOLD, HOT, MINT, PAPER, Board, Lesson, at, keys, label,
)


class KEYBOARD(Lesson):
    SCRIPT = 'keyboard'

    def tap(self, letter, target):
        tile = self.board.key(letter)
        self.click()
        self.play(tile.animate.shift(DOWN * .11), target.animate.set_color(GOLD), run_time=.18)
        self.play(tile.animate.shift(UP * .11), run_time=.22)

    def beat_start(self, beat):
        self.board = Board(self.fact('board'), coloured=False)
        self.add(self.board)
        self.word = label('art', 58, mono=True, bold=True).move_to(at(0, -1.05))
        self.play(FadeIn(self.word, shift=UP * .16), run_time=.55)
        self.wait(.65)
        for letter, glyph in zip('ART', self.word):
            self.tap(letter, glyph)
        self.play(self.board.key('R')[2].animate.set_fill(GOLD),
                  self.board.key('T')[2].animate.set_fill(GOLD), run_time=.48)
        self.reach = label('R to T   /   left index finger', 26, GOLD, bold=True).move_to(at(0, -2.10))
        self.play(FadeIn(self.reach), run_time=.55)
        self.wait(.65)
        for k in 'RT':
            self.play(self.board.key(k).animate.scale(1.11), rate_func=there_and_back, run_time=.60)
        self.play(Circumscribe(VGroup(self.board.key('R'), self.board.key('T')), color=GOLD), run_time=1.35)

    def beat_layout(self, beat):
        self.play(FadeOut(self.word), FadeOut(self.reach), self.heading('A layout assigns keys to positions'),
                  self.cite('grid'), run_time=.85)
        for row in range(3):
            self.play(Circumscribe(self.board[row*10:row*10+10], color=BLUE), run_time=.84)
        self.play(self.cite('distinct'), run_time=.70)
        self.play(LaggedStart(*(tile.animate(rate_func=there_and_back).shift(UP*.09)
                               for tile in self.board), lag_ratio=.15), run_time=1.65)

    def beat_hands(self, beat):
        self.play(self.heading('Which finger types each key?'), self.cite('fingers'), run_time=.82)
        self.play(LaggedStart(*self.board.tint(range(8)), lag_ratio=.12), run_time=1.86)
        self.left = label('LEFT', 17, BLUE, mono=True).move_to(at(-5.2, 1.07))
        self.right = label('RIGHT', 17, HOT, mono=True).move_to(at(5.2, 1.07))
        self.play(FadeIn(self.left), FadeIn(self.right), run_time=.5)
        for i in (3, 4):
            self.play(Circumscribe(self.board.groups[i], color=COLORS[i]), run_time=1.28)

    def beat_reach(self, beat):
        self.play(self.heading('A finger group can span columns'), self.cite('regions'),
                  FadeOut(self.left), FadeOut(self.right), *self.board.tint([1]), run_time=.79)
        ring = label('RING', 19, MINT, mono=True).move_to(at(-5.21, 1.06))
        index = label('INDEX', 19, GOLD, mono=True).move_to(at(-5.21, 1.06))
        self.play(FadeIn(ring), Circumscribe(self.board.groups[1], color=MINT), run_time=1.52)
        self.play(Succession(FadeOut(ring), FadeIn(index)), *self.board.tint([3]), run_time=.80)
        self.play(Circumscribe(self.board.groups[3], color=GOLD), run_time=1.57)
        self.play(FadeOut(index), *self.board.tint([0, 1, 2, 3]), run_time=.6)
        self.play(*self.board.tint(range(8)), run_time=.55)

    def beat_pair(self, beat):
        self.play(self.heading('Which pairs count?'), self.cite('pair'), run_time=.8)
        example = None
        for pair, result, color in [('RT', 'Same finger', GOLD), ('AR', 'Different fingers', BLUE), ('RR', 'Same key', DIM)]:
            shown = VGroup(label(pair, 36, color, mono=True, bold=True), label(result, 19, PAPER)).arrange(DOWN, buff=.20)
            shown.move_to(at(4.25, 1.04))
            kwargs = [self.board.animate.shift(LEFT * 1.8)] if example is None else [FadeOut(example)]
            self.play(*kwargs, FadeIn(shown), run_time=.47)
            for letter, glyph in zip(pair, shown[0]):
                self.tap(letter, glyph)
            self.wait(.78)
            example = shown
        self.play(FadeOut(example), self.board.animate.shift(RIGHT * 1.8), run_time=.62)

    def beat_possible(self, beat):
        self.play(self.heading('The number of possible pairs never changes'), self.cite('possible'), run_time=.8)
        for i in (1, 3):
            group = self.board.groups[i]
            rays = VGroup(*(Line(group[0].get_center(), t.get_center(), color=COLORS[i], stroke_width=5)
                            for t in group[1:]))
            self.play(*self.board.tint([i]), run_time=.44)
            self.play(LaggedStart(*(FadeIn(ray) for ray in rays), lag_ratio=.36), run_time=.65)
            self.play(*(t.animate.scale(.78) for t in group), rate_func=there_and_back, run_time=1.06)
            self.play(FadeOut(rays), run_time=.36)
        self.play(*self.board.tint(range(8)), run_time=.5)

    def beat_weight(self, beat):
        self.play(self.heading('The text gives each pair a weight'), self.cite('frequency'),
                  self.board.animate.scale(.82).shift(LEFT * 2.58), run_time=.9)
        cost = fmt.digits(self.fact('rt_cost', 'digits'))
        self.count = VGroup(label('RT  +  TR', 24, GOLD, mono=True), label(cost, 43, PAPER, bold=True),
                            label('monkeyracer  /  mr.tsv', 16, DIM, mono=True)).arrange(DOWN, buff=.18).move_to(at(3.72, 1.03))
        self.play(FadeIn(self.count[0]), run_time=.5)
        for k, pos in zip('RTTR', (0, 1, 3, 4)):
            self.tap(k, self.count[0][pos])
        self.play(FadeIn(self.count[1:]), run_time=.7)
        self.play(Circumscribe(self.count[1], color=GOLD), run_time=1.30)

    def beat_baseline(self, beat):
        total = fmt.digits(self.fact('baseline', 'digits'))
        self.total = VGroup(label('QWERTY', 23, BLUE, mono=True), label(total, 43, PAPER, bold=True),
                            label('same-finger jumps', 19, DIM)).arrange(DOWN, buff=.18).move_to(at(3.72, 1.03))
        self.play(self.heading('How low can the total go?'), FadeOut(self.count), run_time=.70)
        for i, group in enumerate(self.board.groups):
            self.play(Circumscribe(group, color=COLORS[i]), run_time=.45)
        self.click(note='low')
        self.play(FadeIn(self.total, shift=UP * .15), run_time=.8)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.4)

    def beat_reorder(self, beat):
        self.play(self.heading('Which moves change nothing?'), self.cite('equivalent'),
                  *self.board.tint([3]), run_time=.77)
        r, g = self.board.key('R'), self.board.key('G')
        for _ in range(2):
            self.click(.85)
            self.play(r.animate(path_arc=1.7).move_to(g), g.animate(path_arc=1.7).move_to(r), run_time=1.02)
            self.play(Circumscribe(self.board.groups[3], color=GOLD), run_time=1.0)
        self.play(Circumscribe(self.total[1], color=BLUE), *self.board.tint(range(8)), run_time=1.25)

    def beat_pieces(self, beat):
        self.play(self.heading('A layout becomes a set of groups'), self.cite('pieces'), FadeOut(self.total),
                  self.board.animate.shift(RIGHT*2.58), run_time=.94)
        self.play(LaggedStart(*(group.animate.shift(RIGHT * ((i - 3.5)*.57))
                                for i, group in enumerate(self.board.groups)), lag_ratio=.06), run_time=1.85)
        self.play(Circumscribe(self.board.groups[3], color=GOLD), run_time=1.15)
        self.play(Circumscribe(self.board.groups[4], color=HOT), run_time=1.15)
        self.play(*[group.animate.shift(LEFT * ((i - 3.5)*.57)) for i, group in enumerate(self.board.groups)], run_time=1.16)

    def beat_sum(self, beat):
        self.play(self.heading('Add up the costs inside each group'), self.cite('group_cost'), run_time=.81)
        self.play(*[group.animate.shift(RIGHT * ((i - 3.5)*.57)) for i, group in enumerate(self.board.groups)], run_time=1.12)
        self.pluses = VGroup(*(label('+', 27, DIM).move_to((a.get_right()+b.get_left())/2)
                              for a,b in zip(self.board.groups, self.board.groups[1:])))
        self.play(LaggedStart(*(FadeIn(p, shift=UP*.1) for p in self.pluses), lag_ratio=.56), run_time=2.12)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.53)

    def beat_zoom(self, beat):
        puzzle = Board(self.fact('winner'))
        remaining = keys(self.fact('splits')[0])
        for k in remaining:
            tile = puzzle.key(k)
            tile[0].set_opacity(0)
            tile[1].set_opacity(0)
            tile[2].set_fill(opacity=0).set_stroke(GOLD, width=2)
            tile[3].set_opacity(0)
        targets = [self.board.key(k) for k in remaining]
        self.play(self.heading('Consider a nearly finished layout'), FadeOut(self.panel), FadeOut(self.pluses),
                  *(FadeOut(t) for t in self.board if t not in targets), run_time=.75)
        self.play(*(t.animate.move_to(at((i - 2.5)*1.17, -1.45)).scale(1.3) for i,t in enumerate(targets)), run_time=1.2)
        self.play(*(t[2].animate.set_fill(PAPER) for t in targets), FadeIn(puzzle), run_time=.84)
        self.click()
        for group in (1, 7):
            self.play(Circumscribe(puzzle.groups[group], color=GOLD), run_time=.85)
        self.play(FadeOut(puzzle), *(t.animate.shift(UP * 1.75) for t in targets), run_time=.85)
