"""From the triple recurrence to a whole-board witness and lower bound."""

from manim import (
    DOWN, LEFT, RIGHT, UP, Circumscribe, Create, FadeIn, FadeOut,
    LaggedStart, Line, Succession, VGroup,
)

from leanvid import fmt
from leanvid.components.spore import (
    BLUE, COLORS, DIM, GOLD, HOT, MINT, PANEL, PAPER, RIM, Board, Lesson, at, box, cap, label,
)


def tag(text, color=MINT):
    return label(text, 25, color, bold=True)


def trio(color):
    return VGroup(*(box(.66, .66, color, r=.10) for _ in range(3))).arrange(RIGHT, buff=.08)


class OPTIMUM(Lesson):
    SCRIPT = 'optimum'

    def beat_replace(self, beat):
        self.fixed = trio(GOLD).move_to(at(-3.9, 1.3))
        self.a = trio(BLUE).move_to(at(.2, 1.3))
        self.b = trio(MINT).move_to(at(3.5, 1.3))
        self.names = VGroup(tag('Keep this triple', GOLD).move_to(at(-3.9, .38)),
                            tag('Same remaining keys', DIM).move_to(at(1.85, .38)))
        self.play(FadeIn(self.fixed), FadeIn(self.a), FadeIn(self.b), FadeIn(self.names),
                  self.cite('group_cost'), run_time=.9)
        self.play(Circumscribe(self.fixed, color=GOLD), run_time=1.35)
        self.wait(.7)
        u, v = self.a[-1], self.b[0]
        self.click(.94)
        self.play(u.animate(path_arc=2.3).move_to(v), v.animate(path_arc=2.3).move_to(u), run_time=1.25)
        self.better = tag('Cheaper rest  →  cheaper total').move_to(at(1.85, .38))
        self.play(Succession(FadeOut(self.names[1]), FadeIn(self.better)), run_time=.8)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.64)

    def beat_step(self, beat):
        self.play(self.heading('Which triple contains the highest key?'),
                  FadeOut(self.fixed), FadeOut(self.a), FadeOut(self.b), FadeOut(self.names[0]),
                  FadeOut(self.better), self.cite('step', tall=True), run_time=.85)
        self.guide = tag('Nonempty set  /  no keys left over after grouping', GOLD).move_to(at(0, 2.14))
        self.play(FadeIn(self.guide), run_time=.5)
        self.play(Circumscribe(self.panel[3][:2], color=GOLD), run_time=1.56)
        self.explain = tag('Try each pair of partners. Keep the smallest total.').move_to(at(0, -2.48))
        self.play(FadeIn(self.explain), run_time=.7)
        self.play(Circumscribe(self.panel[3][-2:], color=MINT, buff=.06), run_time=1.8)

    def beat_reuse(self, beat):
        self.play(self.heading('Same keys left? Reuse the answer.'), FadeOut(self.guide),
                  FadeOut(self.explain), self.cite('triple_min'), run_time=.85)
        self.eq = VGroup(tag('Triple cost', GOLD), tag('+', DIM), tag('Best finish', MINT),
                         tag('=', DIM), tag('Candidate total', PAPER)).arrange(RIGHT, buff=.36).move_to(at(0, 1.87))
        self.play(LaggedStart(*(FadeIn(t, shift=UP*.1) for t in self.eq), lag_ratio=.58), run_time=1.75)
        self.leftovers = VGroup(*(cap(k).scale(.52) for k in 'ZXRVSB')).arrange(RIGHT, buff=.09)
        self.result = tag('Saved minimum', MINT)
        self.memo = VGroup(self.leftovers, tag('→', DIM), self.result).arrange(RIGHT, buff=.4).move_to(at(0, .60))
        self.play(FadeIn(self.memo), run_time=.7)
        self.play(Circumscribe(self.leftovers, color=MINT), run_time=1.36)
        self.play(self.leftovers[0].animate(path_arc=1.4).move_to(self.leftovers[2]),
                  self.leftovers[2].animate(path_arc=1.4).move_to(self.leftovers[0]), run_time=.93)
        self.click(note='win')
        self.play(Circumscribe(self.result, color=MINT), run_time=1.5)

    def beat_index(self, beat):
        self.board = Board(self.fact('winner'))
        self.play(self.heading('Where do the index fingers fit?'), FadeOut(self.eq), FadeOut(self.memo),
                  self.cite('remaining'), FadeIn(self.board), run_time=.99)
        self.play(*self.board.tint([3, 4]), run_time=.75)
        self.play(Circumscribe(VGroup(*self.board.groups[3:5]), color=GOLD), run_time=1.5)
        self.play(*self.board.tint([0, 1, 2, 5, 6, 7]), run_time=.83)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.55)

    def beat_split(self, beat):
        self.play(self.heading('Find the cheapest index split'), self.cite('index_split'),
                  *self.board.tint([3, 4]), run_time=.82)
        a,b = self.board.groups[3][1], self.board.groups[4][0]
        for _ in range(2):
            self.click(.7)
            self.play(a.animate(path_arc=2.2).move_to(b), b.animate(path_arc=2.2).move_to(a), run_time=1.1)
            self.wait(.42)
        self.play(Circumscribe(self.panel[3][-2:], color=BLUE), run_time=1.3)
        self.play(*self.board.tint(range(8)), run_time=.64)

    def beat_full(self, beat):
        self.play(self.heading('Every layout enters the comparison'), self.cite('layouts'), run_time=.8)
        self.play(*[group.animate.shift(RIGHT * ((i - 3.5)*.5)) for i,group in enumerate(self.board.groups)], run_time=1.34)
        self.play(LaggedStart(*(Circumscribe(group, color=COLORS[i]) for i, group in enumerate(self.board.groups)),
                              lag_ratio=.38), run_time=2.48)
        self.play(*[group.animate.shift(LEFT * ((i - 3.5)*.5)) for i,group in enumerate(self.board.groups)], run_time=1.14)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.45)

    def beat_fast(self, beat):
        self.play(self.heading('Does the program compute that minimum?'), FadeOut(self.board),
                  self.cite('refine', tall=True), run_time=.87)
        self.flow = VGroup(tag('Fast solver', BLUE), tag('=', PAPER), tag('Reference minimum', MINT)).arrange(RIGHT, buff=.5).move_to(at(0,1.62))
        self.play(FadeIn(self.flow[0]), FadeIn(self.flow[2]), run_time=.66)
        self.condition = tag('Condition: the total fits the weight table', GOLD).move_to(at(0, -1.93))
        self.play(FadeIn(self.condition), run_time=.66)
        self.play(Circumscribe(self.panel[3][0], color=GOLD), run_time=1.58)
        self.click()
        self.play(FadeIn(self.flow[1]), run_time=.65)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.62)

    def beat_least(self, beat):
        self.play(self.heading('What does IsLeast promise?'), self.cite('returned', tall=True),
                  FadeOut(self.condition), FadeOut(self.flow), run_time=.85)
        self.hyp = tag('If the solver returns k …', GOLD).move_to(at(0, 1.66))
        self.play(FadeIn(self.hyp), run_time=.50)
        self.play(Circumscribe(self.panel[3][0], color=GOLD), run_time=1.38)
        self.promises = VGroup(tag('A layout reaches k', BLUE), tag('No layout beats k', MINT)).arrange(RIGHT, buff=1.16).move_to(at(0,-1.94))
        self.play(FadeIn(self.promises[0], shift=UP*.15), run_time=.7)
        self.wait(.8)
        self.play(FadeIn(self.promises[1], shift=UP*.15), run_time=.7)
        self.play(Circumscribe(self.panel[3][-1], color=MINT), run_time=1.5)

    def beat_witness(self, beat):
        self.score = fmt.digits(self.fact('witness#score', 'digits'))
        self.play(self.heading('A layout reaches ' + self.score), self.cite('witness'),
                  FadeOut(self.promises), FadeOut(self.hyp), run_time=.85)
        self.play(LaggedStart(*(FadeIn(g, shift=DOWN*.2) for g in self.board.groups),lag_ratio=.15), run_time=1.44)
        self.play(Circumscribe(self.panel[3], color=BLUE), run_time=1.52)
        self.play(LaggedStart(*(Circumscribe(g, color=COLORS[i]) for i,g in enumerate(self.board.groups)),
                              lag_ratio=.36), run_time=2.47)

    def beat_native(self, beat):
        self.play(self.heading('Can any layout beat it?'), FadeOut(self.board),
                  self.cite('returned', tall=True), run_time=.8)
        self.run = VGroup(label('FernResults.lean  /  mr_solve', 19, GOLD, mono=True),
                          tag('Recorded native result:  k = ' + self.score, GOLD)).arrange(DOWN,buff=.17).move_to(at(0, 1.78))
        self.play(FadeIn(self.run), run_time=.7)
        self.play(Circumscribe(self.run, color=GOLD), run_time=1.4)
        self.wait(.64)
        self.play(Circumscribe(self.panel[3], color=MINT), run_time=1.7)
        self.bound = VGroup(tag('No layout scores below ' + self.score),
                            label('FernResults.lean  /  mr_optimal', 18, DIM, mono=True)).arrange(DOWN,buff=.17).move_to(at(0,-1.93))
        self.play(FadeIn(self.bound, shift=UP*.16), run_time=.83)

    def beat_end(self, beat):
        self.play(self.heading('An optimal layout for monkeyracer'), FadeOut(self.run), FadeOut(self.bound),
                  FadeOut(self.panel), FadeIn(self.board), run_time=.9)
        for k in 'ART':
            self.click()
            self.play(Circumscribe(self.board.key(k), color=GOLD, buff=.04), run_time=.56)
        before = VGroup(label('QWERTY', 20, DIM, mono=True), label(fmt.rounded(self.fact('baseline')), 42, PAPER, bold=True)).arrange(DOWN, buff=.19).move_to(at(-3,-1.23))
        after = VGroup(label('MINIMUM', 20, MINT, mono=True), label(self.score, 42, MINT, bold=True)).arrange(DOWN, buff=.19).move_to(at(3,-1.23))
        self.play(FadeIn(before), run_time=.56)
        self.click(note='win')
        self.play(Create(Line(at(-1,-1.35),at(1,-1.35),color=MINT).add_tip(tip_length=.16)), FadeIn(after), run_time=.8)
        self.play(FadeIn(label('Same-finger bigrams   /   data/mr.tsv', 19, DIM, mono=True).move_to(at(0,-2.36))), run_time=.63)
        self.play(Circumscribe(self.board.key('R'), color=GOLD), Circumscribe(self.board.key('T'), color=GOLD), run_time=1.8)
