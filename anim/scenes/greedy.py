"""The cheapest mistake. All tile sets and weights come from Fern's export."""

from manim import (
    DOWN, LEFT, RIGHT, UP, ArcBetweenPoints, Create, FadeIn,
    FadeOut, Indicate, LaggedStart, Line, MoveAlongPath, Succession,
    VGroup, smooth, there_and_back,
)

from leanvid import fmt
from leanvid.components.spore import (
    BLUE, DIM, GOLD, HOT, MINT, PANEL, PAPER, RIM, Lesson, at, box, cap, keys, label,
)

LEFT_X, RIGHT_X = -3.0, 3.0
Y = 0.70


def socket(x, name, color):
    panel = box(4.73, 1.75, PANEL, RIM, .26).move_to(at(x, Y))
    tag = label(name, 18, color, mono=True).move_to(at(x, 1.88))
    return VGroup(panel, tag)


class GREEDY(Lesson):
    SCRIPT = 'greedy'

    def beat_deal(self, beat):
        self.trays = VGroup(socket(LEFT_X, 'GROUP WITH Z', BLUE), socket(RIGHT_X, 'REMAINING GROUP', MINT))
        self.play(FadeIn(self.trays), run_time=.5)
        self.rows = self.fact('splits')
        self.tiles = {}
        for i, letter in enumerate(keys(self.rows[0])):
            self.tiles[letter] = cap(letter, GOLD if letter == 'Z' else PAPER).move_to(self.spot(i))
            self.click(.24 + i * .14)
        self.play(LaggedStart(*(FadeIn(tile, shift=DOWN * .8) for tile in self.tiles.values()),
                              lag_ratio=.4), run_time=1.05)
        self.rule = label('Cost of this group   +   cost of the rest', 29, MINT, bold=True).move_to(at(0, -1.39))
        self.play(FadeIn(self.rule, shift=UP * .12), run_time=.48)
        self.play(self.trays[0][1].animate.scale(1.14), rate_func=there_and_back, run_time=1.0)
        self.play(self.trays[1][1].animate.scale(1.14), rate_func=there_and_back, run_time=1.0)

    def spot(self, i):
        side = LEFT_X if i < 3 else RIGHT_X
        return at(side + (i % 3 - 1) * 1.45, Y)

    def press(self, letter):
        key = self.tiles[letter]
        self.click()
        self.play(key.animate.shift(DOWN * .10).scale(.94), run_time=.13)
        self.play(key.animate.shift(UP * .10).scale(1 / .94), run_time=.16)

    def beat_choose(self, beat):
        self.play(self.heading('Who goes with Z?'), FadeOut(self.rule), FadeOut(self.trays),
                  *[self.tiles[k].animate.move_to(at((i - 2.5) * 1.53, .97))
                    for i, k in enumerate(self.tiles)], run_time=.75)
        self.choices = VGroup()
        for i in range(3):
            row = self.rows[i]
            group = label('  '.join(keys(row)[:3]), 28, BLUE, mono=True, bold=True)
            amount = label(fmt.rounded(row[6]), 44, GOLD, bold=True)
            text = VGroup(group, amount).arrange(DOWN, buff=.22)
            self.choices.add(VGroup(box(3.24, 1.87, PANEL, RIM), text).move_to(at((i - 1) * 3.68, -1.16)))
            self.click(.23 + i * .41)
        self.play(LaggedStart(*(FadeIn(c, shift=UP * .22) for c in self.choices), lag_ratio=.75), run_time=1.37)
        self.note = label('LEFT FINGER COST', 16, DIM, mono=True).move_to(at(0, -2.47))
        self.play(FadeIn(self.note), run_time=.34)

    def beat_price(self, beat):
        self.play(self.heading('Which would you choose?'), run_time=.46)
        self.play(self.choices[2][0].animate.set_stroke(GOLD, 3), run_time=.6)
        self.play(self.choices[2][0].animate.set_stroke(RIM, 2),
                  *[c[0].animate.set_stroke(BLUE, 3) for c in self.choices[:2]], run_time=.61)

    def ledger(self, index, caption='TOTAL'):
        row = self.rows[index]
        color = MINT if index == 2 else HOT
        left = label(fmt.rounded(row[6]), 38, BLUE, bold=True).move_to(at(LEFT_X, -.79))
        right = label(fmt.rounded(row[7]), 38, color, bold=True).move_to(at(RIGHT_X, -.79))
        plus = label('+', 30, DIM).move_to(at(0, -.79))
        total = VGroup(label(caption, 19, DIM, mono=True),
                       label(fmt.rounded(row[8]), 43, color, bold=True)).arrange(RIGHT, buff=.32)
        total.move_to(at(0, -1.96))
        return VGroup(left, plus, right, total)

    def beat_catch(self, beat):
        self.play(self.heading('What did we leave behind?'), FadeOut(self.choices), FadeOut(self.note),
                  FadeIn(self.trays), *[self.tiles[k].animate.move_to(self.spot(i))
                                       for i, k in enumerate(keys(self.rows[0]))], run_time=.87)
        self.click()
        self.score = self.ledger(0)
        self.play(FadeIn(self.score[0]), run_time=.4)
        self.play(*[self.tiles[k][2].animate.set_fill(HOT) for k in 'RS'], run_time=.62)
        self.wait(.55)
        self.click(note='low')
        self.play(LaggedStart(*(FadeIn(part, shift=UP * .16) for part in self.score[1:]),
                              lag_ratio=.60), run_time=1.25)

    def beat_pair(self, beat):
        cost = fmt.digits(self.fact('rs_cost', 'digits'))
        self.play(self.heading('R and S alone cost ' + cost), run_time=.62)
        self.press('R')
        self.press('S')
        self.play(Indicate(self.score[2], color=HOT), run_time=1.05)
        self.press('S')
        self.press('R')

    def swap(self, a, b, duration):
        first, second = self.tiles[a], self.tiles[b]
        p, q = first.get_center(), second.get_center()
        # Clear the crossing lanes, keeping both group costs in view.
        tags = [tray[1] for tray in self.trays]
        before = label('BEFORE', 19, DIM, mono=True).next_to(self.score[3][1], LEFT, buff=.32)
        self.play(self.score[3][0].animate.become(before),
                  *(m.animate.set_opacity(.45) for m in (self.score[0], self.score[2])),
                  *(tile.animate.scale(.70) for tile in (first, second)),
                  *(m.animate.set_opacity(0) for m in [*tags, self.score[1]]),
                  self.title.animate.shift(UP * .21), run_time=.18)
        self.click(duration * .86)
        self.play(MoveAlongPath(first, ArcBetweenPoints(p, q, angle=-2.20)),
                  MoveAlongPath(second, ArcBetweenPoints(q, p, angle=-2.20)),
                  run_time=duration, rate_func=smooth)
        self.play(*(tile.animate.scale(1 / .70) for tile in (first, second)),
                  *(m.animate.set_opacity(1) for m in tags),
                  self.title.animate.shift(DOWN * .21), run_time=.18)

    def rescore(self, i):
        new = self.ledger(i)
        self.play(Succession(FadeOut(self.score), FadeIn(new)), run_time=.52)
        self.score = new

    def beat_other(self, beat):
        self.play(self.heading('What if we take V?'), run_time=.5)
        self.swap('B', 'V', 1.2)
        self.rescore(1)
        self.wait(.6)
        self.play(*(self.tiles[k].animate.scale(1.10) for k in 'RS'), rate_func=there_and_back, run_time=.88)
        self.play(Indicate(self.score[3], color=HOT), run_time=.78)

    def beat_switch(self, beat):
        self.play(self.heading('Trade B for R'), run_time=.42)
        self.swap('V', 'B', .64)
        self.rescore(0)
        self.play(*[self.tiles[k][2].animate.set_fill(GOLD) for k in 'BR'], run_time=.54)
        self.swap('B', 'R', 1.31)
        self.play(*[self.tiles[k][2].animate.set_fill(MINT) for k in 'RS'],
                  self.tiles['B'][2].animate.set_fill(PAPER), run_time=.48)

    def beat_win(self, beat):
        self.old_total = self.score[3]
        self.play(self.heading('Pay more here. Save more there.'), FadeOut(self.score[:3]),
                  self.old_total.animate.scale(.78).move_to(at(-3, -1.96)), run_time=.65)
        self.click(note='win')
        new = self.ledger(2, 'AFTER')
        new[3].move_to(at(3, -1.96))
        self.arrow = Line(at(-.93, -1.96), at(.93, -1.96), color=MINT, stroke_width=3).add_tip(tip_length=.18)
        self.play(FadeIn(new), Create(self.arrow), run_time=.8)
        self.score = new
        self.play(Indicate(self.score[0], color=BLUE), run_time=.83)
        self.play(Indicate(self.score[2], color=MINT), run_time=.89)
        self.play(Indicate(self.score[3], color=MINT), run_time=.86)

    def beat_all(self, beat):
        self.final_order = sorted(self.tiles, key=lambda k: self.tiles[k].get_x())
        self.play(self.heading('Every split, counted once'), FadeOut(self.trays), FadeOut(self.score),
                  FadeOut(self.arrow), FadeOut(self.old_total),
                  *[self.tiles[k].animate.scale(.60).move_to(at((i - 2.5) * .91 + (-.35 if i < 3 else .35), 1.53))
                    for i, k in enumerate(self.final_order)], run_time=.82)
        self.entries = VGroup()
        for i, row in enumerate(self.rows):
            x, y = (i // 5 - .5) * 5.80, .45 - (i % 5) * .63
            names = keys(row)
            pair = label(''.join(names[:3]) + '  /  ' + ''.join(names[3:]), 22, DIM, mono=True)
            total = label(fmt.rounded(row[8]), 23, PAPER, mono=True, bold=True)
            pair.move_to(at(x - 1.04, y))
            total.move_to(at(x + 2.17, y), aligned_edge=RIGHT)
            self.entries.add(VGroup(box(5.25, .55, PANEL, r=.10).move_to(at(x, y)), pair, total))
        self.play(LaggedStart(*(FadeIn(ent, shift=RIGHT * .14) for ent in self.entries), lag_ratio=.42),
                  run_time=2.23)
        self.play(self.entries[2][0].animate.set_stroke(MINT, 3),
                  *[m.animate.set_color(MINT) for m in self.entries[2][1:]], run_time=.76)

    def beat_lesson(self, beat):
        self.play(self.heading('Count what you leave behind.'), FadeOut(self.entries),
                  FadeIn(self.trays), *[self.tiles[k].animate.scale(1 / .60).move_to(self.spot(i))
                                       for i, k in enumerate(self.final_order)], run_time=.98)
        self.score = self.ledger(2)
        self.play(LaggedStart(*(FadeIn(m, shift=UP * .14) for m in self.score), lag_ratio=.62), run_time=1.46)
        self.click(note='win')
        self.play(Indicate(self.score[3], color=MINT), run_time=1.1)
