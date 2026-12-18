"""Screen regions and the rule that nothing overlaps by accident.

The frame (14.2 × 8 units) is split into fixed bands, top to bottom:

    mark      top-right corner: the DEV / STUB watermark (dev only)
    title     one line
    main      the picture
    caption   one line of on-screen words (the qualifier lives here or inside a label)
    subtitle  reserved in both modes, filled only in dev (the narration text)

`SlotManager` owns them. `place(slot, mob)` shrinks `mob` to fit its slot (never enlarges it),
positions it, and refuses (`LayoutError`) if its box would cross the slot's edge or overlap any
other placed item. Something drawn on top of an item on purpose (arrows over a grid) says so with
`over=item`. `release(mob)` frees the space; `swap(old, new)` gives the sequenced animation that
removes the old item before the new one appears, so two captions never share frames (pilot H9).

`LabelledRows` is a table without lines: a right-aligned label column, then each row's content.
`FactorStrip` is built on it.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Sequence

from manim import DOWN, LEFT, RIGHT, UP, Animation, AnimationGroup, FadeIn, FadeOut, Mobject, VGroup

from leanvid import theme

__all__ = ["SLOTS", "Box", "LabelledRows", "LayoutError", "SlotManager", "box_of"]

_EPS = 1e-6  # tolerance for touching edges, scene units


class LayoutError(Exception):
    """A placement would leave its slot or overlap another item."""


@dataclass(frozen=True)
class Box:
    """An axis-aligned rectangle in scene units."""

    x0: float
    x1: float
    y0: float
    y1: float

    @property
    def width(self) -> float:
        return self.x1 - self.x0

    @property
    def height(self) -> float:
        return self.y1 - self.y0

    @property
    def centre(self) -> tuple[float, float]:
        return ((self.x0 + self.x1) / 2, (self.y0 + self.y1) / 2)  # midpoint

    def contains(self, other: Box) -> bool:
        return (
            other.x0 >= self.x0 - _EPS
            and other.x1 <= self.x1 + _EPS
            and other.y0 >= self.y0 - _EPS
            and other.y1 <= self.y1 + _EPS
        )

    def overlaps(self, other: Box) -> bool:
        """True when the interiors intersect (touching edges do not count)."""
        return (
            self.x0 < other.x1 - _EPS
            and other.x0 < self.x1 - _EPS
            and self.y0 < other.y1 - _EPS
            and other.y0 < self.y1 - _EPS
        )


def box_of(mob: Mobject) -> Box:
    """The bounding box of `mob` (with its submobjects)."""
    (x0, y0, _), (x1, y1, _) = mob.get_corner(DOWN + LEFT), mob.get_corner(UP + RIGHT)
    return Box(x0, x1, y0, y1)


# Slot boxes, scene units. The frame spans x in [-7.11, 7.11], y in [-4, 4]; every slot keeps a
# 0.4-unit side margin, and the bands are separated by at least 0.1 units.
SLOTS: dict[str, Box] = {
    "mark": Box(5.4, 6.95, 3.5, 3.9),  # watermark corner, above the title band
    "title": Box(-6.7, 6.7, 2.75, 3.45),  # one title line
    "main": Box(-6.7, 6.7, -2.15, 2.65),  # the picture
    "caption": Box(-6.7, 6.7, -2.85, -2.25),  # one caption line
    "subtitle": Box(-6.7, 6.7, -3.9, -2.95),  # two subtitle lines (dev)
}


@dataclass
class _Item:
    mob: Mobject
    slot: str
    over: tuple[int, ...] = field(default_factory=tuple)


class SlotManager:
    """Places mobjects in named slots and refuses overlaps. See the module docstring."""

    def __init__(self, slots: dict[str, Box] | None = None):
        self.slots = dict(SLOTS if slots is None else slots)
        names = list(self.slots)
        for i, a in enumerate(names):
            for b in names[i + 1 :]:
                if self.slots[a].overlaps(self.slots[b]):
                    raise LayoutError(f"slots {a!r} and {b!r} overlap")
        self._items: dict[int, _Item] = {}

    # --- queries ---------------------------------------------------------------------------------

    def box(self, slot: str) -> Box:
        try:
            return self.slots[slot]
        except KeyError:
            raise LayoutError(f"no slot {slot!r} (slots: {list(self.slots)})") from None

    def items(self, slot: str | None = None) -> list[Mobject]:
        return [it.mob for it in self._items.values() if slot is None or it.slot == slot]

    def free_box(self, slot: str, beside: Mobject, side=RIGHT, buff: float = 0.3) -> Box:
        """The part of `slot` to one side of `beside` (LEFT/RIGHT/UP/DOWN), less `buff`."""
        s, b = self.box(slot), box_of(beside)
        if side is RIGHT or tuple(side) == tuple(RIGHT):
            return Box(b.x1 + buff, s.x1, s.y0, s.y1)
        if tuple(side) == tuple(LEFT):
            return Box(s.x0, b.x0 - buff, s.y0, s.y1)
        if tuple(side) == tuple(UP):
            return Box(s.x0, s.x1, b.y1 + buff, s.y1)
        return Box(s.x0, s.x1, s.y0, b.y0 - buff)

    # --- placing ---------------------------------------------------------------------------------

    def fit(self, mob: Mobject, box: Box, *, align=None) -> Mobject:
        """Shrink `mob` (never enlarge) to fit `box`, then centre it there (or align to an edge)."""
        if mob.width > box.width or mob.height > box.height:
            mob.scale(min(box.width / mob.width if mob.width else 1, box.height / mob.height if mob.height else 1))
        cx, cy = box.centre
        mob.move_to([cx, cy, 0])
        if align is not None:
            a = tuple(align)
            if a == tuple(LEFT):
                mob.shift((box.x0 - box_of(mob).x0) * RIGHT)
            elif a == tuple(RIGHT):
                mob.shift((box.x1 - box_of(mob).x1) * RIGHT)
            elif a == tuple(UP):
                mob.shift((box.y1 - box_of(mob).y1) * UP)
            elif a == tuple(DOWN):
                mob.shift((box.y0 - box_of(mob).y0) * UP)
        return mob

    def place(
        self,
        slot: str,
        mob: Mobject,
        *,
        within: Box | None = None,
        fit: bool = True,
        align=None,
        over: Mobject | Iterable[Mobject] | None = None,
    ) -> Mobject:
        """Fit `mob` into `slot` (or the sub-box `within` of it) and register it.

        With `fit=False` the mobject keeps its size and position and is only checked. `over` names
        placed items this one may overlap on purpose. Raises `LayoutError` on any other overlap.
        """
        sbox = self.box(slot)
        target = within if within is not None else sbox
        if not sbox.contains(target):
            raise LayoutError(f"sub-box {target} is not inside slot {slot!r} {sbox}")
        if fit:
            self.fit(mob, target, align=align)
        self.claim(slot, mob, over=over, within=target)
        return mob

    def claim(
        self,
        slot: str,
        mob: Mobject,
        *,
        over: Mobject | Iterable[Mobject] | None = None,
        within: Box | None = None,
    ) -> Mobject:
        """Register an already-positioned `mob` in `slot`, refusing overlaps and overflow."""
        if id(mob) in self._items:
            raise LayoutError(f"{type(mob).__name__} is already placed; release it first")
        target = within if within is not None else self.box(slot)
        b = box_of(mob)
        if not target.contains(b):
            raise LayoutError(f"{type(mob).__name__} {b} leaves slot {slot!r} {target}")
        if over is None:
            over_ids: tuple[int, ...] = ()
        elif isinstance(over, Mobject):
            over_ids = (id(over),)
        else:
            over_ids = tuple(id(m) for m in over)
        for key, it in self._items.items():
            if key in over_ids or id(mob) in it.over:
                continue
            if b.overlaps(box_of(it.mob)):
                raise LayoutError(
                    f"{type(mob).__name__} in {slot!r} {b} overlaps {type(it.mob).__name__} "
                    f"in {it.slot!r} {box_of(it.mob)}; pass over= if that is intended"
                )
        self._items[id(mob)] = _Item(mob, slot, over_ids)
        return mob

    def release(self, *mobs: Mobject) -> None:
        for mob in mobs:
            if self._items.pop(id(mob), None) is None:
                raise LayoutError(f"{type(mob).__name__} was not placed")

    def release_slot(self, slot: str) -> list[Mobject]:
        out = [it.mob for k, it in list(self._items.items()) if it.slot == slot]
        for m in out:
            del self._items[id(m)]
        return out

    def check(self) -> None:
        """Re-check every placed item (after something moved). Raises `LayoutError`."""
        items = list(self._items.values())
        self._items.clear()
        try:
            for it in items:
                self.claim(it.slot, it.mob, over=[i.mob for i in items if id(i.mob) in it.over])
        except LayoutError:
            self._items = {id(it.mob): it for it in items}
            raise

    def swap(self, old: Mobject | None, new: Mobject, slot: str, *, run_time: float = 0.6, **place) -> Animation:
        """Release `old`, place `new` in `slot`, and return old-out-then-new-in as one animation."""
        if old is not None:
            self.release(old)
        self.place(slot, new, **place)
        half = run_time / 2  # out and in share the time
        if old is None:
            return FadeIn(new, run_time=half)
        # AnimationGroup (not Succession) begins both at once, so `new` sits at zero opacity while
        # `old` fades; Succession would add `new` to the scene fully drawn before its turn.
        return AnimationGroup(FadeOut(old, run_time=half), FadeIn(new, run_time=half), lag_ratio=1)


class LabelledRows(VGroup):
    """Rows of (label, content): labels right-aligned in one column, contents left-aligned after it.

    Labels may be strings (drawn with `theme.text` at `label_size`) or mobjects. `self.labels[i]`
    and `self.contents[i]` are row i's parts; `self.rows[i]` groups them.
    """

    def __init__(
        self,
        rows: Sequence[tuple[str | Mobject, Mobject]],
        *,
        row_buff: float = 0.35,
        col_buff: float = 0.4,
        label_size: str | int = "body",
        label_color: str = theme.MUTED,
    ):
        super().__init__()
        self.labels = VGroup(*[
            theme.text(lab, label_size, label_color) if isinstance(lab, str) else lab for lab, _ in rows
        ])
        self.contents = VGroup(*[c for _, c in rows])
        heights = [max(lab.height, c.height) for lab, c in zip(self.labels, self.contents)]
        label_w = max((lab.width for lab in self.labels), default=0.0)
        y = 0.0
        self.rows = VGroup()
        for lab, content, h in zip(self.labels, self.contents, heights):
            yc = y - h / 2  # row centre, half the row height below its top
            lab.move_to([0, yc, 0]).align_to([label_w, 0, 0], RIGHT)
            content.move_to([0, yc, 0]).align_to([label_w + col_buff, 0, 0], LEFT)
            self.rows.add(VGroup(lab, content))
            y -= h + row_buff
        self.add(self.rows)
        self.move_to([0, 0, 0])
