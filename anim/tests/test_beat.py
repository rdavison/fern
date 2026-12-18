"""BeatScene: one section per beat, padding to the speech estimate, cues.json, fact checks.

Renders a two-beat scene at a tiny resolution into a temp media folder (a few seconds).
"""

from __future__ import annotations

import json
from types import SimpleNamespace

import pytest
from conftest import demo_book
from manim import tempconfig

from leanvid import load_config, script
from leanvid.beat import BeatScene, wrap
from leanvid.components import BigNumber
from leanvid.script import ScriptError

TOML = """
[episode]
id = "tiny"
title = "Tiny"

[[beat]]
id = "first"
kind = "content"
say = "There are {f:handshakes_big#value|spoken_sci} handshakes, give or take."
hold = 0.4
facts = ["handshakes_big#value|digits"]

[[beat]]
id = "second"
kind = "qualifier"
say = "Rounded from here on."
facts = ["handshakes_big#value|rounded"]
"""

FPS = 5  # a tiny render: frames per second
SIZE = (64, 36)  # a tiny render: pixels


BOOK = demo_book()


class Tiny(BeatScene):
    SCRIPT = script.parse(TOML, book=BOOK)
    BOOK = BOOK
    seen: list[str] = []

    def beat_first(self, beat):
        n = self.fact("handshakes_big#value", "digits")
        self.big = self.show("main", BigNumber(n, "digits"), run_time=0.4)
        Tiny.seen.append(f"first:{beat.kind}")

    def beat_second(self, beat):
        with pytest.raises(ScriptError, match="declare"):
            self.fact("handshakes_big#value", "digits")
        with pytest.raises(ScriptError, match="does not list"):
            self.fact("handshakes_eleven")
        self.fact("handshakes_big#value", "rounded")  # declared, so allowed
        self.play(self.big.restyle("rounded"), run_time=0.4)
        Tiny.seen.append(f"second:{beat.kind}")


class Missing(BeatScene):
    SCRIPT = script.parse(TOML, book=BOOK)
    BOOK = BOOK

    def beat_first(self, beat):
        pass


@pytest.fixture(scope="module")
def rendered(tmp_path_factory):
    media = tmp_path_factory.mktemp("media")
    with tempconfig(
        {
            "media_dir": str(media),
            "pixel_width": SIZE[0],
            "pixel_height": SIZE[1],
            "frame_rate": FPS,
            "disable_caching": True,
            "verbosity": "ERROR",
            "progress_bar": "none",
        }
    ):
        scene = Tiny()
        scene.render()
    return scene, media


def test_beats_play_in_order(rendered):
    assert Tiny.seen == ["first:content", "second:qualifier"]


def test_one_section_per_beat(rendered):
    scene, _ = rendered
    names = [s.name for s in scene.renderer.file_writer.sections if s.partial_movie_files]
    assert names == ["first", "second"]


def test_cues_written_next_to_the_movie(rendered):
    scene, media = rendered
    paths = list(media.rglob("Tiny.cues.json"))
    assert len(paths) == 1
    assert paths[0].parent == scene.renderer.file_writer.movie_file_path.parent
    doc = json.loads(paths[0].read_text())
    assert doc["episode"] == "tiny" and doc["wpm"] == load_config().wpm
    assert [(c["id"], c["kind"]) for c in doc["beats"]] == [("first", "content"), ("second", "qualifier")]
    first, second = doc["beats"]
    assert first["start"] == 0 and second["start"] == first["end"]


def test_each_beat_lasts_its_estimate(rendered):
    scene, media = rendered
    doc = json.loads(next(media.rglob("Tiny.cues.json")).read_text())
    wpm = load_config().wpm
    frame = 1 / FPS
    for cue, beat in zip(doc["beats"], scene.script.beats):
        assert cue["estimate"] == pytest.approx(beat.duration(wpm), abs=1e-3)
        assert cue["end"] - cue["start"] >= beat.duration(wpm) - frame
        assert cue["end"] - cue["start"] <= beat.duration(wpm) + 2 * frame


def test_a_beat_without_a_method_is_refused():
    with tempconfig({"dry_run": True, "verbosity": "ERROR", "progress_bar": "none"}):
        with pytest.raises(ScriptError, match="beat_second"):
            Missing().render()


def test_ratio_draws_a_share_of_two_listed_facts():
    from leanvid import fmt

    s = script.parse(
        TOML.replace('facts = ["handshakes_big#value|digits"]', 'facts = ["handshakes_big#value/handshakes_big#people|pct"]'),
        book=BOOK,
    )
    scene = SimpleNamespace(beat=s.beats[0], book=BOOK)
    n, d = BOOK.fact("handshakes_big", "value"), BOOK.fact("handshakes_big", "people")
    assert BeatScene.ratio(scene, "handshakes_big#value", "handshakes_big#people") == fmt.share(n, d)
    assert BeatScene.ratio(scene, "handshakes_big#value", "handshakes_big#people", "pct_spoken") == fmt.share_spoken(n, d)
    with pytest.raises(ScriptError, match="does not list"):
        BeatScene.ratio(scene, "handshakes_big#value", "handshakes_eleven")
    with pytest.raises(ScriptError, match="unknown ratio style"):
        BeatScene.ratio(scene, "handshakes_big#value", "handshakes_big#people", "digits")


def test_wrap():
    assert wrap("aa bb cc", 5) == ["aa bb", "cc"]
    assert wrap("averyveryverylongword x", 5) == ["averyveryverylongword", "x"]
    assert wrap("") == []
