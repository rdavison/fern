"""`leanvid subs`, `describe`, `assemble` and `calibrate`."""

from __future__ import annotations

import datetime
import re
import shutil
import subprocess
from pathlib import Path

import pytest

from leanvid import CONFIG_PATH, cli, fmt, load_config
from leanvid.assemble import assemble, command
from leanvid.calibrate import CALIBRATION_PATH, CalibrateError, instructions, passage, record, words
from leanvid.describe import DescribeError, describe
from leanvid.lint import Project
from leanvid.script import load
from leanvid.subs import LINE_CHARS, LINES, build, cards, render_srt, subs, timestamp, wrap

FIXTURES = Path(__file__).parent / "fixtures"
BUDGET = Project(FIXTURES / "budget")
CUES = FIXTURES / "cues"

# --- subs ------------------------------------------------------------------------------------------


def test_wrap_matches_the_dev_subtitle_band():
    from leanvid import beat

    assert (LINE_CHARS, LINES) == (beat._SUB_LINE_CHARS, beat._SUB_LINES)
    text = load(BUDGET.script("e09")).beats[0].text
    assert wrap(text) == beat.wrap(text)


def test_timestamp():
    assert timestamp(0) == "00:00:00,000"
    assert timestamp(3723.4567) == "01:02:03,457"


def test_srt_follows_the_cues():
    import json

    script = load(BUDGET.script("e09"))
    cues = json.loads((CUES / "ok.cues.json").read_text())
    out = build(script, cues)
    starts = {c["id"]: c["start"] for c in cues["beats"]}
    intro = script.beat("intro")
    first = [c for c in out if c.start >= starts["intro"] and c.end <= starts["recap"]]
    assert len(first) == len(cards(intro.text)) > 1
    assert first[0].start == starts["intro"]
    assert first[-1].end == pytest.approx(starts["intro"] + intro.speech(cues["wpm"]))
    assert all(len(c.text.splitlines()) <= LINES and all(len(ln) <= LINE_CHARS for ln in c.text.splitlines()) for c in out)
    assert not any(c.text == "" for c in out)  # the silent model beat has no cue
    srt = render_srt(out)
    assert srt.startswith("1\n00:00:00,000 --> ")
    assert len(re.findall(r"^\d+$", srt, re.M)) == len(out)


def test_subs_writes_next_to_the_cues(tmp_path):
    cues = tmp_path / "E09.cues.json"
    shutil.copy(CUES / "ok.cues.json", cues)
    path = subs("e09", BUDGET, cues=cues)
    assert path == tmp_path / "E09.srt" and path.read_text().startswith("1\n")


# --- describe ----------------------------------------------------------------------------------------


def test_describe_good_fixture(book):
    text = describe("e01", Project(FIXTURES / "good"), book=book)
    assert text.startswith("Every hand, once\n")
    assert fmt.digits(book.fact("handshakes_ten", "value")) in text  # the number comes from the fact
    assert "Named in this episode: handshake, kernel." in text
    assert book["handshakes_ten"].decl in text and "kernel-checked" in text


def test_describe_lists_description_only_names(tmp_path, book):
    root = tmp_path
    shutil.copytree(FIXTURES / "good", root, dirs_exist_ok=True)
    reg = root / "registry" / "e01.toml"
    reg.write_text(
        reg.read_text().replace(
            "[[keyed]]",
            '[[term]]\nterm = "triangular number"\ndescription_only = true\nsource = "handshakes"\n\n[[keyed]]',
            1,
        )
    )
    text = describe("e01", Project(root), book=book)
    assert "Standard names (not said in the video): triangular number." in text


def test_describe_fills_ratio_placeholders(tmp_path, book):
    shutil.copytree(FIXTURES / "good", tmp_path, dirs_exist_ok=True)
    reg = tmp_path / "registry" / "e01.toml"
    lines = reg.read_text().splitlines()
    ratio = "{f:handshakes_ten#value/handshakes_ten#people|pct_spoken}"
    reg.write_text("\n".join(f'one_idea = "That is {ratio} of it."' if ln.startswith("one_idea") else ln for ln in lines) + "\n")
    n, d = book.fact("handshakes_ten", "value"), book.fact("handshakes_ten", "people")
    text = describe("e01", Project(tmp_path), book=book)
    assert f"That is {fmt.share_spoken(n, d)} of it." in text


def test_describe_refuses_a_bad_description(book):
    with pytest.raises(DescribeError, match="description"):
        describe("e01", Project(FIXTURES / "bad"), book=book)


# --- assemble ----------------------------------------------------------------------------------------


def test_command_shape(tmp_path):
    cmd = command(tmp_path / "m.mp4", tmp_path / "o.mp4", tmp_path / "s.srt")
    assert cmd[0] == "ffmpeg" and "mov_text" in cmd and cmd[-1] == str(tmp_path / "o.mp4")
    assert "mov_text" not in command(tmp_path / "m.mp4", tmp_path / "o.mp4", None)


@pytest.mark.skipif(shutil.which("ffmpeg") is None or shutil.which("ffprobe") is None, reason="ffmpeg not installed")
def test_assemble_muxes_subtitles(tmp_path):
    d = tmp_path / "render"
    d.mkdir()
    movie = d / "E09.mp4"
    subprocess.run(
        ["ffmpeg", "-v", "error", "-f", "lavfi", "-i", "testsrc=duration=1:size=64x64:rate=5", "-pix_fmt", "yuv420p", str(movie)],
        check=True,
    )
    shutil.copy(CUES / "ok.cues.json", d / "E09.cues.json")
    out, _ = assemble("e09", BUDGET, cues=d / "E09.cues.json", out=tmp_path / "e09.mp4")
    probe = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "stream=codec_type", "-of", "csv=p=0", str(out)],
        capture_output=True, text=True, check=True,
    ).stdout.split()
    assert probe == ["video", "subtitle"]


def test_assemble_dry_run(tmp_path, capsys):
    shutil.copy(CUES / "ok.cues.json", tmp_path / "E09.cues.json")
    (tmp_path / "E09.mp4").write_bytes(b"")
    args = ["assemble", "e09", "--root", str(FIXTURES / "budget"), "--cues", str(tmp_path / "E09.cues.json"), "--dry-run"]
    assert cli.main(args) == 0
    assert capsys.readouterr().out.startswith("ffmpeg ")


# --- calibrate -----------------------------------------------------------------------------------------


def test_passage_is_about_a_minute():
    n = words(passage())
    rate = load_config(env={}).wpm
    assert 40 <= n * 60 / rate <= 80  # seconds at the configured rate


def test_instructions_never_write(tmp_path):
    cfg = tmp_path / "config.toml"
    shutil.copy(CONFIG_PATH, cfg)
    before = cfg.read_text()
    text = instructions(CALIBRATION_PATH, cfg)
    assert f"{words(passage())} words" in text and "--wpm" in text
    assert cfg.read_text() == before
    assert cli.main(["calibrate", "--config", str(cfg)]) == 0 and cfg.read_text() == before


def test_record_keeps_the_rest_of_the_file(tmp_path):
    cfg = tmp_path / "config.toml"
    shutil.copy(CONFIG_PATH, cfg)
    before = cfg.read_text().splitlines()
    record(132.5, cfg, today=datetime.date(2026, 1, 2))
    after = cfg.read_text().splitlines()
    changed = [(a, b) for a, b in zip(before, after) if a != b]
    assert len(before) == len(after) and len(changed) == 1
    assert changed[0][1].startswith("wpm = 132.5  # measured") and "2026-01-02" in changed[0][1]
    assert load_config(cfg, env={}).wpm == 132.5


def test_record_refuses_nonsense(tmp_path):
    cfg = tmp_path / "config.toml"
    shutil.copy(CONFIG_PATH, cfg)
    with pytest.raises(CalibrateError):
        record(1400, cfg)
    assert cli.main(["calibrate", "--wpm", "5", "--config", str(cfg)]) == 1
    assert cfg.read_text() == CONFIG_PATH.read_text()


def test_word_count_matches_the_script_rule(book):
    from leanvid.script import parse

    text = "thirty-four keys — a pause"
    s = parse(f'[episode]\nid = "x"\ntitle = "x"\n[[beat]]\nid = "a"\nkind = "content"\nsay = "{text}"\n', book=book)
    assert words(text) == s.beats[0].words
