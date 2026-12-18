"""Your project's own files: data/export.json, and every episode under episodes/.

Everything else in tests/ runs on fixtures. This file checks what you edit: the committed export
loads (and, if it is a release export, keeps its release contract), and every episode lints clean.
"""

from __future__ import annotations

import hashlib
import json

import pytest

from leanvid import ANIM, facts, load_config
from leanvid.lint import Project, lint

CHECKS = ANIM / "export" / "ReleaseChecks.lean"


def _doc():
    return json.loads(facts.EXPORT_PATH.read_text(encoding="utf-8"))


def test_export_validates():
    facts.validate(_doc())


def test_export_loads_in_dev(config):
    b = facts.load("dev", config=config)
    assert len(b) >= 1


def test_release_export_keeps_its_contract():
    d = _doc()
    if d["mode"] != "release":
        pytest.skip("data/export.json is a dev export")
    assert facts.release_offenders(d, load_config(env={"LEANVID_MODE": "release"})) == []
    data = CHECKS.read_bytes()
    assert d["checks_sha"] == hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


EPISODES = Project().episodes()


@pytest.mark.parametrize("episode", EPISODES or [pytest.param(None, marks=pytest.mark.skip("no episodes"))])
def test_episode_lints_clean(episode):
    rep = lint(episode)
    assert rep.ok, "\n".join(map(str, rep.errors))
