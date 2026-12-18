"""A release export, held to its contract: the demo's release export and its ReleaseChecks.lean.

Release mode means every evaluated value was checked by the kernel in a generated
`export/ReleaseChecks.lean` and nothing unchecked remains. These tests run on the fixture copies of
the demo project's release export; `test_project.py` applies the same checks to your own
`data/export.json` once it is a release export.
"""

from __future__ import annotations

import hashlib
import json

from conftest import DEMO_CHECKS, DEMO_RELEASE

from leanvid import facts, load_config


def git_blob_sha(data: bytes) -> str:
    """The blob hash `git hash-object` prints for `data`."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def doc():
    return json.loads(DEMO_RELEASE.read_text(encoding="utf-8"))


def test_release_export_has_no_offenders():
    d = doc()
    assert d["mode"] == "release"
    assert facts.release_offenders(d, load_config(env={"LEANVID_MODE": "release"})) == []


def test_no_fact_is_unchecked():
    d = doc()
    assert {f["check"] for f in d["facts"]} <= {"theorem", "kernel"}
    assert {f["tier"] for f in d["facts"]} <= {"K", "N"}
    evaluated = [f for f in d["facts"] if f["provenance"] != "theorem-role"]
    assert evaluated and all(f["check"] == "kernel" and f["check_decl"] for f in evaluated)


def test_the_checks_file_is_the_one_the_export_names():
    d = doc()
    data = DEMO_CHECKS.read_bytes()
    assert d["checks_sha"] == git_blob_sha(data)
    text = data.decode("utf-8")
    for f in d["facts"]:
        if f["check"] == "kernel":
            assert f"theorem {f['check_decl']} :" in text, f["key"]
        if f["tier"] == "N" and f["provenance"] == "theorem-role":
            assert f"#print axioms {f['decl']}" in text, f["key"]


def test_dev_and_release_agree_on_values(book, release_book):
    assert set(book) == set(release_book)
    for key in book:
        a, b = book[key], release_book[key]
        if a.has_value:
            assert a.value == b.value, key
        for name in a.roles:
            assert a.role(name).value == b.role(name).value, key
