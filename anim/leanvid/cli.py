"""`leanvid`: the episode toolchain.

    leanvid lint <ep>…               vocabulary and numbers rules; exit 1 on an error
    leanvid budget <ep>              seconds per beat, overhead, length window; exit 1 on FAIL
    leanvid subs <ep>                SRT from the script and the render's cues
    leanvid describe <ep>            the video description
    leanvid assemble <ep>            ffmpeg mux of the rendered movie and its subtitles (no audio yet)
    leanvid calibrate [--wpm N]      the timed read; records wpm only when given --wpm

`<ep>` is an episode id such as `e01`. `--root DIR` points at a tree laid out like `anim/`
(`episodes/`, `registry/`, `scenes/`, `media/`), which is how the tests run the tools on fixtures.
Run from `anim/`: `uv run leanvid lint e01`, or `uv run python -m leanvid.cli lint e01`.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

__all__ = ["main"]


def _project(args: argparse.Namespace):
    from leanvid.lint import Project

    return Project(Path(args.root).resolve()) if args.root else Project()


def cmd_lint(args: argparse.Namespace) -> int:
    from leanvid.lint import lint

    project = _project(args)
    rc = 0
    for ep in args.episodes:
        rep = lint(ep, project)
        print(f"leanvid lint {ep}  (root: {project.root})")
        for f in rep.findings:
            print(f"  {f}")
        print(f"  {len(rep.errors)} error(s), {len(rep.warnings)} warning(s): {'PASS' if rep.ok else 'FAIL'}")
        rc |= 0 if rep.ok else 1
    return rc


def cmd_budget(args: argparse.Namespace) -> int:
    from leanvid.budget import BudgetError, budget

    try:
        b = budget(args.episode, _project(args), cues=args.cues, estimate=args.estimate, wpm=args.wpm)
    except BudgetError as e:
        print(f"leanvid budget {args.episode}: {e}", file=sys.stderr)
        return 1
    print(b.report())
    return 0 if b.ok else 1


def cmd_subs(args: argparse.Namespace) -> int:
    from leanvid.budget import BudgetError
    from leanvid.subs import subs

    try:
        path = subs(args.episode, _project(args), cues=args.cues, out=args.out)
    except BudgetError as e:
        print(f"leanvid subs {args.episode}: {e}", file=sys.stderr)
        return 1
    print(path)
    return 0


def cmd_describe(args: argparse.Namespace) -> int:
    from leanvid.describe import DescribeError, describe

    try:
        text = describe(args.episode, _project(args))
    except DescribeError as e:
        print(f"leanvid describe {args.episode}: {e}", file=sys.stderr)
        return 1
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(args.out)
    else:
        print(text, end="")
    return 0


def cmd_assemble(args: argparse.Namespace) -> int:
    from leanvid.assemble import AssembleError, assemble

    try:
        out, cmd = assemble(args.episode, _project(args), cues=args.cues, out=args.out, with_subs=not args.no_subs, dry_run=args.dry_run)
    except AssembleError as e:
        print(f"leanvid assemble {args.episode}: {e}", file=sys.stderr)
        return 1
    print(" ".join(cmd) if args.dry_run else out)
    return 0


def cmd_calibrate(args: argparse.Namespace) -> int:
    from leanvid import CONFIG_PATH
    from leanvid.calibrate import CALIBRATION_PATH, CalibrateError, instructions, record

    config = Path(args.config) if args.config else CONFIG_PATH
    passage = Path(args.passage) if args.passage else CALIBRATION_PATH
    try:
        if args.wpm is None:
            print(instructions(passage, config))
        else:
            print(f"{config}: {record(args.wpm, config)}")
    except CalibrateError as e:
        print(f"leanvid calibrate: {e}", file=sys.stderr)
        return 1
    return 0


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="leanvid", description="Episode toolchain: lint, budget, subs, describe, assemble, calibrate.")
    sub = p.add_subparsers(dest="command", required=True)

    def ep_cmd(name: str, help: str, fn) -> argparse.ArgumentParser:
        sp = sub.add_parser(name, help=help)
        sp.add_argument("--root", help="a tree laid out like anim/ (default: anim/)")
        sp.set_defaults(fn=fn)
        return sp

    sp = ep_cmd("lint", "check an episode's narration, scene strings, title and description", cmd_lint)
    sp.add_argument("episodes", nargs="+", metavar="ep")

    sp = ep_cmd("budget", "seconds per beat, overhead and length from the render's cues", cmd_budget)
    sp.add_argument("episode", metavar="ep")
    sp.add_argument("--cues", type=Path, help="a cues.json (default: the newest under media/videos/<ep>/)")
    sp.add_argument("--estimate", action="store_true", help="estimate from the script's words instead of a render")
    sp.add_argument("--wpm", type=float, help="with --estimate: a rate other than config.toml's")

    sp = ep_cmd("subs", "write an SRT from the script and the render's cues", cmd_subs)
    sp.add_argument("episode", metavar="ep")
    sp.add_argument("--cues", type=Path)
    sp.add_argument("-o", "--out", type=Path, help="default: <Scene>.srt next to the movie")

    sp = ep_cmd("describe", "print the video description", cmd_describe)
    sp.add_argument("episode", metavar="ep")
    sp.add_argument("-o", "--out", type=Path)

    sp = ep_cmd("assemble", "mux the rendered movie and its subtitles", cmd_assemble)
    sp.add_argument("episode", metavar="ep")
    sp.add_argument("--cues", type=Path)
    sp.add_argument("-o", "--out", type=Path, help="default: media/episodes/<ep>.mp4")
    sp.add_argument("--no-subs", action="store_true")
    sp.add_argument("--dry-run", action="store_true", help="print the ffmpeg command, run nothing")

    sp = sub.add_parser("calibrate", help="the timed read; --wpm N records the result in config.toml")
    sp.add_argument("--wpm", type=float, help="the measured words per minute to record")
    sp.add_argument("--config", help=argparse.SUPPRESS)
    sp.add_argument("--passage", help=argparse.SUPPRESS)
    sp.set_defaults(fn=cmd_calibrate)
    return p


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
