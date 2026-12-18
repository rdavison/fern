"""`leanvid assemble <ep>`: preview a movie with soft subtitles and its original audio.

Inputs: the movie next to the episode's newest cues file (`media/videos/<ep>/<quality>/<Scene>.mp4`)
and, unless `--no-subs`, an SRT made by `leanvid subs` (written next to the movie). Output:
`media/episodes/<ep>.mp4` by default, which is git-ignored with the rest of `media/`.

The factory uses explicit movie paths and checks the streams before release.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

from leanvid.budget import BudgetError, find_cues, read_cues
from leanvid.lint import Project
from leanvid.subs import subs as write_subs

__all__ = ["AssembleError", "assemble", "command", "find_movie"]


class AssembleError(Exception):
    """No movie, no ffmpeg, or ffmpeg failed."""


def find_movie(cues: Path) -> Path:
    movie = cues.with_name(cues.name.removesuffix(".cues.json") + ".mp4")
    if not movie.exists():
        raise AssembleError(f"no movie next to {cues} (expected {movie.name})")
    return movie


def command(movie: Path, out: Path, srt: Path | None) -> list[str]:
    cmd = ["ffmpeg", "-y", "-v", "error", "-i", str(movie)]
    if srt is not None:
        cmd += ["-i", str(srt), "-map", "0", "-map", "1", "-c", "copy", "-c:s", "mov_text", "-metadata:s:s:0", "language=eng"]
    else:
        cmd += ["-map", "0", "-c", "copy"]
    cmd += ["-movflags", "+faststart", str(out)]
    return cmd


def assemble(
    episode: str,
    project: Project | None = None,
    *,
    cues: Path | None = None,
    out: Path | None = None,
    with_subs: bool = True,
    dry_run: bool = False,
) -> tuple[Path, list[str]]:
    """Mux and return (output path, the ffmpeg command). `dry_run` only builds the command."""
    project = project or Project()
    try:
        cues_path = Path(cues) if cues is not None else find_cues(episode, project)
        read_cues(cues_path)
    except BudgetError as e:
        raise AssembleError(str(e)) from e
    movie = find_movie(cues_path)
    target = Path(out) if out is not None else project.media / "episodes" / f"{episode}.mp4"
    srt = None
    if with_subs:
        srt_path = cues_path.with_name(cues_path.name.removesuffix(".cues.json") + ".srt")
        srt = srt_path if dry_run else write_subs(episode, project, cues=cues_path, out=srt_path)
    cmd = command(movie, target, srt)
    if dry_run:
        return target, cmd
    if shutil.which("ffmpeg") is None:
        raise AssembleError("ffmpeg is not on PATH")
    target.parent.mkdir(parents=True, exist_ok=True)
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode != 0:
        raise AssembleError(f"ffmpeg failed ({done.returncode}): {done.stderr.strip()}")
    return target, cmd
