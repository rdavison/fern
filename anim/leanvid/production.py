"""Render isolated cuts. Only the journal can promote a master to release."""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from leanvid import facts, script, subs
from leanvid.assemble import command, find_movie


def run(*cmd, cwd=None, env=None):
    subprocess.run(cmd, cwd=cwd, env=env, check=True, timeout=1200)


def probe(path, voice, *, subtitles=True):
    info = json.loads(subprocess.check_output([
        'ffprobe', '-v', 'error', '-show_streams', '-of', 'json', path], timeout=30))
    streams = {s['codec_type']: s for s in info['streams']}
    seconds = float(streams['video']['duration'])
    if seconds <= 0 or (subtitles and 'subtitle' not in streams):
        raise ValueError(f'{path}: empty video or missing captions')
    if voice != 'captions' and ('audio' not in streams or
                               abs(float(streams['audio']['duration']) - seconds) > 0.35):
        raise ValueError(f'{path}: missing or mistimed narration')
    return seconds


def render(folder, i, plan, draft):
    mode = 'dev' if draft else 'release'
    voice = plan['voice']
    lesson = plan['outcome'][i]
    book = facts.load('release')
    story = script.load(i, book=book)
    if story.episode != i or not story.beats or any(b.hold or not b.text.strip() for b in story.beats):
        raise ValueError(f'{i}: match the ID and give every beat text without padding')
    used = {ref.split('#')[0].split('[')[0] for b in story.beats for ref in b.facts}
    if not set(lesson['facts']) <= used:
        raise ValueError(f'{i}: script omits required evidence')
    if any(book[k].tier == 'N' for k in used) and not plan.get('native', '').strip():
        raise ValueError(f'{i}: disclose native trust')
    env = dict(os.environ, LEANVID_MODE=mode, LEANVID_VOICE=voice)
    run('leanvid', 'lint', i, env=env)
    # Never search shared media by modification time, even after a crash.
    dest = Path(tempfile.mkdtemp(dir=folder, prefix=f'{i}-{mode}-')).resolve()
    run(sys.executable, '-m', 'manim', '-ql' if draft else '-qh', '--disable_caching',
        '--media_dir', dest, f'scenes/{i}.py', i.upper(), env=env)
    paths = list(dest.rglob(f'{i.upper()}.cues.json'))
    if len(paths) != 1:
        raise ValueError(f'{i}: expected one new cue file')
    doc = json.loads(paths[0].read_text())
    beats = doc['beats']
    if (doc['episode'] != i or doc['mode'] != mode or doc['voice'] != voice or
            [b['id'] for b in beats] != [b.id for b in story.beats] or
            any(b['overrun'] > (0.15 if draft else 0.05) for b in beats)):
        raise ValueError(f'{i}: wrong render or animation exceeds its narration. Revise the beat.')
    movie = find_movie(paths[0])
    seconds = probe(movie, voice, subtitles=False)
    if abs(seconds - beats[-1]['end']) > 0.15:
        raise ValueError(f'{i}: cue and movie lengths differ')
    return movie, seconds, subs.build(story, doc)


def mux(movie, out, captions, voice):
    srt = out.with_suffix('.srt')
    srt.write_text(subs.render_srt(captions))
    run(*command(movie, out, srt))
    probe(out, voice)
    return out, srt


def rough(folder, i, plan):
    movie, _, captions = render(folder, i, plan, True)
    out, _ = mux(movie, movie.with_name('review.mp4'), captions, plan['voice'])
    return out.relative_to(Path.cwd())


def master(folder, ep, plan):
    dest = Path(tempfile.mkdtemp(dir=folder, prefix=f'{ep}-master-'))
    rows, captions, offset = [], [], 0.0
    for i in plan['episodes'][ep]:
        movie, seconds, cues = render(folder, i, plan, False)
        rows.append("file '" + str(movie).replace("'", "'\\''") + "'\n")
        captions.extend(subs.Cue(c.start + offset, c.end + offset, c.text) for c in cues)
        offset += seconds
    listing = dest / 'parts.txt'
    listing.write_text(''.join(rows))
    joined = dest / 'joined.mp4'
    run('ffmpeg', '-v', 'error', '-f', 'concat', '-safe', '0', '-i', listing, '-c', 'copy', joined)
    if abs(probe(joined, plan['voice'], subtitles=False) - offset) > 0.25:
        raise ValueError(f'{ep}: concatenation changed the timeline')
    return mux(joined, dest / f'{ep}.mp4', captions, plan['voice'])
