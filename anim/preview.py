"""Join the three captioned development scenes without using release machinery."""

from pathlib import Path
import json
import subprocess

from leanvid import script, subs


out = Path('media/preview')
out.mkdir(exist_ok=True, parents=True)
name = 'keyboard-to-optimum-narrated'
scenes = ('keyboard', 'greedy', 'optimum')
tracks, captions, filters = [], [], []
inputs = ''
offset = 0.0
for i, scene in enumerate(scenes):
    source = Path('media/videos') / scene / '720p30' / scene.upper()
    data = json.loads(source.with_suffix('.cues.json').read_text())
    story = script.load(scene)
    if (data['mode'] != 'dev' or data['voice'] != 'tts' or data['episode'] != scene
            or [b['id'] for b in data['beats']] != [b.id for b in story.beats]):
        raise ValueError(f'Render {scene} before assembly')
    captions.extend(subs.Cue(c.start+offset, c.end+offset, c.text) for c in subs.build(story, data))
    movie = source.with_suffix('.mp4')
    tracks.extend(['-i', str(movie)])
    duration = float(subprocess.check_output(['ffprobe', '-v', 'error', '-select_streams', 'v:0',
                     '-show_entries', 'stream=duration', '-of', 'csv=p=0', movie], text=True))
    if abs(duration - data['beats'][-1]['end']) > .05:
        raise ValueError(f'{scene}: timing differs from cues')
    offset += duration
    # Pad the key effects with silence to the end of each clip, not into the next clip.
    filters.append(f'[{i}:a]apad,atrim=duration={duration},asetpts=PTS-STARTPTS[a{i}]')
    inputs += f'[{i}:v][a{i}]'
filters.append(inputs + f'concat=n={len(scenes)}:v=1:a=1[v][mix]')
filters.append('[mix]loudnorm=I=-16:TP=-1.5:LRA=9,aresample=48000[a]')
subprocess.run(['ffmpeg','-y','-v','error',*tracks,'-filter_complex',';'.join(filters),'-map','[v]',
    '-map','[a]','-map_metadata','-1','-c:v','libx264','-crf','16','-preset','veryfast','-pix_fmt','yuv420p',
    '-c:a','aac','-movflags','+faststart','-metadata','title=From a keyboard to an optimal layout',
    str(out / f'{name}.mp4')], check=True)
(out / f'{name}.srt').write_text(subs.render_srt(captions))
