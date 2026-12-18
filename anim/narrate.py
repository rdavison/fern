"""Generate the spoken beats from the same resolved text as the on-screen captions."""

import json
from pathlib import Path
import re
import wave

from kokoro_onnx import Kokoro
from num2words import num2words
import numpy as np

from leanvid import script, subs


MODEL = Path('media/kokoro')
VOICE = 'af_heart'
READINGS = {
    'RT': 'R T', 'TR': 'T R', 'RS': 'R S', 'SR': 'S R',
    'AR': 'A, then R,', 'RR': 'R, then R,', 'IsLeast': 'is least',
    'monkeyracer': 'Monkey Racer', 'QWERTY': 'kwerty', 'bigram': 'bye gram',
}


def spoken(caption):
    text = ' '.join(caption.split())
    text = re.sub(r'\b[A-Za-z]+\b', lambda m: READINGS.get(m[0], m[0]), text)
    return re.sub(r'\b\d[\d,]*\d\b|\b\d\b', lambda m: num2words(int(m[0].replace(',', ''))), text)


def narrate(engine, name):
    for beat in script.load(name).beats:
        audio, ends = [], []
        for card in subs.cards(beat.text):
            text = spoken(card)
            samples, rate = engine.create(text, voice=VOICE, speed=.96, lang='en-us')
            # Leave room for consonants at the cut and a short breath between cards.
            pad = int(rate * (.16 if not audio else .10))
            audio.append(np.pad(samples, (pad, int(rate * .24))))
            ends.append(sum(map(len, audio)) / rate)
        signal = np.concatenate(audio)
        peak = np.max(np.abs(signal))
        if not np.isfinite(peak) or peak < .01:
            raise ValueError(f'No usable speech for {name}/{beat.id}')
        target = Path('episodes') / name / f'{beat.id}.wav'
        with wave.open(str(target), 'wb') as out:
            out.setparams((1, 2, rate, 0, 'NONE', ''))
            out.writeframes((signal * (26000 / peak)).astype('<i2').tobytes())
        target.with_suffix('.timing.json').write_text(json.dumps({'text': beat.text, 'ends': ends}))
        print(f'{name}/{beat.id}: {ends[-1]:.2f}s', flush=True)


if __name__ == '__main__':
    engine = Kokoro(str(MODEL / 'kokoro-v1.0.onnx'), str(MODEL / 'voices-v1.0.bin'))
    for episode in ('keyboard', 'greedy', 'optimum'):
        narrate(engine, episode)
