import json
import subprocess
from pathlib import Path

import pytest

from leanvid import factory, production


def brief():
    def lesson(*prior):
        return dict(prior=list(prior), author='artist', objective='Recognize ties',
                    misconception='Uniqueness', visual='Two layouts', facts=['least'],
                    question='Can they tie?', criterion='Same cost is possible')
    return dict(voice='captions', source='Lean', remote=False, delegate='', revisions=1, retries=1,
                episodes={'intro': ['a', 'b'], 'proof': ['c', 'd']},
                outcome=dict(a=lesson(), b=lesson(), c=lesson('a'), d=lesson('c')))


def test_rejects_missing_and_forward_dependencies():
    p = brief()
    p['episodes']['intro'].remove('b')
    with pytest.raises(ValueError, match='Schedule every'):
        factory.initial(p)
    p['outcome']['a']['prior'] = ['d']
    with pytest.raises(ValueError, match='prerequisite'):
        factory.initial(p)


def test_delegation_requires_owner_mandate(tmp_path):
    j = factory.initial(brief())
    factory.transition(j, 'pilot', ['The fixed group made sense'], tmp_path)
    for who in ('delegate', 'relay'):
        with pytest.raises(ValueError, match='authority'):
            factory.transition(j, 'gate', ['1', who, 'approve'], tmp_path)
    with pytest.raises(ValueError, match='order'):
        factory.transition(j, 'gate', ['2', 'owner', 'approve'], tmp_path)
    factory.transition(j, 'gate', ['1', 'owner', 'captions'], tmp_path)
    journal = tmp_path / 'journal.json'
    factory.save(journal, j)
    restored = json.loads(journal.read_text())
    with pytest.raises(ValueError, match='order'):
        factory.transition(restored, 'gate', ['1', 'owner', 'recording'], tmp_path)
    assert restored['gates'][0]['decision'] == 'captions'


def test_revision_preserves_only_independent_passes(tmp_path):
    j = factory.initial(brief())
    j.update(phase='playback', scenes={k: {'review': k} for k in 'abcd'},
             pin='old', cuts={'intro': {'playback': 'old'}})
    factory.transition(j, 'revise', ['a', 'viewer missed ties'], tmp_path)
    assert j['scenes'] == {'b': {'review': 'b'}}
    assert not j['cuts'] and 'pin' not in j
    with pytest.raises(ValueError, match='Missing comprehension'):
        factory.transition(j, 'pin', ['old'], tmp_path)
    factory.transition(j, 'revise', ['b', 'bad diagram'], tmp_path)
    assert j['phase'] == 'NeedsWork'
    with pytest.raises(ValueError, match='closed'):
        factory.transition(j, 'release', [], tmp_path)


def test_rejects_missing_audio_in_real_video(tmp_path):
    clip = tmp_path / 'silent.mp4'
    subprocess.run(['ffmpeg', '-v', 'error', '-f', 'lavfi', '-i', 'color=s=64x64:d=1', clip], check=True)
    with pytest.raises(ValueError, match='narration'):
        production.probe(clip, 'tts', subtitles=False)
    with pytest.raises(ValueError, match='captions'):
        production.probe(clip, 'captions')
