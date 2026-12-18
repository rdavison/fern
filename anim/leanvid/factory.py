"""Run from anim/: python -m leanvid.factory PROJECT ACTION [arguments]."""

import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

from leanvid import ANIM, facts, production
from leanvid.lint import Project


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def stamp(obj):
    return hashlib.sha256(json.dumps(obj).encode()).hexdigest()


def identifier(s):
    require(re.fullmatch('[a-z][a-z0-9_]*', s), f'Invalid ID: {s}')
    return s


def validate(plan):
    require(plan['voice'] in ('captions', 'recording', 'tts'), 'Choose captions, recording or tts')
    require(type(plan['remote']) is bool and isinstance(plan['delegate'], str), 'Check permissions')
    require(plan['source'] == 'Lean', 'Use the Lean evidence adapter only')
    for key in ('retries', 'revisions'):
        require(type(plan[key]) is int and plan[key] >= 0, f'Invalid {key} limit')
    lessons = plan['outcome']
    seen = set()
    for episode, ids in plan['episodes'].items():
        identifier(episode)
        require(isinstance(ids, list) and ids, f'Empty episode: {episode}')
        for i in ids:
            identifier(i)
            lesson = lessons[i]
            require(i not in seen and isinstance(lesson['prior'], list) and set(lesson['prior']) <= seen,
                    f'{i}: duplicate or missing earlier prerequisite')
            for field in ('objective', 'misconception', 'visual', 'question', 'criterion', 'author'):
                require(lesson[field].strip(), f'{i}: missing {field}')
            require(isinstance(lesson['facts'], list) and lesson['facts'], f'{i}: no evidence')
            seen.add(i)
    require(seen and seen == set(lessons), 'Schedule every outcome exactly once')


def save(path, journal):
    temp = path.with_suffix('.tmp')
    with temp.open('w') as f:
        json.dump(journal, f, indent=2, ensure_ascii=False)
        f.flush()
        os.fsync(f.fileno())
    temp.replace(path)


def initial(plan):
    validate(plan)
    return dict(plan=plan, gates=[], phase='pilot', scenes={}, cuts={}, revisions=0, retries=0, log=[])


def invalidate(j, i):
    lessons = j['plan']['outcome']
    require(i in lessons, 'Unknown outcome')
    stale = {i}
    for ids in j['plan']['episodes'].values():
        for k in ids:
            if stale.intersection(lessons[k]['prior']):
                stale.add(k)
    for k in stale:
        j['scenes'].pop(k, None)
    j['cuts'].clear()
    j.pop('pin', None)
    j['revisions'] += 1
    j['phase'] = 'scenes' if j['revisions'] <= j['plan']['revisions'] else 'NeedsWork'


def git(*args):
    return subprocess.check_output(['git', *args], text=True, timeout=30).strip()


def evidence(plan):
    book = facts.load('release')
    doc = book.document
    require(git('hash-object', 'export/ReleaseChecks.lean') == doc['checks_sha'], 'Lean checks changed')
    require('+'.join(git('hash-object', 'export/Export.lean', 'export/Facts.lean').splitlines())
            == doc['exporter_rev'], 'Exporter or manifest changed')
    require(doc['toolchain'] == Path('../lean-toolchain').read_text().strip(), 'Toolchain changed')
    require(len(doc['parts']) == 1, 'Use a single release export')
    base = doc['parts'][0]['head_rev']
    git('merge-base', '--is-ancestor', base, 'HEAD')
    # Only production files may change after the Lean export.
    require(not git('diff', '--name-only', base, '--', ':/' , ':(exclude,top)anim/**') and
            not git('ls-files', '--others', '--exclude-standard', '--', ':/', ':(exclude,top)anim/**'),
            'Source changed since export. Start a new run.')
    for lesson in plan['outcome'].values():
        for key in lesson['facts']:
            require(book[key].tier == 'K' or (book[key].tier == 'N' and plan.get('native', '').strip()),
                    f'{key}: record the native trust disclosure')
    return digest(Path('data/export.json'))


def inputs(j, i):
    project = Project()
    files = [project.script(i), project.scene(i), project.registry(i), project.allowed, project.rules,
             Path('config.toml'), *Path('leanvid').rglob('*.py'), *Path('leanvid').glob('*.json')]
    for folder in (Path('episodes') / i, Path('fonts'), Path('assets')):
        files.extend(p for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts)
    paths = sorted({p.resolve().relative_to(ANIM) for p in files})
    hashes = {str(p): digest(p) for p in paths}
    return stamp([j['plan'], j['export'], hashes])


def verify(j):
    require(evidence(j['plan']) == j['export'], 'Export changed. Start a new run.')
    for i, s in j['scenes'].items():
        require(s['inputs'] == inputs(j, i) and digest(Path(s['path'])) == s['sha'],
                f'{i}: stale scene. Use revise.')
    if 'pin' in j:
        require(git('rev-parse', 'HEAD') == j['pin'] and not git('status', '--porcelain', '--', '.'),
                'Production tree differs from the checked revision')
    for ep, cut in j['cuts'].items():
        for path, sha in cut['files'].items():
            require(digest(Path(path)) == sha, f'{ep}: changed master or captions')


def transition(j, action, args, folder):
    p, phase = j['plan'], j['phase']
    require(phase not in ('Released', 'NeedsWork', 'DevOnly'), 'Run closed. Use a new project ID.')
    require(all(a.strip() for a in args), 'Empty argument')
    if action == 'dev-only':
        reason, = args
        j['phase'] = 'DevOnly'
    elif action == 'pilot' and phase == 'pilot':
        reaction, = args
        j['phase'] = 'gates'
    elif action == 'gate' and phase == 'gates':
        n, actor, decision = args
        require(n == str(len(j['gates']) + 1), 'Approve gates in order')
        require(actor == 'owner' or (actor == 'delegate' and p['delegate'].strip()), 'No authority')
        j['gates'].append(dict(actor=actor, decision=decision, brief=stamp(p)))
        if n == '3':
            j['phase'] = 'export'
    elif action == 'export' and phase == 'export':
        require(not args, 'Set groups and imports in the approved plan')
        flags = [x for k in ('group', 'import') for value in p.get(k+'s', ['main'] if k=='group' else [])
                 for x in ('--'+k, value)]
        production.run('lake', 'env', 'lean', '--run', 'anim/export/Export.lean', 'export', '--mode',
                       'release', *flags, '--out', 'anim/data/export.json', cwd='..')
        j['export'] = evidence(p)
        j['phase'] = 'scenes'
    elif action == 'revise' and phase in ('scenes', 'master', 'playback'):
        i, reason = args
        invalidate(j, i)
    elif action == 'rough' and phase == 'scenes':
        i, = args
        lesson = p['outcome'][i]
        require(i not in j['scenes'], 'Use revise before replacing a scene')
        require(all(j['scenes'].get(k, {}).get('review') for k in lesson['prior']), 'Prerequisite not demonstrated')
        verify(j)
        original = inputs(j, i)
        path = production.rough(folder, i, p)
        j['scenes'][i] = dict(inputs=original, path=str(path), sha=digest(path))
        verify(j)
    elif action in ('critic', 'pass') and phase == 'scenes':
        verify(j)
        i, sha, reviewer, answer = args
        s = j['scenes'][i]
        require(sha == s['sha'] and 'review' not in s, 'Wrong cut or already accepted')
        if action == 'critic':
            require(p['remote'], 'Remote critique not authorized')
            s['critic'] = answer
        else:
            require(reviewer not in {a['author'] for a in p['outcome'].values()} and
                    reviewer not in ('Code2Video', 'critic') and
                    not any(event[0] == 'critic' and event[3] == reviewer for event in j['log']),
                    'Use an independent reviewer')
            s['review'] = dict(reviewer=reviewer, answer=answer, sha=sha)
    elif action == 'pin' and phase == 'scenes':
        sha, = args
        require(all(j['scenes'].get(i, {}).get('review') for i in p['outcome']), 'Missing comprehension pass')
        j['pin'] = sha
        verify(j)
        j['phase'] = 'master'
    elif action == 'master' and phase == 'master':
        ep, = args
        verify(j)
        require(ep == next(e for e in p['episodes'] if e not in j['cuts']), 'Build in episode order')
        paths = production.master(folder, ep, p)
        j['cuts'][ep] = dict(files={str(path): digest(path) for path in paths})
        verify(j)
        if len(j['cuts']) == len(p['episodes']):
            j['phase'] = 'playback'
    elif action == 'watched' and phase == 'playback':
        verify(j)
        ep, sha, viewer, notes = args
        cut = j['cuts'][ep]
        require(sha == next(v for k, v in cut['files'].items() if k.endswith('.mp4')), 'Wrong playback digest')
        cut['playback'] = dict(sha=sha, viewer=viewer, notes=notes)
    elif action == 'release' and phase == 'playback':
        require(not args and all(c.get('playback') for c in j['cuts'].values()), 'Watch all masters first')
        verify(j)
        j['phase'] = 'Released'
    else:
        raise ValueError(f'{action} is not allowed during {phase}')
    j['log'].append([action, *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=identifier)
    parser.add_argument('action', choices='status pilot gate export rough critic pass revise pin master watched release dev-only'.split())
    parser.add_argument('args', nargs='*')
    a = parser.parse_args()
    require(Path.cwd() == ANIM, 'Run from anim/')
    plan = tomllib.loads((Path('factory') / a.project / 'plan.toml').read_text())
    folder = Path('media/factory') / a.project
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / 'journal.json'
    with (folder.parent / 'worker.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        j = json.loads(path.read_text()) if path.exists() else initial(plan)
        require(stamp(j['plan']) == stamp(plan), 'Approved plan changed. Use a new project ID.')
        if a.action == 'status':
            if j['phase'] == 'Released':
                verify(j)
            print(json.dumps(j, indent=2))
            return
        if not path.exists():
            save(path, j)
        try:
            transition(j, a.action, a.args, folder)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            j = json.loads(path.read_text())
            j['log'].append(['failure', a.action, str(exc)])
            j['retries'] += 1
            if j['retries'] > plan['retries']:
                j['phase'] = 'NeedsWork'
            save(path, j)
            raise
        save(path, j)
        print(j['phase'], path)
        if a.action == 'rough':
            print(j['scenes'][a.args[0]])
        if a.action == 'master':
            print(j['cuts'][a.args[0]])


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, facts.FactError) as exc:
        sys.exit(f'Factory stopped: {exc}')
