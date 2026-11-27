#!/usr/bin/env python3
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import io
import json
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tarfile
import tempfile
import time

import scan
import source_tree


HERE = Path(__file__).resolve().parent
RELAYED = 'refs/relay/relayed'
GATE_DIRECTORY = 'tools/gate/landing/'
RENDERER = 'tools/bench/report.py'
LEGACY_GATE_DIRECTORY = 'axiom-smt/tools/gate/landing/'
LEGACY_RENDERER = 'axiom-smt/tools/bench/report.py'
GATE_SCHEMA = 'axiom-smt-landing-gates/1'
STALE_DAYS = 10
DEFAULT_TIMEOUT = 1800
DEFAULT_POLL = 10
HEX_SHA = re.compile(r'(?:[0-9a-f]{40}|[0-9a-f]{64})')
HASH_LINE = re.compile(r'^term-list sha256: ([0-9a-f]{64})$', re.MULTILINE)
LEAK_PROCEDURE = 'docs/sop/axiom-smt-publication.md#pre-flip-leak-procedure'


class Refusal(Exception):
    pass


def load_rules(terms_file: Path | None) -> scan.Rules:
    return scan.Rules(argparse.Namespace(config=HERE, terms_file=terms_file, generic_only=False))


def require_rules(terms_file: Path | None, commits: list[str]) -> scan.Rules:
    try:
        return load_rules(terms_file)
    except scan.InputError as exc:
        names = '; '.join(commit[:12] + ' (subject withheld; no terms input)' for commit in commits)
        raise Refusal('refused commits [' + names + ']: ' + str(exc)) from None


def strip_terminal(text: str) -> str:
    output = []
    index = 0
    while index < len(text):
        char = text[index]
        index += 1
        if char == '\x1b':
            if index == len(text):
                break
            char = text[index]
            index += 1
            if char not in '[PX]^_':
                while ' ' <= char <= '/' and index < len(text):
                    char = text[index]
                    index += 1
                continue
        elif char not in '\x90\x98\x9b\x9d\x9e\x9f':
            if char == '\n' or char.isprintable():
                output.append(char)
            continue
        if char in '[\x9b':
            while index < len(text):
                final = text[index]
                index += 1
                if '@' <= final <= '~':
                    break
        else:
            osc = char in ']\x9d'
            while index < len(text):
                final = text[index]
                index += 1
                if final == '\x9c' or (osc and final == '\x07'):
                    break
                if final == '\x1b' and index < len(text) and text[index] == '\\':
                    index += 1
                    break
    return ''.join(output)


def scan_log(text: str) -> str:
    return re.sub(r'^\d{4}-\d\d-\d\dT\S+ +', '', strip_terminal(text), flags=re.MULTILINE)


def emit(text: str, rules: scan.Rules) -> None:
    for line in strip_terminal(text).splitlines():
        print(rules.safe_label(line))


@contextmanager
def context(git: scan.Git, commits: list[str], rules: scan.Rules):
    try:
        yield
    except (Refusal, scan.InputError, OSError, ValueError, TypeError, KeyError, AttributeError) as exc:
        if isinstance(exc, Refusal) and str(exc).startswith('refused commits ['):
            raise
        names = []
        for commit in commits:
            subject = git.run('show', '-s', '--format=%s', commit, optional=True).decode('utf-8', 'replace').strip()
            names.append(commit[:12] + ' ' + subject)
        message = str(exc) if isinstance(exc, (Refusal, scan.InputError)) else 'invalid or unreadable relay input'
        raise Refusal(rules.safe_label(strip_terminal('refused commits [' + '; '.join(names) + ']: ' + message))) from None


def resolve(git: scan.Git, revision: str, optional: bool = False) -> str:
    return git.run('rev-parse', '--verify', revision + '^{commit}', optional=optional).decode().strip()


def commits_between(git: scan.Git, base: str | None, tip: str) -> list[str]:
    return git.run('rev-list', '--reverse', '--topo-order', (base + '..' if base else '') + tip).decode().splitlines()


def ancestor(git: scan.Git, base: str, tip: str) -> bool:
    return git.run('merge-base', base, tip, optional=True).decode().strip() == base


def roots(git: scan.Git, commits: list[str]) -> list[str]:
    return [commit for commit in commits if len(git.run('rev-list', '--parents', '-n', '1', commit).split()) == 1]


def run_scan(git: scan.Git, directory: Path, terms: Path, base: str | None, tip: str,
             rules: scan.Rules) -> dict:
    argv = [sys.executable, str(directory / 'scan.py'), 'range' if base else 'full',
            '--repo', str(git.repo), '--config', str(directory), '--terms-file', str(terms.resolve())]
    if base:
        argv += ['--range', base + '..' + tip]
    result = subprocess.run(argv, capture_output=True, text=True)
    stdout = strip_terminal(result.stdout)
    emit(stdout.rstrip(), rules)
    if result.stderr:
        emit(result.stderr.rstrip(), rules)
    hashes = HASH_LINE.findall(stdout)
    if result.returncode != 0 or hashes != [rules.term_hash]:
        raise Refusal('Publication Scan refused (exit ' + str(result.returncode) + ')')
    summaries = [line for line in stdout.splitlines() if line.startswith('summary:')]
    if len(summaries) != 1:
        raise Refusal('Publication Scan missing result line')
    return {'result': summaries[0], 'exit_code': result.returncode}


def export(git: scan.Git, revision: str, destination: Path, path: str | None = None) -> None:
    argv = ['archive', revision] + ([path] if path else [])
    archive = git.run(*argv)
    with tarfile.open(fileobj=io.BytesIO(archive)) as source:
        source.extractall(destination, filter='data')


def timestamp(value: str) -> datetime:
    result = datetime.fromisoformat(value.replace('Z', '+00:00'))
    if result.tzinfo is None:
        raise ValueError('timezone missing')
    return result.astimezone(timezone.utc)


def gate_summaries(source: str, rules: scan.Rules) -> list[str]:
    state = os.environ.get('AXIOM_SMT_STATE')
    if not state:
        raise Refusal('landing gates require AXIOM_SMT_STATE')
    path = Path(state) / 'landing-gates' / (source.replace(':', '-') + '.json')
    try:
        record = json.loads(path.read_text())
        gates = record['gates']
        finished = datetime.fromisoformat(record['finished'].replace('Z', '+00:00'))
        if (record['schema'] != GATE_SCHEMA or record['source_tree'] != source
                or record['passed'] is not True or not HEX_SHA.fullmatch(record['commit'])
                or finished.utcoffset() != timezone.utc.utcoffset(finished)
                or not isinstance(gates, list) or not gates):
            raise ValueError()
        summaries = []
        for gate in gates:
            if (gate['passed'] is not True or not isinstance(gate['name'], str) or not gate['name']
                    or not isinstance(gate['summary'], str) or not gate['summary']
                    or '\n' in gate['summary'] or '\r' in gate['summary']):
                raise ValueError()
            summaries.append(rules.safe_label(strip_terminal(gate['summary'])))
        return summaries
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        raise Refusal('missing, invalid or failing landing-gate summary') from None


def measurement(git: scan.Git, tip: str, source: str, tree: dict[str, str]) -> dict:
    points = []
    for path, oid in tree.items():
        if re.fullmatch(r'bench/points/[^/]+/[^/]+\.json', path):
            point = json.loads(git.blob(oid))
            if point.get('kind') == 'axiom':
                started = timestamp(point['started'])
                if not isinstance(point['solver']['source_tree'], str) or not isinstance(point['id'], str):
                    raise ValueError('invalid data point')
                points.append((started, path, point))
    if not points:
        return {}
    started, _, latest = max(points, key=lambda item: (item[0], item[1]))
    now = datetime.now(timezone.utc)
    measured = latest['solver']['source_tree'] == source
    oldest = tip
    if not measured:
        for commit in git.run('rev-list', '--first-parent', tip).decode().splitlines()[1:]:
            if source_tree.from_commit(git.repo, commit) != source:
                break
            oldest = commit
    changed = timestamp(git.run('show', '-s', '--format=%cI', oldest).decode().strip())
    age = max(0.0, (now - changed).total_seconds() / 86400) if not measured else 0.0
    return {'measured': measured, 'latest_point': {'id': latest['id'], 'started': latest['started'],
            'age_days': max(0.0, (now - started).total_seconds() / 86400)},
            'unmeasured_age_days': age, 'stale': not measured and age > STALE_DAYS}


def prepare(args: argparse.Namespace) -> tuple[Path, Path]:
    git = scan.Git(args.repo)
    tip = resolve(git, 'refs/heads/main')
    rules = require_rules(args.terms_file, [tip])
    base = resolve(git, RELAYED, optional=True) or None
    commits = commits_between(git, None if args.root else base, tip)
    with context(git, commits or [tip], rules):
        root_commits = roots(git, commits)
        if args.root:
            if len(commits) != 1 or root_commits != [tip]:
                raise Refusal('--root requires exactly one root commit on main')
            if args.byte_identity_file is None:
                raise Refusal('--root requires --byte-identity-file')
            evidence = args.byte_identity_file.read_text()
            if not evidence.strip() or list(rules.candidates(evidence)):
                raise Refusal('byte-identity evidence is empty or fails Publication Scan patterns')
            base = None
        else:
            if base is None:
                raise Refusal('relayed is missing; use prepare --root for the initial root')
            if root_commits:
                raise Refusal('range holds a root commit')
            if not ancestor(git, base, tip):
                raise Refusal('main is not a descendant of relayed')
            if not commits:
                raise Refusal('no commits after relayed')
        result = run_scan(git, HERE, args.terms_file, base, tip, rules)
        source = source_tree.from_commit(git.repo, tip)
        tree = git.tree(tip)
        gates = None
        if not args.root and any(path.startswith((GATE_DIRECTORY, LEGACY_GATE_DIRECTORY)) for path in tree):
            gates = gate_summaries(source, rules)
        renderer = next((path for path in (RENDERER, LEGACY_RENDERER) if path in tree), None)
        if renderer is not None:
            with tempfile.TemporaryDirectory(prefix='relay-render-') as temp:
                export(git, tip, Path(temp))
                rendered = subprocess.run([sys.executable, renderer, '--check'], cwd=temp,
                                          capture_output=True)
                if rendered.returncode:
                    raise Refusal('renderer check failed')
        note = {'mode': 'root' if args.root else 'range', 'base': base, 'tip': tip, 'commits': commits,
                'scan': result, 'term_list_sha256': rules.term_hash, 'gates': gates,
                'source_tree': source}
        if args.root:
            note['byte_identity'] = evidence
        note.update(measurement(git, tip, source, tree))
        args.out.mkdir(parents=True, exist_ok=True)
        stem = 'relay-' + tip[:12]
        bundle = args.out.resolve() / (stem + '.bundle')
        note_path = args.out.resolve() / (stem + '.note.json')
        git.run('bundle', 'create', str(bundle), RELAYED + '..main' if base else 'main')
        note_path.write_text(json.dumps(note, indent=2) + '\n')
        emit('prepared ' + tip + ': ' + str(len(commits)) + ' commits; ' + source, rules)
        if 'measured' in note:
            emit('latest axiom point ' + note['latest_point']['id'] + ': measured=' + str(note['measured'])
                 + '; age days=' + str(round(note['latest_point']['age_days'], 2)), rules)
            if note['stale']:
                emit('WARNING: unmeasured source_tree older than ten days; missed weekly run', rules)
        emit('bundle: ' + str(bundle) + '\nnote: ' + str(note_path), rules)
        return bundle, note_path


def push_trigger(text: str) -> bool:
    lines = text.splitlines()
    for index, line in enumerate(lines):
        match = re.match(r'^(?:on|\'on\'|"on")\s*:\s*(.*?)\s*(?:#.*)?$', line)
        if not match:
            continue
        value = match[1].split('#', 1)[0].strip()
        if value.startswith(('[', '{')):
            closer = ']' if value.startswith('[') else '}'
            for following in lines[index + 1:]:
                if value.endswith(closer):
                    break
                value += ' ' + following.split('#', 1)[0].strip()
            if not value.endswith(closer):
                raise Refusal('unsupported workflow trigger declaration')
        if value.startswith(('*', '&', '!', '|', '>')):
            raise Refusal('unsupported workflow trigger declaration')
        if value:
            return bool(re.search(r'(?:^|[\[,{\s])(?:push|\'push\'|"push")(?=\s*(?:[:,}\]]|$))', value))
        block = []
        for following in lines[index + 1:]:
            if following.strip() and not following.startswith((' ', '\t', '#')):
                break
            if following.strip() and not following.lstrip().startswith('#'):
                block.append(following)
        if not block:
            return False
        indent = min(len(row) - len(row.lstrip()) for row in block)
        return any(re.match(r'^(?:-\s*)?(?:push|\'push\'|"push")(?:\s*:|\s*(?:#.*)?$)', row[indent:])
                   for row in block if len(row) - len(row.lstrip()) == indent)
    return False


class StubActions:
    def __init__(self, path: Path):
        self.data = json.loads(path.read_text())

    def runs(self, sha: str, workflow_file: str) -> list[dict]:
        return [run for run in self.data.get('runs', {}).get(workflow_file, []) if run.get('sha', sha) == sha]

    def failed_jobs(self, run_id: int) -> list[dict]:
        return self.data.get('failed_jobs', {}).get(str(run_id), [])

    def log(self, run_id: int, job: str) -> str:
        return self.data.get('logs', {}).get(str(run_id), {}).get(job, '')


class GhActions:
    def __init__(self, remote: str):
        match = re.fullmatch(r'(?:https://github\.com/|git@github\.com:)([\w.-]+/[\w.-]+?)(?:\.git)?/?', remote)
        if not match:
            raise Refusal('gh Actions reader needs a GitHub HTTPS or SSH remote; use --actions for a local reader')
        self.repository = match[1]

    def api(self, endpoint: str) -> bytes:
        argv = ['gh', 'api', 'repos/' + self.repository + '/' + endpoint]
        job_log = re.fullmatch(r'actions/jobs/[1-9][0-9]*/logs', endpoint) is not None
        if job_log:
            argv.append('--allow-escape-sequences')
        result = subprocess.run(argv, capture_output=True)
        if result.returncode:
            error = strip_terminal((result.stdout + result.stderr).decode('utf-8', 'replace'))
            if (job_log and '--allow-escape-sequences' in error
                    and re.search(r'(?:unknown|unrecognized|unsupported|unexpected|invalid) (?:flag|option)'
                                  r'|flag provided but not defined', error, re.IGNORECASE)):
                raise Refusal('Actions job logs require gh with --allow-escape-sequences support; upgrade gh and retry')
            raise Refusal('Actions reader failed; check desktop gh access')
        return result.stdout

    def pages(self, endpoint: str, field: str) -> list[dict]:
        result = []
        page = 1
        while True:
            separator = '&' if '?' in endpoint else '?'
            rows = json.loads(self.api(endpoint + separator + 'per_page=100&page=' + str(page)))[field]
            result.extend(rows)
            if len(rows) < 100:
                return result
            page += 1

    def runs(self, sha: str, workflow_file: str) -> list[dict]:
        endpoint = 'actions/runs?head_sha=' + sha + '&event=push'
        runs = self.pages(endpoint, 'workflow_runs')
        return [run for run in runs if run.get('head_sha') == sha
                and run.get('path', '').split('@')[0] == '.github/workflows/' + workflow_file]

    def jobs(self, run_id: int) -> list[dict]:
        return self.pages('actions/runs/' + str(run_id) + '/jobs?filter=latest', 'jobs')

    def log(self, run_id: int, job: str) -> str:
        is_scan = job == 'scan'
        if is_scan:
            matches = [entry for entry in self.jobs(run_id) if entry.get('name') == 'scan']
            if len(matches) != 1:
                raise Refusal('publication scan job missing or ambiguous (job name must be scan)')
            identifier = matches[0].get('id')
            if type(identifier) is not int or identifier <= 0:
                raise Refusal('publication scan job has an invalid job id')
            job = str(identifier)
        if not re.fullmatch(r'[1-9][0-9]*', job):
            raise Refusal('Actions job log needs a numeric job id')
        text = strip_terminal(self.api('actions/jobs/' + job + '/logs').decode('utf-8', 'replace'))
        if is_scan:
            return scan_log(text)
        return text

    def failed_jobs(self, run_id: int) -> list[dict]:
        jobs = []
        for job in self.jobs(run_id):
            if job['conclusion'] not in ('success', 'skipped', 'neutral', None):
                try:
                    lines = self.log(run_id, str(job['id'])).splitlines()
                except Refusal as exc:
                    lines = ['Actions job log unavailable: ' + str(exc)]
                jobs.append({'id': 'scan' if job['name'] == 'scan' else str(job['id']),
                             'name': job['name'], 'lines': lines})
        return jobs


def wait_actions(reader, sha: str, workflows: list[str], term_hash: str, timeout: float,
                 poll: float, rules: scan.Rules) -> None:
    deadline = time.monotonic() + timeout
    while True:
        passed = set()
        for workflow in workflows:
            runs = [run for run in reader.runs(sha, workflow) if run['event'] == 'push']
            if not runs:
                continue
            run = max(runs, key=lambda item: (int(item['id']), int(item.get('run_attempt', 1))))
            if run['status'] != 'completed':
                continue
            if run['conclusion'] != 'success':
                leak = False
                for job in reader.failed_jobs(run['id']):
                    emit('failed job: ' + job['name'], rules)
                    for line in job['lines']:
                        emit(line, rules)
                    leak |= workflow == 'publication.yml' and job['id'] == 'scan'
                if leak:
                    emit('Publication Scan leak: follow ' + LEAK_PROCEDURE, rules)
                raise Refusal('push workflow failed: ' + workflow)
            if workflow == 'publication.yml':
                hashes = HASH_LINE.findall(scan_log(reader.log(run['id'], 'scan')))
                if not hashes or set(hashes) != {term_hash}:
                    raise Refusal('publication term-list hash differs or is missing')
            passed.add(workflow)
        if passed == set(workflows):
            return
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise Refusal('timeout waiting for passed push workflows: ' + ', '.join(sorted(set(workflows) - passed)))
        time.sleep(min(poll, remaining))


def push_ref(git: scan.Git, remote: str, tip: str, ref: str) -> None:
    try:
        git.run('push', remote, tip + ':' + ref)
    except scan.InputError:
        raise Refusal('non-fast-forward or remote push rejection; resolve on local main') from None


def remote_branches(git: scan.Git, remote: str) -> dict[str, str]:
    result = {}
    for line in git.run('ls-remote', '--heads', remote).decode().splitlines():
        oid, ref = line.split('\t')
        result[ref] = oid
    return result


def push(args: argparse.Namespace, reader=None) -> None:
    try:
        note = json.loads(args.note.read_text())
        tip = note['tip']
        if not isinstance(tip, str) or not HEX_SHA.fullmatch(tip):
            raise ValueError()
    except (OSError, ValueError, KeyError, TypeError):
        raise Refusal('refused commits [unavailable]: missing or invalid note tip') from None
    rules = require_rules(args.terms_file, [tip])
    with tempfile.TemporaryDirectory(prefix='relay-push-') as temporary:
        repo = Path(temporary) / 'repo'
        repo.mkdir()
        subprocess.run(['git', '-C', str(repo), 'init', '--bare', '-q', '-b', 'main'], capture_output=True, check=True)
        git = scan.Git(repo)
        with context(git, [tip], rules):
            if (note.get('base') is not None and
                    (not isinstance(note['base'], str) or not HEX_SHA.fullmatch(note['base']))):
                raise Refusal('invalid note base')
            if (not isinstance(note.get('commits'), list) or not note['commits']
                    or not all(isinstance(commit, str) and HEX_SHA.fullmatch(commit) for commit in note['commits'])):
                raise Refusal('invalid note commit list')
            resume_ref = None
            if args.resume is not None:
                if not re.fullmatch(r'relay/[0-9]+', args.resume):
                    raise Refusal('--resume requires relay/<decimal>')
                if note.get('mode') != 'range':
                    raise Refusal('--resume requires a range bundle')
                resume_ref = 'refs/heads/' + args.resume
            branches = remote_branches(git, args.remote)
            if resume_ref and branches.get(resume_ref) != tip:
                raise Refusal('resumed relay ref is missing or differs from bundle tip')
            base = branches.get('refs/heads/main')
            if base:
                git.run('fetch', '--no-tags', args.remote, 'refs/heads/main:refs/relay/base')
            git.run('bundle', 'verify', str(args.bundle.resolve()))
            heads = git.run('bundle', 'list-heads', str(args.bundle.resolve())).decode().splitlines()
            if heads != [tip + ' refs/heads/main']:
                raise Refusal('bundle tip differs from note or has extra refs')
            git.run('fetch', '--no-tags', str(args.bundle.resolve()), 'refs/heads/main:refs/heads/main')
            commits = commits_between(git, note.get('base'), tip)
            with context(git, commits or [tip], rules):
                mode = note['mode']
                if mode not in ('root', 'range'):
                    raise Refusal('invalid bundle mode')
                if commits != note['commits']:
                    raise Refusal('bundle commit list differs from note')
                if note['term_list_sha256'] != rules.term_hash:
                    raise Refusal('workstation and desktop term-list hash differ')
                if mode == 'root':
                    if branches:
                        raise Refusal('root push requires an empty remote with no branches')
                    if note.get('base') is not None or commits != [tip] or roots(git, commits) != [tip]:
                        raise Refusal('root bundle requires exactly one root commit')
                    if not isinstance(note.get('byte_identity'), str) or not note['byte_identity'].strip():
                        raise Refusal('root bundle lacks byte-identity result')
                elif not base or base != note.get('base') or not ancestor(git, base, tip):
                    raise Refusal('non-fast-forward or remote main differs from note base; resolve on local main')
                trusted = HERE
                if base and 'tools/publish/scan.py' in git.tree(base):
                    exported = Path(temporary) / 'trusted'
                    exported.mkdir()
                    export(git, base, exported, 'tools/publish')
                    trusted = exported / 'tools/publish'
                    emit('using remote main scan', rules)
                else:
                    emit('using planning scan', rules)
                run_scan(git, trusted, args.terms_file, base, tip, rules)
                diff = ['diff', '--stat', base, tip] if base else ['diff-tree', '--root', '--stat', tip]
                emit(git.run(*diff).decode('utf-8', 'replace').rstrip(), rules)
                changed = (git.run('diff', '--name-only', base, tip, '--', 'tools/publish/', '.github/') if base
                           else git.run('ls-tree', '-r', '--name-only', tip, '--', 'tools/publish/', '.github/'))
                emit('Read tools/publish/ and .github/ changes:\n' + changed.decode('utf-8', 'replace').rstrip(), rules)
                if mode == 'range':
                    if resume_ref:
                        emit('resuming ' + tip + ' from ' + resume_ref, rules)
                    else:
                        numbers = [int(ref.removeprefix('refs/heads/relay/')) for ref in branches
                                   if re.fullmatch(r'refs/heads/relay/[0-9]+', ref)]
                        relay_ref = 'refs/heads/relay/' + str(max(numbers, default=0) + 1)
                        push_ref(git, args.remote, tip, relay_ref)
                        emit('pushed ' + tip + ' to ' + relay_ref, rules)
                    workflows = sorted(Path(path).name for path, oid in git.tree(tip).items()
                                       if re.fullmatch(r'\.github/workflows/[^/]+\.ya?ml', path)
                                       and push_trigger(git.blob(oid).decode('utf-8')))
                    if workflows:
                        if reader is None:
                            reader = (StubActions(Path(args.actions[5:])) if args.actions.startswith('stub:')
                                      else GhActions(args.remote))
                        wait_actions(reader, tip, workflows, rules.term_hash, args.timeout, args.poll, rules)
                    if resume_ref and remote_branches(git, args.remote).get(resume_ref) != tip:
                        raise Refusal('resumed relay ref changed or no longer matches bundle tip')
                elif remote_branches(git, args.remote):
                    raise Refusal('root push requires an empty remote; remote changed during scan')
                push_ref(git, args.remote, tip, 'refs/heads/main')
                if remote_branches(git, args.remote).get('refs/heads/main') != tip:
                    raise Refusal('remote main does not confirm the tip; do not advance relayed')
                emit('confirmed remote main at ' + tip, rules)
                print('On the workstation, the brain may now run:\n'
                      + shlex.join(['python3', 'tools/publish/relay.py', 'advance', '--repo', '<new-repo>', tip]))


def advance(args: argparse.Namespace) -> None:
    git = scan.Git(args.repo)
    tip = resolve(git, args.sha)
    main = resolve(git, 'refs/heads/main')
    current = resolve(git, RELAYED, optional=True)
    rules = require_rules(args.terms_file, [tip]) if args.terms_file or 'DENY_TERMS' in os.environ else None
    subject = (rules.safe_label(strip_terminal(git.run('show', '-s', '--format=%s', tip).decode('utf-8', 'replace').strip()))
               if rules else '(subject withheld; no terms input)')
    def refuse(reason: str) -> None:
        raise Refusal('refused commits [' + tip[:12] + ' ' + subject + ']: ' + reason)
    if not ancestor(git, tip, main):
        refuse('advance SHA is not on local main')
    if current:
        if not ancestor(git, current, tip):
            refuse('advance SHA is not a descendant of relayed')
    elif roots(git, [tip]) != [tip]:
        refuse('initial advance must name the root commit on main')
    git.run('update-ref', RELAYED, tip, current or '0' * len(tip))
    print('relayed confirmed at ' + tip)


def nonnegative(value: str) -> float:
    number = float(value)
    if not math.isfinite(number) or number < 0:
        raise argparse.ArgumentTypeError('must be finite and nonnegative')
    return number


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(description='Prepare and relay scanned main bundles; only the brain advances relayed.')
    commands = result.add_subparsers(dest='command', required=True)
    prepare_parser = commands.add_parser('prepare', help='scan and bundle local main')
    prepare_parser.add_argument('--repo', type=Path, required=True)
    prepare_parser.add_argument('--out', type=Path, required=True)
    prepare_parser.add_argument('--terms-file', type=Path, required=True)
    prepare_parser.add_argument('--root', action='store_true')
    prepare_parser.add_argument('--byte-identity-file', type=Path)
    push_parser = commands.add_parser('push', help='scan, relay through push CI, and fast-forward remote main')
    push_parser.add_argument('--bundle', type=Path, required=True)
    push_parser.add_argument('--note', type=Path, required=True)
    push_parser.add_argument('--remote', required=True)
    push_parser.add_argument('--terms-file', type=Path, required=True)
    push_parser.add_argument('--actions', default='gh', help='gh (default) or stub:<json-file>')
    push_parser.add_argument('--resume', metavar='relay/<decimal>', help='reuse an existing relay branch at the bundle tip')
    push_parser.add_argument('--timeout', type=nonnegative, default=DEFAULT_TIMEOUT)
    push_parser.add_argument('--poll', type=nonnegative, default=DEFAULT_POLL)
    advance_parser = commands.add_parser('advance', help='brain only: record a confirmed remote main SHA locally')
    advance_parser.add_argument('--repo', type=Path, required=True)
    advance_parser.add_argument('--terms-file', type=Path, help='redact commit subjects in refusals')
    advance_parser.add_argument('sha')
    return result


def main() -> int:
    args = parser().parse_args()
    try:
        {'prepare': prepare, 'push': push, 'advance': advance}[args.command](args)
        return 0
    except (Refusal, scan.InputError) as exc:
        print(str(exc), file=sys.stderr)
        return 1 if isinstance(exc, Refusal) else 2
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError):
        print('refused commits [unavailable]: invalid or unreadable relay input', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
