#!/usr/bin/env python3
import argparse
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
import io
import json
import math
import os
from pathlib import Path
import re
import shlex
import stat
import subprocess
import sys
import tarfile
import tempfile
import time

import scan
import source_tree
import verification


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
VERIFICATION_SCRIPT = 'tools/publish/verification.py'
REPAIR_LOCAL_AGE = timedelta(hours=24)
RELAY_BRANCH = re.compile(r'relay/(full-)?([0-9]+)')
FULL_GATE_NAMES = frozenset((
    'fetch', 'fmt', 'clippy-certify', 'clippy-all', 'nextest-tool-tests',
    'test-certify', 'test-proofs-certify', 'fault-injection', 'release-default', 'release-certify',
    'prettier', 'rustfmt-tests', 'reviewed-sources', 'head-binaries', 'cross-logic',
    'instructions-default', 'instructions-certify', 'tree-inputs',
))
# gate.py --full-matrix adds these rows while hosted CI is unavailable.
MATRIX_GATE_NAMES = frozenset(('clippy-plain', 'clippy-proofs', 'clippy-proofs-certify', 'test-plain', 'test-proofs'))


class Refusal(Exception):
    pass


def complete_gates(names):
    """Every required gate once, with no unknown gate beside it."""
    return (len(names) == len(set(names))
            and FULL_GATE_NAMES <= set(names) <= FULL_GATE_NAMES | MATRIX_GATE_NAMES)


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


def gate_evidence(source: str, rules: scan.Rules, *, git: scan.Git | None = None,
                  tip: str | None = None, proof_inputs: str | None = None, repair: bool = False,
                  not_before: str | None = None, now: datetime | None = None) -> dict:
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
        if proof_inputs is not None:
            names = [gate['name'] for gate in gates]
            if not complete_gates(names):
                raise ValueError()
            if (git is None or tip is None or record.get('proof_inputs') != proof_inputs
                    or not ancestor(git, record['commit'], tip)
                    or source_tree.from_commit(git.repo, record['commit']) != source
                    or verification.proof_inputs(git.repo, record['commit']) != proof_inputs
                    or any(gate.get('skipped') or re.search(r'\bskipped\s*:', gate['summary'], re.IGNORECASE)
                           for gate in gates)):
                raise ValueError()
            clock = now or datetime.now(timezone.utc)
            if finished > clock:
                raise ValueError()
            if repair and (clock - finished > REPAIR_LOCAL_AGE
                           or (not_before is not None and finished < timestamp(not_before))):
                raise Refusal('repair requires fresh full local checks after the blocking failure')
        summaries = []
        for gate in gates:
            if (gate['passed'] is not True or not isinstance(gate['name'], str) or not gate['name']
                    or not isinstance(gate['summary'], str) or not gate['summary']
                    or '\n' in gate['summary'] or '\r' in gate['summary']):
                raise ValueError()
            summaries.append(rules.safe_label(strip_terminal(gate['summary'])))
        return {'summaries': summaries, 'commit': record['commit'], 'finished': record['finished'],
                'proof_inputs': record.get('proof_inputs')}
    except (OSError, ValueError, KeyError, TypeError, AttributeError, scan.InputError):
        raise Refusal('missing, invalid or failing landing-gate summary') from None


def gate_summaries(source: str, rules: scan.Rules) -> list[str]:
    return gate_evidence(source, rules)['summaries']


def policy_call(function, *args, **kwargs):
    try:
        return function(*args, **kwargs)
    except verification.VerificationError as error:
        raise Refusal(str(error)) from None


def repository_name(git: scan.Git) -> str:
    remote = git.run('remote', 'get-url', 'origin', optional=True).decode().strip()
    if not remote:
        raise Refusal('tiered verification requires a GitHub origin')
    return GhActions(remote).repository


def private_status_path(path: Path, repo: Path) -> Path:
    path = path.absolute()
    if any(parent.is_symlink() for parent in (path, *path.parents)):
        raise Refusal('verification status must not traverse a symlink')
    if path.is_relative_to(repo.resolve()) or path.is_relative_to(HERE.parents[1].resolve()):
        raise Refusal('verification status must stay outside the repository')
    for parent in path.parents:
        if ((parent / '.git').exists() or ((parent / 'HEAD').is_file()
                and (parent / 'objects').is_dir() and (parent / 'refs').is_dir())):
            raise Refusal('verification status must stay outside git')
    return path


def status_descriptor(path: Path) -> int:
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        details = os.fstat(descriptor)
        if (not stat.S_ISREG(details.st_mode) or details.st_uid != os.getuid()
                or stat.S_IMODE(details.st_mode) != 0o600):
            raise Refusal('verification status must be an owned regular file with mode 600')
        return descriptor
    except BaseException:
        os.close(descriptor)
        raise


def read_status(path: Path | None, repo: Path) -> dict:
    if path is None:
        raise Refusal('tiered verification requires --status-file from the desktop status command')
    path = private_status_path(path, repo)
    with os.fdopen(status_descriptor(path)) as source:
        return policy_call(verification.parse_json, source.read())


def write_status(path: Path, repo: Path, snapshot: dict) -> None:
    path = private_status_path(path, repo)
    if path.exists():
        os.close(status_descriptor(path))
    descriptor, temporary = tempfile.mkstemp(prefix=path.name + '.', dir=path.parent)
    try:
        with os.fdopen(descriptor, 'w') as target:
            os.fchmod(target.fileno(), 0o600)
            json.dump(snapshot, target, indent=2)
            target.write('\n')
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def measurement(git: scan.Git, tip: str, source: str, tree: dict[str, str]) -> dict:
    points = []
    for path, oid in tree.items():
        if re.fullmatch(r'bench/points/[^/]+/[^/]+\.json', path):
            point = json.loads(git.blob(oid))
            if point.get('kind') == 'axiom' and not point.get('scope'):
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
            if getattr(args, 'repair', False):
                raise Refusal('--repair cannot be combined with --root')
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
        if not args.root and VERIFICATION_SCRIPT in git.tree(base) and VERIFICATION_SCRIPT not in tree:
            raise Refusal('tiered verification module cannot be removed by a range relay')
        gates = None
        decision = None
        local_gates = None
        tiered = not args.root and VERIFICATION_SCRIPT in tree
        if tiered:
            snapshot = read_status(getattr(args, 'status_file', None), git.repo)
            policy_call(verification.validate_snapshot, snapshot, repository=repository_name(git), main_sha=base)
            decision = policy_call(verification.decide, git.repo, tip, snapshot, event='prepare',
                                   repair=getattr(args, 'repair', False))
            local_gates = gate_evidence(source, rules, git=git, tip=tip,
                proof_inputs=decision['proof_inputs'], repair=decision['repair'],
                not_before=decision.get('blocking_failed_at'))
            gates = local_gates.pop('summaries')
        elif getattr(args, 'repair', False):
            raise Refusal('repair requires the tiered verification feature')
        if not args.root and any(path.startswith((GATE_DIRECTORY, LEGACY_GATE_DIRECTORY)) for path in tree):
            if not tiered:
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
        if decision is not None:
            note['verification'] = decision
            note['local_gates'] = local_gates
        note.update(measurement(git, tip, source, tree))
        args.out.mkdir(parents=True, exist_ok=True)
        stem = 'relay-' + tip[:12]
        bundle = args.out.resolve() / (stem + '.bundle')
        note_path = args.out.resolve() / (stem + '.note.json')
        git.run('bundle', 'create', str(bundle), RELAYED + '..main' if base else 'main')
        note_path.write_text(json.dumps(note, indent=2) + '\n')
        emit('prepared ' + tip + ': ' + str(len(commits)) + ' commits; ' + source, rules)
        if decision is not None:
            label = 'repair relay; full verification required' if decision['repair'] else decision['mode'] + ' verification'
            if decision['mode'] == 'reuse':
                label += '; reused from ' + decision['proof']['sha']
            emit(label, rules)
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
        self.repository = self.data.get('repository')

    def api(self, endpoint: str) -> bytes:
        try:
            return json.dumps(self.data['api'][endpoint]).encode()
        except KeyError:
            raise Refusal('stub Actions response is missing') from None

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
                 poll: float, rules: scan.Rules, *, branch: str | None = None) -> dict[str, dict]:
    deadline = time.monotonic() + timeout
    while True:
        passed = {}
        for workflow in workflows:
            runs = [run for run in reader.runs(sha, workflow) if run['event'] == 'push'
                    and (branch is None or run.get('head_branch') == branch)]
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
            passed[workflow] = run
        if set(passed) == set(workflows):
            return passed
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise Refusal('timeout waiting for passed push workflows: ' + ', '.join(sorted(set(workflows) - set(passed))))
        time.sleep(min(poll, remaining))


def actions_reader(remote: str, actions: str):
    return StubActions(Path(actions[5:])) if actions.startswith('stub:') else GhActions(remote)


def status(args: argparse.Namespace, reader=None) -> None:
    git = scan.Git(args.repo)
    remote = args.remote or git.run('remote', 'get-url', 'origin').decode().strip()
    reader = reader or actions_reader(remote, args.actions)
    repository = reader.repository or getattr(args, 'repository', None)
    if not repository:
        raise Refusal('status reader requires a repository identity')
    main = remote_branches(git, remote).get('refs/heads/main')
    if main is None:
        raise Refusal('verification status requires remote main')
    snapshot = policy_call(verification.collect, reader, repository, main)
    policy_call(verification.validate_snapshot, snapshot, repository=repository, main_sha=main)
    write_status(args.out, git.repo, snapshot)
    print('verification status captured for remote main ' + main)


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


def local_note_evidence(git: scan.Git, tip: str, note: dict, decision: dict,
                        *, blocking_failed_at: str | None = None, now: datetime | None = None) -> None:
    local = note.get('local_gates')
    if not isinstance(local, dict) or set(local) != {'commit', 'finished', 'proof_inputs'}:
        raise Refusal('tiered note lacks bound full local gate evidence')
    commit = local['commit']
    if (not isinstance(commit, str) or not HEX_SHA.fullmatch(commit)
            or not ancestor(git, commit, tip)
            or source_tree.from_commit(git.repo, commit) != decision['source_tree']
            or verification.proof_inputs(git.repo, commit) != decision['proof_inputs']
            or local['proof_inputs'] != decision['proof_inputs']):
        raise Refusal('local gate evidence differs from the bundled inputs')
    finished = timestamp(local['finished'])
    clock = now or datetime.now(timezone.utc)
    if finished > clock:
        raise Refusal('local gate evidence is from the future')
    summaries = note.get('gates')
    if not isinstance(summaries, list) or any(not isinstance(summary, str) for summary in summaries):
        raise Refusal('tiered note requires every full local gate')
    names = [summary.split(' OK', 1)[0] for summary in summaries]
    if not complete_gates(names):
        raise Refusal('tiered note requires every full local gate')
    if any(not (summary == name + ' OK' or summary.startswith(name + ' OK '))
           or '\n' in summary or '\r' in summary or 'skipped:' in summary.casefold()
           for name, summary in zip(names, summaries)):
        raise Refusal('tiered note requires passing, unskipped full local gates')
    if decision['repair'] and (clock - finished > REPAIR_LOCAL_AGE
            or (blocking_failed_at is not None and finished < timestamp(blocking_failed_at))):
        raise Refusal('repair requires fresh full local checks after the blocking failure')


def live_status(reader, main_sha: str, *, run_id: int | None = None) -> dict:
    repository = getattr(reader, 'repository', None)
    if not repository:
        raise Refusal('tiered verification requires an identified Actions reader')
    snapshot = policy_call(verification.collect, reader, repository, main_sha, run_id=run_id)
    policy_call(verification.validate_snapshot, snapshot, repository=repository, main_sha=main_sha)
    return snapshot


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
                if not RELAY_BRANCH.fullmatch(args.resume):
                    raise Refusal('--resume requires relay/<decimal> or relay/full-<decimal>')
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
                tree = git.tree(tip)
                if (mode == 'range' and base and VERIFICATION_SCRIPT in git.tree(base)
                        and VERIFICATION_SCRIPT not in tree):
                    raise Refusal('tiered verification module cannot be removed by a range relay')
                tiered = mode == 'range' and VERIFICATION_SCRIPT in tree
                decision = note.get('verification')
                if tiered:
                    policy_call(verification.validate_decision, git.repo, tip, decision)
                    if note.get('source_tree') != decision['source_tree']:
                        raise Refusal('verification note source_tree differs from bundle')
                    local_note_evidence(git, tip, note, decision,
                                        blocking_failed_at=decision.get('blocking_failed_at'))
                elif decision is not None:
                    raise Refusal('verification note differs from the bundled feature')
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
                    if tiered:
                        reader = reader or actions_reader(args.remote, args.actions)
                        snapshot = live_status(reader, base)
                        current = policy_call(verification.decide, git.repo, tip, snapshot, event='prepare',
                                              repair=decision['repair'])
                        local_note_evidence(git, tip, note, decision,
                                            blocking_failed_at=current.get('blocking_failed_at'))
                    relay_ref = resume_ref
                    if resume_ref:
                        full_ref = RELAY_BRANCH.fullmatch(args.resume).group(1) is not None
                        if tiered and full_ref != (decision['mode'] == 'full'):
                            raise Refusal('resumed relay ref differs from the note verification mode')
                        emit('resuming ' + tip + ' from ' + resume_ref, rules)
                    else:
                        numbers = [int(match.group(2)) for ref in branches
                                   if (match := RELAY_BRANCH.fullmatch(ref.removeprefix('refs/heads/')))]
                        prefix = 'full-' if tiered and decision['mode'] == 'full' else ''
                        relay_ref = 'refs/heads/relay/' + prefix + str(max(numbers, default=0) + 1)
                        push_ref(git, args.remote, tip, relay_ref)
                        emit('pushed ' + tip + ' to ' + relay_ref, rules)
                    workflows = sorted(Path(path).name for path, oid in git.tree(tip).items()
                                       if re.fullmatch(r'\.github/workflows/[^/]+\.ya?ml', path)
                                       and push_trigger(git.blob(oid).decode('utf-8')))
                    if workflows:
                        if reader is None:
                            reader = actions_reader(args.remote, args.actions)
                        selected = wait_actions(reader, tip, workflows, rules.term_hash, args.timeout, args.poll, rules,
                                                branch=relay_ref.removeprefix('refs/heads/') if tiered else None)
                    else:
                        selected = {}
                    if resume_ref and remote_branches(git, args.remote).get(resume_ref) != tip:
                        raise Refusal('resumed relay ref changed or no longer matches bundle tip')
                    if tiered:
                        if 'ci.yml' not in selected:
                            raise Refusal('tiered relay requires its CI push run')
                        current_refs = remote_branches(git, args.remote)
                        if current_refs.get(relay_ref) != tip:
                            raise Refusal('relay ref changed or no longer matches bundle tip')
                        if current_refs.get('refs/heads/main') != base:
                            raise Refusal('remote main changed before final verification')
                        snapshot = live_status(reader, base, run_id=selected['ci.yml']['id'])
                        branch = relay_ref.removeprefix('refs/heads/')
                        actual = policy_call(verification.require_ci_run, snapshot, git.repo, tip,
                            run_id=selected['ci.yml']['id'], run_attempt=selected['ci.yml'].get('run_attempt', 1),
                            branch=branch)
                        if decision['mode'] == 'full' and actual['mode'] != 'full':
                            raise Refusal('full relay note cannot advance on reused CI')
                        if decision['repair']:
                            policy_call(verification.require_full, snapshot, git.repo, tip,
                                run_id=selected['ci.yml']['id'], run_attempt=selected['ci.yml'].get('run_attempt', 1),
                                branch=branch)
                        current = policy_call(verification.decide, git.repo, tip, snapshot, event='prepare')
                        if decision['mode'] == 'reuse' and current['mode'] != 'reuse' and actual['mode'] != 'full':
                            raise Refusal('reused CI no longer has a current full proof')
                        current_refs = remote_branches(git, args.remote)
                        if current_refs.get(relay_ref) != tip:
                            raise Refusal('relay ref changed during final verification')
                        if current_refs.get('refs/heads/main') != base:
                            raise Refusal('remote main changed during final verification')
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
    prepare_parser.add_argument('--status-file', type=Path, help='private desktop verification snapshot, at most 15 minutes old')
    prepare_parser.add_argument('--repair', action='store_true', help='require fresh local and full hosted verification to repair red or stale status')
    push_parser = commands.add_parser('push', help='scan, relay through push CI, and fast-forward remote main')
    push_parser.add_argument('--bundle', type=Path, required=True)
    push_parser.add_argument('--note', type=Path, required=True)
    push_parser.add_argument('--remote', required=True)
    push_parser.add_argument('--terms-file', type=Path, required=True)
    push_parser.add_argument('--actions', default='gh', help='gh (default) or stub:<json-file>')
    push_parser.add_argument('--resume', metavar='relay/[full-]<decimal>', help='reuse an existing relay branch at the bundle tip')
    push_parser.add_argument('--timeout', type=nonnegative, default=DEFAULT_TIMEOUT)
    push_parser.add_argument('--poll', type=nonnegative, default=DEFAULT_POLL)
    status_parser = commands.add_parser('status', help='desktop only: export fresh read-only verification status')
    status_parser.add_argument('--repo', type=Path, required=True)
    status_parser.add_argument('--remote', help='GitHub remote URL; defaults to the checkout origin')
    status_parser.add_argument('--repository', help='repository identity for a local stub reader')
    status_parser.add_argument('--actions', default='gh', help='gh (default) or stub:<json-file>')
    status_parser.add_argument('--out', type=Path, required=True)
    advance_parser = commands.add_parser('advance', help='brain only: record a confirmed remote main SHA locally')
    advance_parser.add_argument('--repo', type=Path, required=True)
    advance_parser.add_argument('--terms-file', type=Path, help='redact commit subjects in refusals')
    advance_parser.add_argument('sha')
    return result


def main() -> int:
    args = parser().parse_args()
    try:
        {'prepare': prepare, 'push': push, 'status': status, 'advance': advance}[args.command](args)
        return 0
    except (Refusal, scan.InputError) as exc:
        print(str(exc), file=sys.stderr)
        return 1 if isinstance(exc, Refusal) else 2
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError):
        print('refused commits [unavailable]: invalid or unreadable relay input', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
