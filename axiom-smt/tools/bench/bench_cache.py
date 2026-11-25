#!/usr/bin/env python3
"""Cache measured SingleQuery and incremental runs by executable and input bytes."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import uuid

import core_lease
import division_scramble
from reference_fleet import canonical, digest_file
from head_binary import environment_path

CACHE = environment_path('CACHE', optional=True)
PUBLISHED = environment_path('PUBLISHED', optional=True)
LEASE = environment_path('LEASE', optional=True)
RUN = environment_path('RUN', optional=True)
PERF = environment_path('PERF', optional=True) or shutil.which('perf')
GB = 10**9
ANSWERS = ('sat', 'unsat')
TRACK_ARGS = {'sq': ['--competition=single-query'], 'inc': ['--competition=incremental']}
SCRAMBLER = environment_path('SCRAMBLER', optional=True)
EXTRACTED = environment_path('EXTRACTED', optional=True)
SCRAMBLE_SEEDS = (2, 6, 22731074)
RESERVED_CCDS = {0}
# Strings, quoted symbols and comments must not supply commands or statuses.
TOKENS = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s();]+')


def require_environment(extra: tuple[str, ...] = ()) -> None:
    for name in ('CACHE', 'PUBLISHED', 'LEASE', 'RUN', 'SCRAMBLER', 'EXTRACTED', *extra):
        environment_path(name)


def allocator_command(lease: Path | None, *arguments: str) -> list[str]:
    lease = environment_path('LEASE', lease)
    return [sys.executable if lease.suffix == '.py' else 'bash', str(lease), *arguments]


def resolve_input(value: str | Path) -> Path:
    path = Path(value)
    if path.is_absolute():
        return path.resolve()
    name, separator, relative = str(value).partition(':')
    if not separator or name not in ('sq', 'inc'):
        raise ValueError(f'input needs an absolute path or sq:/inc: identity: {value}')
    root = environment_path('SQ_ROOT' if name == 'sq' else 'INC_ROOT').resolve()
    suffix = Path(relative)
    path = (root / suffix).resolve()
    if not relative or suffix.is_absolute() or '..' in suffix.parts or not path.is_relative_to(root):
        raise ValueError(f'input escapes its configured root: {value}')
    return path


def input_identity(value: str | Path, track: str | None = None) -> str:
    path = resolve_input(value)
    roots = [(name, environment_path(variable, optional=True))
             for name, variable in [('sq', 'SQ_ROOT'), ('inc', 'INC_ROOT')]]
    for name, root in sorted(roots, key=lambda item: len(item[1].parts) if item[1] else 0, reverse=True):
        if track and name != track:
            continue
        if root is not None and path.is_relative_to(root.resolve()):
            return f'{name}:{path.relative_to(root.resolve()).as_posix()}'
    raise ValueError(f'input is outside its configured SQ_ROOT/INC_ROOT: {value}')


def commands(text):
    depth, parts = 0, []
    for token in TOKENS.findall(text):
        if token.startswith(';'):
            continue
        if token == '(':
            depth += 1
        if depth:
            parts.append(token)
        if token == ')':
            depth -= 1
            if depth == 0:
                yield parts
                parts = []


def file_info(path):
    expected, pending, logic = [], None, None
    for parts in commands(Path(path).read_text(errors='replace')):
        if len(parts) == 4 and parts[1] == 'set-logic':
            logic = parts[2]
        if len(parts) == 5 and parts[1:3] == ['set-info', ':status']:
            pending = parts[3] if parts[3] in ANSWERS else None
        if len(parts) > 2 and parts[1] == 'reset':
            pending = None
        if len(parts) > 2 and parts[1] in ('check-sat', 'check-sat-assuming'):
            expected.append(pending)
    return {'logic': logic or 'unknown', 'expected': expected}


def published_votes(path=None):
    path = environment_path('PUBLISHED', path)
    votes = defaultdict(dict)
    with gzip.open(path, 'rt') as stream:
        for row in json.load(stream)['results']:
            answer = row['result'].lower()
            if answer in ANSWERS:
                f = row['file']
                identity = '/'.join([f['logic'], *f['family'], f['name']])
                votes[identity][row['solver']] = answer
    result = {}
    for identity, solvers in votes.items():
        counts = Counter(solvers.values())
        answer, n = counts.most_common(1)[0]
        if n > len(solvers) / 2:
            result[identity] = answer
    return result


def published_identity(path, logic):
    path = resolve_input(path)
    root = environment_path('SQ_ROOT', optional=True)
    parts = path.relative_to(root.resolve()).parts if root is not None and path.is_relative_to(root.resolve()) else path.parts
    try:
        return '/'.join(parts[parts.index(logic):])
    except ValueError:
        return ''


def reliable_rss(row):
    if row.get('logs'):
        timing = Path(row['logs']) / 'time.txt'
        if timing.is_file() and timing.read_text().startswith('Command terminated by signal'):
            return dict(row, peak_rss_kib=None)
    return row


def response(text):
    tokens = [token for token in TOKENS.findall(text) if not token.startswith(';')]
    answers, depth, prefix, aligned = [], 0, 0, True
    for token in tokens:
        if token[:1] in ('"', '|') and (len(token) < 2 or token[-1] != token[0]):
            aligned = False
            break
        if depth == 0:
            if token in (*ANSWERS, 'unknown'):
                answers.append(token)
                prefix += int(aligned)
            elif token != 'success':
                aligned = False
        if token == '(':
            depth += 1
        elif token == ')':
            depth -= 1
    return answers, aligned, prefix


def validate(row, votes):
    row = reliable_rss(row)
    clean, prefix = True, len(row['answers'])
    if row.get('logs'):
        output = Path(row['logs']) / 'stdout'
        clean = output.is_file()
        prefix = 0
        if output.is_file():
            answers, clean, prefix = response(output.read_text(errors='replace'))
            row = dict(row, answers=answers)
    completed = row.get('rc', 0) == 0
    expired = row.get('rc') in (124, 137) and row.get('wall', 0) + 0.02 >= row.get('limit', math.inf)
    response_valid = clean and (completed or (row['track'] == 'inc' and expired))
    source_sha = row.get('source_sha256', row.get('file_sha256'))
    if source_sha and digest_file(row['path']) != source_sha:
        raise ValueError(f"cached input changed: {row['path']}")
    info = file_info(row['path'])
    expected = info['expected']
    if row['track'] == 'sq':
        expected = expected[:1]
        if expected and expected[0] is None:
            expected[0] = votes.get(published_identity(row['path'], info['logic']))
    response_valid = response_valid and len(row['answers']) <= len(expected)
    checks = []
    for i, answer in enumerate(row['answers']):
        aligned = row['track'] == 'sq' and bool(expected) or i < min(prefix, len(expected))
        position = (0 if row['track'] == 'sq' else i) if aligned else None
        wanted = expected[position] if position is not None else None
        scorable = i < min(prefix, len(expected))
        conflicting = (row['track'] == 'sq' and wanted is None and answer in ANSWERS
                       and any(previous in ANSWERS and previous != answer for previous in row['answers'][:i]))
        if conflicting or (wanted and answer in ANSWERS and answer != wanted):
            verdict = 'WRONG'
        elif answer not in ANSWERS:
            verdict = 'undecided'
        elif wanted is None:
            verdict = 'unverified'
        else:
            verdict = 'correct'
        checks.append(dict(position=position, answer=answer, expected=wanted, verdict=verdict, scorable=scorable))
    return dict(row, logic=info['logic'], validation=checks,
                correct_answers=sum(c['verdict'] == 'correct' and c['scorable'] for c in checks),
                wrong=sum(c['verdict'] == 'WRONG' for c in checks), expected_count=len(expected),
                response_valid=response_valid)


def cache_key(binary_sha256, file_sha256, limit, track, arguments):
    if track not in TRACK_ARGS or not math.isfinite(limit) or limit <= 0:
        raise ValueError('invalid track or limit')
    return hashlib.sha256(canonical([binary_sha256, file_sha256, float(limit), track, arguments])).hexdigest()


def decided(row):
    checks = [c for c in row['validation'] if c.get('scorable', True)]
    return (not row['wrong'] and len(checks) == row['expected_count'] and bool(checks)
            and all(c['verdict'] in ('correct', 'unverified') for c in checks))


@contextmanager
def locked(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('a+') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        yield stream


def read_rows(path=None):
    path = environment_path('CACHE', path)
    if not path.exists():
        return []
    with path.open() as stream:
        fcntl.flock(stream, fcntl.LOCK_SH)
        return [json.loads(line) for line in stream if line.strip()]


def append(path, row):
    with locked(path) as stream:
        stream.write(json.dumps(row, sort_keys=True) + '\n')
        stream.flush()
        os.fsync(stream.fileno())


def expected_peak(rows, file_sha256):
    peaks = [r['memory_peak'] for r in rows if r['file_sha256'] == file_sha256 and r.get('memory_peak')]
    return min(30, max(peaks) * 1.5 / GB if peaks else 4)


def source_view(row, path, source_sha, preparation=None):
    result = dict(reliable_rss(row), path=str(path), source_sha256=source_sha)
    if preparation is not None:
        result.update(preparation=preparation, input_path=preparation['path'])
    if result['track'] == 'inc':
        result['correct_answers'] = validate(result, {})['correct_answers']
    return result


def select_cached(rows, paths, root):
    selected = []
    if not paths:
        raise ValueError('file list is empty')
    for path in dict.fromkeys(resolve_input(p) for p in paths):
        source_sha = digest_file(path)
        matched = {r['key']: source_view(r, path, source_sha) for r in rows
                   if r.get('source_sha256', r['file_sha256']) == source_sha}
        for track in sorted({r['track'] for r in rows}):
            prepared = prepare_input(path, track, root)
            if prepared['sha256']:
                for row in rows:
                    if row['track'] == track and row['file_sha256'] == prepared['sha256']:
                        matched[row['key']] = source_view(row, path, source_sha, prepared)
        if not matched:
            raise ValueError(f'no cached row for requested input: {path}')
        selected.extend(matched.values())
    return selected


def prepare_input(path, track, root):
    path = resolve_input(path)
    scrambler = environment_path('SCRAMBLER', SCRAMBLER)
    source_sha = digest_file(path)
    seed = SCRAMBLE_SEEDS[int(source_sha, 16) % len(SCRAMBLE_SEEDS)]
    config = dict(source_sha256=source_sha, scrambler_sha256=digest_file(scrambler),
                  seed=seed, track=track)
    key = hashlib.sha256(canonical(config)).hexdigest()
    directory = root / 'inputs'
    record_path = directory / f'{key}.json'
    with locked(root / 'locks' / f'prepare-{key}.lock'):
        if record_path.exists():
            record = json.loads(record_path.read_text())
            if record['config'] != config:
                raise ValueError('prepared input configuration changed')
            if record.get('path') and digest_file(record['path']) != record['sha256']:
                raise ValueError(f"prepared input changed: {record['path']}")
            return record
        produced, reason = division_scramble.scramble(scrambler, path, seed, incremental=track == 'inc')
        directory.mkdir(parents=True, exist_ok=True)
        target = directory / f'{key}.smt2'
        record = dict(config=config, path=None, sha256=None, failure=reason, reused_from=None)
        if produced is not None:
            source_info = file_info(path)
            temporary = target.with_suffix('.partial')
            temporary.write_bytes(produced)
            if len(file_info(temporary)['expected']) != len(source_info['expected']):
                record['failure'] = 'scrambler changed the number of checks'
                temporary.unlink()
            else:
                prepared_sha = digest_file(temporary)
                if track == 'sq':
                    logic = source_info['logic']
                    identity = published_identity(path, logic)
                    shared = environment_path('EXTRACTED', EXTRACTED) / f'scrambled-{seed}' / 'non-incremental' / identity
                    if shared.is_file() and digest_file(shared) == prepared_sha:
                        record['reused_from'] = str(shared)
                if record['reused_from']:
                    temporary.unlink()
                    target = Path(record['reused_from'])
                else:
                    os.replace(temporary, target)
                record.update(path=str(target), sha256=prepared_sha)
        partial_record = record_path.with_suffix('.partial.json')
        partial_record.write_text(json.dumps(record, sort_keys=True) + '\n')
        os.replace(partial_record, record_path)
        return record


def lease_status(lease):
    return json.loads(subprocess.run(allocator_command(lease, 'status', '--json'),
                                     check=True, capture_output=True, text=True).stdout)


@contextmanager
def on_held_block(cpus, worker, lease=None):
    physical = held_cpus(cpus, worker, lease)
    previous = os.sched_getaffinity(0)
    os.sched_setaffinity(0, {physical[0]})
    try:
        yield
    finally:
        os.sched_setaffinity(0, previous)


def hold_cores(lease, worker, cpus):
    process = subprocess.Popen(allocator_command(lease, 'hold', '--worker', worker, '--cores', cpus),
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    out, err = process.communicate()
    return process, out, err


def release_owned(lease, worker, cpus, pid):
    lease = environment_path('LEASE', lease)
    def remaining():
        return sorted({cpu for row in lease_status(lease)['cores']
                       if row.get('worker') == worker and row['state'] == 'hold' and row.get('pid') == pid
                       for cpu in row['cpus'] if cpu in cpus})
    owned = remaining()
    if owned:
        command = allocator_command(lease, 'release', '--worker', worker, '--cores', ','.join(map(str, owned)))
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode and remaining():
            raise subprocess.CalledProcessError(result.returncode, command, result.stdout, result.stderr)


@contextmanager
def whole_core_block(worker, count, lease=None):
    lease = environment_path('LEASE', lease)
    topology = [p for p in core_lease.read_topology().values() if p['ccd'] not in RESERVED_CCDS]
    if not 0 < count <= len(topology):
        raise ValueError('requested block exceeds available non-reserved physical cores')
    acquired, owner = [], None
    try:
        while not acquired:
            report = lease_status(lease)
            states = {cpu: row for row in report['cores'] for cpu in row['cpus']}
            allowed = report['config'].get('timed_ccds')
            free = [p for p in topology if (allowed is None or p['ccd'] in allowed)
                    and all(states[cpu]['state'] == 'free' for cpu in p['cpus'])]
            selected = free[:count]
            if len(selected) == count:
                cpus = ','.join(str(cpu) for p in selected for cpu in p['cpus'])
                process, out, err = hold_cores(lease, worker, cpus)
                if process.returncode == 0:
                    acquired, owner = selected, process.pid
                elif 'taken:' not in err:
                    release_owned(lease, worker, core_lease.parse_cpu_list(cpus), process.pid)
                    raise RuntimeError(err or out or 'allocator hold failed')
            if not acquired:
                time.sleep(core_lease.POLL_SECONDS)
        cpus = ','.join(str(cpu) for p in acquired for cpu in p['cpus'])
        with on_held_block(cpus, worker, lease):
            yield cpus
    finally:
        if acquired:
            release_owned(lease, worker, [cpu for p in acquired for cpu in p['cpus']], owner)


def held_cpus(text, worker, lease):
    report = lease_status(lease)
    requested = set(core_lease.parse_cpu_list(text))
    selected = []
    topology = core_lease.read_topology()
    states = {cpu: core for core in report['cores'] for cpu in core['cpus']}
    for physical in topology.values():
        if requested.intersection(physical['cpus']):
            if physical.get('ccd') in RESERVED_CCDS:
                raise ValueError('CCD 0 is reserved for gates and builds')
            for cpu in physical['cpus']:
                core = states.get(cpu, {})
                if core.get('state') != 'hold' or core.get('worker') != worker:
                    raise ValueError(f'physical core containing CPU {cpu} is not held by {worker}')
            selected.append(min(physical['cpus']))
            requested.difference_update(physical['cpus'])
    if requested or not selected:
        raise ValueError('CPU set has unknown or no physical cores')
    return selected


def measure(binary, path, limit, arguments, worker, lease, logs, peak, cpu=None):
    logs.mkdir(parents=True, exist_ok=True)
    rss = logs / 'time.txt'
    ledger = logs / 'lease.jsonl'
    runner = environment_path('RUN', RUN)
    lease = environment_path('LEASE', lease)
    command = [str(runner), 'time', '-f', '%e %M', '-o', str(rss), 'timeout', '--foreground', '-s', 'KILL',
               str(limit), str(binary), *arguments, str(path)]
    if cpu is None:
        report = lease_status(lease)
        if report['config'].get('per_thread'):
            raise ValueError('allocator uses per-thread leases; provide holds covering whole physical cores with --cpus')
        argv = allocator_command(lease, 'run', '--timed', '--worker', worker,
                                 '--expect-peak', str(peak), '--ledger', str(ledger), '--', *command)
    else:
        perf = PERF or environment_path('PERF')
        argv = core_lease.launch_argv(uuid.uuid4().hex, [cpu], 30 * GB, perf, logs, command, True)
    samples, stop = [(time.time(), os.getloadavg())], threading.Event()

    def sample():
        while not stop.is_set():
            samples.append((time.time(), os.getloadavg()))
            stop.wait(0.25)

    sampler = threading.Thread(target=sample)
    sampler.start()
    started = time.time()
    try:
        with (logs / 'stdout').open('w') as out, (logs / 'stderr').open('w') as err:
            proc = subprocess.run(argv, stdout=out, stderr=err,
                                  env=dict(os.environ, AXIOM_RUN_SCOPED='1'))
    finally:
        stop.set()
        sampler.join()
    if cpu is None:
        records = read_rows(ledger)
        if len(records) != 1:
            if proc.returncode == 143:
                raise RuntimeError(f'lease interrupted without a result; retry: {logs}')
            raise RuntimeError(f'allocator did not record one run: {logs}')
        record = records[0]
        started = record['start']
    else:
        measured = core_lease.read_json(logs / 'measure.json') or {}
        if not measured:
            if proc.returncode == 143:
                raise RuntimeError(f'lease interrupted without a result; retry: {logs}')
            raise RuntimeError(f'allocator did not record one run: {logs}')
        record = dict(rc=measured.get('rc', proc.returncode), wall_s=time.time() - started,
                      memory_peak=measured.get('peak'), worker=worker, kind='held', cpus=[cpu],
                      start=started, expected_peak=peak * GB,
                      **core_lease.parse_counters(logs / 'perf.csv'))
        core_lease.append_ledger(ledger, record)
    timing = rss.read_text().splitlines() if rss.exists() else []
    metrics = re.fullmatch(r'(\d+(?:\.\d+)?)\s+(\d+)', timing[-1]) if timing else None
    if metrics:
        wall, maxrss = float(metrics[1]), int(metrics[2])
    elif record['rc'] != 0:
        wall, maxrss = record['wall_s'], None
    else:
        raise RuntimeError(f'run did not produce resource metrics: {logs}')
    stdout = (logs / 'stdout').read_text(errors='replace')
    answers, _, _ = response(stdout)
    return dict(answers=answers, wall=wall, instructions=record['instructions'],
                peak_rss_kib=maxrss, memory_peak=record['memory_peak'] or (maxrss * 1024 if maxrss else None),
                rc=record['rc'], host_load=list(min(samples, key=lambda s: abs(s[0] - started))[1]),
                start=started, logs=str(logs), cpu=cpu)


def run_one(binary, path, limit, track, worker, cache=None, lease=None, arguments=None, cpu=None):
    cache = environment_path('CACHE', cache)
    binary, path = Path(binary).resolve(), resolve_input(path)
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError(f'binary is missing or not executable: {binary}')
    arguments = TRACK_ARGS[track] if arguments is None else arguments
    binary_sha = digest_file(binary)
    preparation = prepare_input(path, track, cache.parent)
    file_sha = preparation['sha256'] or preparation['config']['source_sha256']
    key = cache_key(binary_sha, file_sha, limit, track, arguments)
    if preparation['failure']:
        key = hashlib.sha256(canonical(['preparation-failed', key, preparation['config']])).hexdigest()
    with locked(cache.parent / 'locks' / f'{key}.lock'):
        rows = read_rows(cache)
        for row in rows:
            if row['key'] == key:
                return source_view(row, path, preparation['config']['source_sha256'], preparation)
        logs = cache.parent / 'runs' / key / uuid.uuid4().hex
        peak = expected_peak(rows, file_sha)
        row = dict(key=key, binary_sha256=binary_sha, file_sha256=file_sha, path=str(path),
                   binary=str(binary), limit=float(limit), track=track, arguments=arguments,
                   source_sha256=preparation['config']['source_sha256'], preparation=preparation,
                   input_path=preparation['path'], declared_peak_gb=peak)
        if preparation['failure']:
            row.update(answers=[], wall=0, instructions=None, peak_rss_kib=None, memory_peak=None,
                       rc=None, host_load=None, start=time.time(), logs=str(cache.parent / 'inputs'))
        else:
            row.update(measure(binary, Path(preparation['path']), limit, arguments, worker, lease,
                               logs, peak, cpu))
        row = reliable_rss(row)
        if track == 'inc':
            row['correct_answers'] = validate(row, {})['correct_answers']
        append(cache, row)
        return row


def run_files(binary, entries, worker, cache=None, lease=None, jobs=8, cpus=None, arguments=None):
    cache = environment_path('CACHE', cache)
    if jobs < 1:
        raise ValueError('jobs must be positive')
    slots = queue.Queue()
    for cpu in held_cpus(cpus, worker, lease) if cpus else [None] * jobs:
        slots.put(cpu)

    def run(entry):
        cpu = slots.get()
        try:
            return run_one(binary, entry['path'], entry['limit'], entry['track'], worker,
                           cache, lease, arguments, cpu)
        finally:
            slots.put(cpu)
    with ThreadPoolExecutor(slots.qsize()) as pool:
        return list(pool.map(run, entries))


def entries(path, limit=None, track='sq'):
    text = path.read_text()
    if path.suffix == '.json':
        values = json.loads(text)
        values = values['files'] if isinstance(values, dict) else values
    else:
        values = [dict(path=line.strip(), limit=limit, track=track) for line in text.splitlines() if line.strip()]
    return [dict(entry, path=str(resolve_input(entry['path']))) for entry in values]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    run = sub.add_parser('run')
    run.add_argument('binary', type=Path)
    run.add_argument('files', type=Path)
    run.add_argument('--limit', type=float)
    run.add_argument('--track', choices=TRACK_ARGS, default='sq')
    run.add_argument('--worker', required=True)
    run.add_argument('--cpus', help='physical cores already held by this worker')
    run.add_argument('--jobs', type=int, default=1)
    run.add_argument('--lease', type=Path, default=LEASE)
    run.add_argument('--solver-arg', action='append')
    check = sub.add_parser('validate')
    check.add_argument('--binary', type=Path)
    check.add_argument('--files', type=Path)
    check.add_argument('--published', type=Path, default=PUBLISHED)
    parser.add_argument('--cache', type=Path, default=CACHE)
    args = parser.parse_args()
    require_environment()
    args.cache = environment_path('CACHE', args.cache)
    if args.action == 'run':
        requested = entries(args.files, args.limit, args.track)
        if not requested:
            parser.error('file list is empty')
        if args.cpus:
            with on_held_block(args.cpus, args.worker, args.lease):
                rows = run_files(args.binary, requested, args.worker, args.cache, args.lease,
                                 args.jobs, args.cpus, args.solver_arg)
        else:
            with whole_core_block(args.worker, min(args.jobs, len(requested)), args.lease) as cpus:
                rows = run_files(args.binary, requested, args.worker, args.cache, args.lease,
                                 args.jobs, cpus, args.solver_arg)
    else:
        rows = read_rows(args.cache)
        if args.binary:
            rows = [r for r in rows if r['binary_sha256'] == digest_file(args.binary)]
        if args.files:
            rows = select_cached(rows, [e['path'] for e in entries(args.files)], args.cache.parent)
        votes = published_votes(args.published)
        rows = [validate(r, votes) for r in rows]
    print(json.dumps(rows, indent=2))
    if any(r.get('wrong') for r in rows):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
