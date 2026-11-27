#!/usr/bin/env python3
"""Seed, warm and freeze a division-weighted batch from locally available files."""

import argparse
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import random
import shutil
import sqlite3
import time
from itertools import islice

import bench_cache as cache
from materialize_2026_selection import extract_archive

UNIVERSE = cache.environment_path('UNIVERSE', optional=True)
SQ_ROOT = cache.environment_path('SQ_ROOT', optional=True)
INC_ROOT = cache.environment_path('INC_ROOT', optional=True)
HERE = Path(__file__).resolve().parent
COUNTS = {'decided': 250, 'undecided': 150, 'incremental': 50, 'fresh': 100}
FRESH_POOL_SIZE = COUNTS['fresh'] + 1
ARCHIVES = cache.environment_path('ARCHIVES', optional=True)
SAMPLE_ROOT = cache.environment_path('SAMPLE_ROOT', optional=True)
PREPARE_COUNT = 128


def materialize(identities, metadata, destination):
    by_archive, paths = defaultdict(dict), {}
    sq_root = cache.environment_path('SQ_ROOT', SQ_ROOT)
    inc_root = cache.environment_path('INC_ROOT', INC_ROOT)
    sample_root = cache.environment_path('SAMPLE_ROOT', SAMPLE_ROOT)

    def retain(identity, source):
        collection, *tail = Path(identity).parts
        target = (sq_root if collection == 'non-incremental' else inc_root) / Path(*tail)
        expected = metadata[identity] or cache.digest_file(source)
        with cache.locked(destination / 'locks' / f"input-{hashlib.sha256(identity.encode()).hexdigest()}.lock"):
            if target.exists():
                if cache.digest_file(target) != expected:
                    raise ValueError(f'universe hash mismatch: {identity}')
            elif source != target:
                target.parent.mkdir(parents=True, exist_ok=True)
                temporary = target.with_suffix(target.suffix + '.partial')
                shutil.copyfile(source, temporary)
                if cache.digest_file(temporary) != expected:
                    raise ValueError(f'universe hash mismatch: {identity}')
                temporary.replace(target)
        paths[identity] = target

    for identity in identities:
        collection, logic, *tail = Path(identity).parts
        candidates = [destination / 'inputs' / identity, sample_root / identity]
        if collection == 'non-incremental':
            candidates.append(sq_root / logic / Path(*tail))
        else:
            candidates.append(inc_root / logic / Path(*tail))
        found = next((p for p in candidates if p.is_file() and cache.digest_file(p) == metadata[identity]), None)
        if found:
            retain(identity, found)
        else:
            by_archive[(collection, logic)][identity] = None
            paths[identity] = destination / 'inputs' / identity
    for (collection, logic), keys in by_archive.items():
        with cache.locked(destination / 'locks' / f'{collection}-{logic}.lock'):
            extract_archive(cache.environment_path('ARCHIVES', ARCHIVES) / collection / f'{logic}.tar.zst', keys, destination)
            for identity, record in keys.items():
                if metadata[identity] and record['sha256'] != metadata[identity]:
                    raise ValueError(f'universe hash mismatch: {identity}')
                retain(identity, destination / 'inputs' / identity)
    return paths


def weighted_order(groups, weights, seed):
    rng = random.Random(seed)
    queues = {logic: sorted(values) for logic, values in sorted(groups.items()) if values}
    for values in queues.values():
        rng.shuffle(values)
    while queues:
        logic = rng.choices(list(queues), [weights.get(l, 1) for l in queues])[0]
        yield logic, queues[logic].pop()
        if not queues[logic]:
            del queues[logic]


def draw(rows, n, weights, seed):
    groups = defaultdict(list)
    by_path = {}
    for row in rows:
        groups[row['logic']].append(row['path'])
        by_path[row['path']] = row
    n = min(n, len(by_path))
    keys = sorted(groups, key=lambda logic: (-weights.get(logic, 1), logic))
    quotas = {logic: int(index < n) for index, logic in enumerate(keys)}
    remaining = n - sum(quotas.values())
    while remaining:
        active = [logic for logic in keys if quotas[logic] < len(groups[logic])]
        total = sum(weights.get(logic, 1) for logic in active)
        shares = {logic: remaining * weights.get(logic, 1) / total for logic in active}
        for logic in active:
            added = min(int(shares[logic]), len(groups[logic]) - quotas[logic])
            quotas[logic] += added
            remaining -= added
        for logic in sorted(active, key=lambda logic: (-(shares[logic] % 1), logic)):
            if remaining and quotas[logic] < len(groups[logic]):
                quotas[logic] += 1
                remaining -= 1
    rng = random.Random(seed)
    selected = []
    for logic in sorted(groups):
        paths = sorted(groups[logic])
        rng.shuffle(paths)
        selected.extend(by_path[path] for path in paths[:quotas[logic]])
    return selected


def write_manifest(path, files, **metadata):
    path.parent.mkdir(parents=True, exist_ok=True)
    files = [dict(entry, path=cache.input_identity(entry['path'], entry['track'])) for entry in files]
    if 'preparation_failures' in metadata:
        metadata['preparation_failures'] = [dict(entry, path=cache.input_identity(entry['path']))
                                          for entry in metadata['preparation_failures']]
    path.write_text(json.dumps(dict(metadata, files=files), indent=2) + '\n')


def fresh_draw(pool, seed, weights, n=100):
    return draw(pool, n, weights, seed)


def incremental_selection(rows, n, weights, seed, root):
    failures = []
    while len(rows) >= n:
        selected = draw(rows, n, weights, seed)
        failed = set()
        for entry in selected:
            prepared = cache.prepare_input(Path(entry['path']), 'inc', root)
            if prepared['failure']:
                failed.add(entry['path'])
                failures.append(dict(path=entry['path'], reason=prepared['failure']))
        if not failed:
            return selected, failures
        rows = [entry for entry in rows if entry['path'] not in failed]
    raise RuntimeError('available prepared histories cannot fill the requested batch')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sq-binary', type=Path, required=True)
    parser.add_argument('--inc-binary', type=Path, required=True)
    parser.add_argument('--worker', required=True)
    parser.add_argument('--jobs', type=int, default=8)
    parser.add_argument('--cpus')
    parser.add_argument('--seed', default='batch-2026-10-5d18e6e55')
    parser.add_argument('--fresh-seed', default=time.strftime('%Y-%m-%d'))
    parser.add_argument('--output', type=Path, default=HERE / 'sets/batch-2026-10')
    parser.add_argument('--cache', type=Path, default=cache.CACHE)
    parser.add_argument('--lease', type=Path, default=cache.LEASE)
    args = parser.parse_args()
    cache.require_environment(('UNIVERSE', 'SQ_ROOT', 'INC_ROOT', 'ARCHIVES', 'SAMPLE_ROOT'))
    args.cache = cache.environment_path('CACHE', args.cache)
    args.lease = cache.environment_path('LEASE', args.lease)
    started = time.monotonic()
    existing_keys = {r['key'] for r in cache.read_rows(args.cache)}
    measured = {}
    with gzip.open(cache.environment_path('PUBLISHED', cache.PUBLISHED), 'rt') as stream:
        competed = {r['file']['logic'] for r in json.load(stream)['results']}
    with sqlite3.connect(f"file:{cache.environment_path('UNIVERSE', UNIVERSE)}?mode=ro", uri=True) as db:
        population = db.execute("select path,logic,sha256 from files where collection='non-incremental'").fetchall()
    groups, metadata = defaultdict(list), {}
    for identity, logic, sha256 in population:
        if logic in competed:
            groups[logic].append(identity)
            metadata[identity] = sha256
    weights = {logic: len(paths) for logic, paths in groups.items()}
    votes = cache.published_votes()
    decided, undecided, preparation_failures = [], [], []
    order = iter(weighted_order(groups, weights, args.seed))
    prepared = iter(())
    while len(decided) < COUNTS['decided'] or len(undecided) < COUNTS['undecided'] + FRESH_POOL_SIZE:
        chunk = []
        for _ in range(PREPARE_COUNT):
            try:
                logic, path = next(prepared)
            except StopIteration:
                candidates = list(islice(order, PREPARE_COUNT))
                if not candidates:
                    break
                paths = materialize([identity for _, identity in candidates], metadata, args.cache.parent / 'corpus')
                prepared = iter((logic, paths[identity]) for logic, identity in candidates)
                logic, path = next(prepared)
            chunk.append(dict(path=str(path), logic=logic, track='sq', limit=1200))
        if not chunk:
            raise RuntimeError('available files cannot fill the requested batch')
        rows = cache.run_files(args.sq_binary, chunk, args.worker, args.cache, args.lease,
                               args.jobs, args.cpus)
        for entry, row in zip(chunk, rows):
            measured[row['key']] = row
            if row.get('preparation', {}).get('failure'):
                preparation_failures.append(dict(path=entry['path'], reason=row['preparation']['failure']))
                continue
            checked = cache.validate(row, votes)
            if checked['wrong']:
                raise RuntimeError(f"baseline contradiction: {entry['path']}")
            if cache.decided(checked):
                decided.append(dict(entry, limit=max(60, 2 * row['wall']), baseline_key=row['key']))
            else:
                undecided.append(dict(entry, baseline_key=row['key']))
        print(json.dumps(dict(screened=len(decided) + len(undecided), decided=len(decided),
                              undecided=len(undecided))), flush=True)
    selected_d = draw(decided, COUNTS['decided'], weights, args.seed + '-decided')
    selected_u = draw(undecided, COUNTS['undecided'], weights, args.seed + '-undecided')
    used = {r['path'] for r in selected_u}
    remaining = [r for r in undecided if r['path'] not in used]
    inc_groups = {p.name: list(p.rglob('*.smt2')) for p in cache.environment_path('INC_ROOT', INC_ROOT).iterdir() if p.is_dir()}
    inc_weights = {l: len(paths) for l, paths in inc_groups.items()}
    inc_rows = [dict(path=str(path), logic=logic, track='inc', limit=60)
                for logic, paths in inc_groups.items() for path in paths]
    selected_i, inc_failures = incremental_selection(
        inc_rows, COUNTS['incremental'], inc_weights, args.seed + '-inc', args.cache.parent)
    preparation_failures.extend(inc_failures)
    files = selected_d + selected_u + selected_i
    metadata = dict(seed=args.seed, main='5d18e6e55', division_weights=weights,
                    counts={k: len(v) for k, v in [('decided', selected_d), ('undecided', selected_u),
                                                  ('incremental', selected_i)]},
                    screened=dict(decided=len(decided), undecided=len(undecided)))
    metadata['preparation_failures'] = preparation_failures
    write_manifest(args.output / 'batch.json', files, **metadata)
    write_manifest(args.output / 'fresh-pool.json', remaining, seed=args.seed, division_weights=weights)
    write_manifest(args.output / 'fresh.json', fresh_draw(remaining, args.fresh_seed, weights), seed=args.fresh_seed)
    for binary, selected in [(args.sq_binary, selected_d), (args.inc_binary, selected_i)]:
        for row in cache.run_files(binary, selected, args.worker, args.cache, args.lease, args.jobs, args.cpus):
            measured[row['key']] = row
    new_rows = [r for key, r in measured.items() if key not in existing_keys]
    metadata['warmup'] = dict(thread_hours=sum(r['wall'] for r in measured.values()) / 3600,
                              new_thread_hours=sum(r['wall'] for r in new_rows) / 3600,
                              wall_seconds=time.monotonic() - started,
                              new_runs=len(new_rows), jobs=args.jobs, cpus=args.cpus)
    write_manifest(args.output / 'batch.json', files, **metadata)
    print(json.dumps(metadata['warmup']), flush=True)


if __name__ == '__main__':
    main()
