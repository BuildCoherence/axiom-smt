#!/usr/bin/env python3
"""Compare main and train on the fixed batch, using content-addressed run rows."""

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

import bench_cache as cache
from bench_cache import decided
import head_binary
import batch_set

HERE = Path(__file__).resolve().parent
DEFAULT_SET = HERE / 'sets/batch-2026-10/batch.json'
ROOT = HERE.parents[2]


def geomean(ratios):
    return math.exp(sum(math.log(r) for r in ratios) / len(ratios)) if ratios else None


def compare(main, train):
    if len(main) != len(train):
        raise ValueError('arms have different lengths')
    logics = defaultdict(lambda: dict(files=0, main=0, train=0, gained=0, lost=0))
    changed, instruction_ratios, wall_ratios = [], [], []
    missing, wrong, unverified = [], 0, 0
    inc_answers = dict(main=0, train=0, gained=0, lost=0)
    preparation_failures = []
    for a, b in zip(main, train):
        if (a['file_sha256'], a['limit'], a['track'], a['arguments']) != (
                b['file_sha256'], b['limit'], b['track'], b['arguments']):
            raise ValueError('arms are not paired')
        left, right = decided(a), decided(b)
        logic = ('inc:' if a['track'] == 'inc' else '') + a['logic']
        stats = logics[logic]
        if b.get('preparation', {}).get('failure'):
            preparation_failures.append(dict(path=b['path'], reason=b['preparation']['failure']))
        old_score, new_score = int(left), int(right)
        gain, loss = int(right and not left), int(left and not right)
        wrong += a['wrong'] + b['wrong']
        positions = []
        for result in (a, b):
            by_position = {}
            for check in result['validation']:
                if check['position'] is not None:
                    by_position.setdefault(check['position'], check)
            positions.append(by_position)
        for index in positions[0].keys() & positions[1].keys():
            before, after = a['answers'][index], b['answers'][index]
            if before in cache.ANSWERS and after in cache.ANSWERS and before != after:
                if all(p[index]['verdict'] != 'WRONG' for p in positions):
                    wrong += 1
        unverified += sum(c['verdict'] == 'unverified' for c in b['validation'])
        if a['track'] == 'inc':
            old = {c['position'] for c in a['validation'] if c['verdict'] == 'correct' and c.get('scorable', True)}
            new = {c['position'] for c in b['validation'] if c['verdict'] == 'correct' and c.get('scorable', True)}
            old_score, new_score = len(old), len(new)
            gain = len(new - old)
            loss = len(old - new)
            for field, delta in [('main', old_score), ('train', new_score), ('gained', gain), ('lost', loss)]:
                inc_answers[field] += delta
        for field, delta in [('files', 1), ('main', old_score), ('train', new_score),
                             ('gained', gain), ('lost', loss)]:
            stats[field] += delta
        if a['answers'] != b['answers'] or left != right or gain or loss:
            changed.append(dict(path=b['path'], track=b['track'], limit=b['limit'],
                                main=a['answers'], train=b['answers'],
                                gained=gain, lost=loss))
        if left and right:
            if a.get('instructions', 0) and b.get('instructions', 0):
                instruction_ratios.append(b['instructions'] / a['instructions'])
            else:
                missing.append(b['path'])
            if a['wall'] > 0 and b['wall'] > 0:
                wall_ratios.append(b['wall'] / a['wall'])
    gained = sum(v['gained'] for v in logics.values())
    lost = sum(v['lost'] for v in logics.values())
    instructions = geomean(instruction_ratios)
    criteria = dict(wrong=wrong == 0, net_decided=gained >= lost,
                    per_logic=all(v['train'] - v['main'] >= -0.01 * v['files'] for v in logics.values()),
                    instructions=not missing and instructions is not None and instructions <= 1.02)
    return dict(wrong=wrong, unverified=unverified, per_logic=dict(sorted(logics.items())),
                gained=gained, lost=lost, instruction_geomean=instructions,
                instruction_pairs=len(instruction_ratios), missing_instructions=missing,
                wall_geomean=geomean(wall_ratios), wall_pairs=len(wall_ratios),
                changed=changed, incremental_answers=inc_answers,
                preparation_failures=preparation_failures,
                criteria=criteria, accepted=all(criteria.values()))


def binary(ref, mode, worker, lease, root=ROOT):
    source_root = Path(ref) if Path(ref).is_absolute() else root
    commit = None if Path(ref).is_absolute() else ref
    inputs = head_binary.source_inputs(source_root, commit)
    key = head_binary.source_key(inputs, mode)
    head_cache = head_binary.environment_path('HEAD_CACHE', head_binary.CACHE)
    found = head_binary.verified_binary(head_cache, key)
    if found:
        return found
    command = cache.allocator_command(lease, 'run', '--untimed', '--cores', '2', '--worker', worker,
               '--limit', '3600', '--', str(head_binary.environment_path('RUN', cache.RUN)), 'python3', str(Path(__file__).resolve()),
               '_build', str(source_root), commit or '', mode)
    return Path(subprocess.run(command, check=True, capture_output=True, text=True).stdout.strip())


def run_arm(ref, files, args, votes):
    rows = {}
    for track, mode in [('sq', 'certify'), ('inc', 'default')]:
        selected = [entry for entry in files if entry['track'] == track]
        if selected:
            executable = binary(ref, mode, args.worker, args.lease)
            results = cache.run_files(executable, selected, args.worker, args.cache,
                                      args.lease, args.jobs, args.cpus)
            for entry, row in zip(selected, results):
                rows[(entry['path'], entry['track'], entry['limit'])] = cache.validate(row, votes)
    return [rows[(e['path'], e['track'], e['limit'])] for e in files]


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '_build':
        root, commit, mode = sys.argv[2:]
        inputs = head_binary.source_inputs(Path(root), commit or None)
        print(head_binary.build(head_binary.environment_path('HEAD_CACHE', head_binary.CACHE), inputs, mode,
                                ','.join(map(str, sorted(os.sched_getaffinity(0)))), 3500, 16000000))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('main_ref', help='Git ref, or absolute source tree path')
    parser.add_argument('train_ref', help='Git ref, or absolute source tree path')
    parser.add_argument('--unit', action='append', default=[], metavar='NAME=REF')
    parser.add_argument('--set', type=Path, default=DEFAULT_SET)
    parser.add_argument('--fresh', type=Path, help='separate report-only fresh draw manifest')
    parser.add_argument('--fresh-seed', default=datetime.now(timezone.utc).isoformat())
    parser.add_argument('--worker', required=True)
    parser.add_argument('--jobs', type=int, default=8)
    parser.add_argument('--cpus', help='CPU set already held by this worker')
    parser.add_argument('--cache', type=Path, default=cache.CACHE)
    parser.add_argument('--lease', type=Path, default=cache.LEASE)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    cache.require_environment(('HEAD_CACHE', 'SQ_ROOT', 'INC_ROOT', 'UNIVERSE', 'ARCHIVES', 'SAMPLE_ROOT'))
    args.cache = head_binary.environment_path('CACHE', args.cache)
    args.lease = head_binary.environment_path('LEASE', args.lease)
    files = cache.entries(args.set)
    modes = {'sq': 'certify', 'inc': 'default'}
    for ref in (args.main_ref, args.train_ref):
        for track in sorted({e['track'] for e in files}):
            binary(ref, modes[track], args.worker, args.lease)
    if args.cpus:
        with cache.on_held_block(args.cpus, args.worker, args.lease):
            execute_batch(args)
    else:
        with cache.whole_core_block(args.worker, args.jobs, args.lease) as cpus:
            args.cpus = cpus
            execute_batch(args)


def execute_batch(args):
    files = cache.entries(args.set)
    votes = cache.published_votes()
    started = time.monotonic()
    existing_keys = {r['key'] for r in cache.read_rows(args.cache)}
    base = run_arm(args.main_ref, files, args, votes)
    train = run_arm(args.train_ref, files, args, votes)
    all_rows = base + train
    report = compare(base, train)
    report.update(main=args.main_ref, train=args.train_ref, units={},
                  date=datetime.now(timezone.utc).isoformat(), set=str(args.set))
    changed = {(r['path'], r['track'], r['limit']) for r in report['changed']}
    selected = [e for e in files if (e['path'], e['track'], e['limit']) in changed]
    selected_base = [r for e, r in zip(files, base) if (e['path'], e['track'], e['limit']) in changed]
    for unit in args.unit:
        name, ref = unit.split('=', 1)
        results = run_arm(ref, selected, args, votes)
        all_rows.extend(results)
        attribution = compare(selected_base, results)
        report['wrong'] += attribution['wrong']
        report['units'][name] = dict(ref=ref, **{
            key: attribution[key] for key in ('wrong', 'gained', 'lost', 'per_logic', 'changed', 'incremental_answers')})
    report['fresh_draw_delta'] = None
    pool_path = args.set.parent / 'fresh-pool.json'
    if args.fresh or pool_path.exists():
        pool = json.loads(pool_path.read_text()) if not args.fresh else None
        fresh = cache.entries(args.fresh) if args.fresh else batch_set.fresh_draw(
            pool['files'], args.fresh_seed, pool['division_weights'])
        fresh = [dict(entry, path=str(cache.resolve_input(entry['path']))) for entry in fresh]
        report['fresh_seed'] = args.fresh_seed
        report['fresh_files'] = fresh
        fresh_base = run_arm(args.main_ref, fresh, args, votes)
        fresh_train = run_arm(args.train_ref, fresh, args, votes)
        all_rows.extend(fresh_base + fresh_train)
        report['fresh_draw'] = compare(fresh_base, fresh_train)
        report['wrong'] += report['fresh_draw']['wrong']
        report['fresh_draw_delta'] = report['fresh_draw']['gained'] - report['fresh_draw']['lost']
    report['criteria']['wrong'] = report['wrong'] == 0
    report['accepted'] = all(report['criteria'].values())
    report['wall_seconds'] = time.monotonic() - started
    report['represented_thread_hours'] = sum(r['wall'] for r in all_rows) / 3600
    new_rows = {r['key']: r for r in all_rows if r['key'] not in existing_keys}
    report['thread_hours'] = sum(r['wall'] for r in new_rows.values()) / 3600
    report['new_run_count'] = sum(not r.get('preparation', {}).get('failure') for r in new_rows.values())
    report['cached_keys'] = sorted({r['key'] for r in all_rows})
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    cache.append(args.cache.parent / 'trend.jsonl', {
        field: report[field] for field in ('date', 'main', 'train', 'units', 'per_logic',
                                           'instruction_geomean', 'fresh_draw_delta')})
    print(json.dumps(report, indent=2))
    if not report['accepted']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
