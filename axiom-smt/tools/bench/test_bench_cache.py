#!/usr/bin/env python3
"""Behavioral tests for cached runs and answer provenance."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
import gzip
import io
import json
import os
from pathlib import Path
import tempfile
import threading
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import bench_cache as cache


class CacheTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.binary = self.root / 'solver'
        self.binary.write_bytes(b'fake executable')
        self.binary.chmod(0o755)
        self.scrambler = self.root / 'scrambler'
        self.scrambler.write_text(
            '#!/usr/bin/env python3\nimport sys\nraw=sys.stdin.buffer.read()\n'
            'if b"prepare-refuse" in raw: sys.exit(2)\n'
            'if "-incremental" not in sys.argv: sys.stdout.buffer.write(b"(set-option :print-success false)\\n")\n'
            'sys.stdout.buffer.write(raw)\n')
        self.scrambler.chmod(0o755)
        tool = patch.object(cache, 'SCRAMBLER', self.scrambler)
        tool.start()
        self.addCleanup(tool.stop)
        self.file = self.root / 'QF_UF/family/a.smt2'
        self.file.parent.mkdir(parents=True)
        self.file.write_text('(set-logic QF_UF)\n(set-info :status sat)\n(check-sat)\n')
        self.rows = self.root / 'rows.jsonl'
        wrapper = self.root / 'run.sh'
        wrapper.write_text('#!/usr/bin/env bash\nexec "$@"\n')
        wrapper.chmod(0o755)
        settings = {f'AXIOM_BENCH_{name}': str(self.root / name.lower()) for name in
                    ('CACHE', 'PUBLISHED', 'LEASE', 'RUN', 'SCRAMBLER', 'EXTRACTED',
                     'UNIVERSE', 'SQ_ROOT', 'INC_ROOT', 'ARCHIVES', 'SAMPLE_ROOT', 'HEAD_CACHE')}
        settings.update(AXIOM_BENCH_CACHE=str(self.rows), AXIOM_BENCH_SQ_ROOT=str(self.root))
        configuration = patch.dict(os.environ, settings)
        configuration.start()
        self.addCleanup(configuration.stop)
        for name, value in [('RUN', wrapper), ('CACHE', self.rows), ('LEASE', self.root / 'lease.sh'),
                            ('PUBLISHED', self.root / 'published.json.gz'), ('EXTRACTED', self.root / 'shared'),
                            ('PERF', self.root / 'perf')]:
            replacement = patch.object(cache, name, value)
            replacement.start()
            self.addCleanup(replacement.stop)

    def test_manifest_root_relocation_reuses_measurement_and_raw_truth(self):
        identity = cache.input_identity(self.file, 'sq')
        self.assertEqual(identity, 'sq:QF_UF/family/a.smt2')

        def measured(*args):
            logs = args[6]
            logs.mkdir(parents=True)
            (logs / 'stdout').write_text('sat\n')
            return dict(answers=['sat'], memory_peak=1)

        with patch.object(cache, 'measure', side_effect=measured) as run:
            first = cache.run_one(self.binary, identity, 60, 'sq', 'w', self.rows)
            relocated = self.root / 'relocated'
            copied = relocated / 'QF_UF/family/a.smt2'
            copied.parent.mkdir(parents=True)
            copied.write_bytes(self.file.read_bytes())
            with patch.dict(os.environ, AXIOM_BENCH_SQ_ROOT=str(relocated)):
                second = cache.run_one(self.binary, identity, 60, 'sq', 'w', self.rows)
                self.assertEqual(cache.validate(second, {})['correct_answers'], 1)
            self.assertEqual(first['key'], second['key'])
            self.assertEqual(second['path'], str(copied))
            self.assertEqual(run.call_count, 1)

    def test_named_inputs_refuse_unknown_roots_traversal_and_symlink_escape(self):
        for identity in ['other:file.smt2', 'sq:../file.smt2', 'sq:/file.smt2', 'sq:']:
            with self.subTest(identity=identity), self.assertRaises(ValueError):
                cache.resolve_input(identity)
        with tempfile.TemporaryDirectory() as outside:
            (self.root / 'link').symlink_to(outside, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, 'escapes'):
                cache.resolve_input('sq:link/file.smt2')

    def test_cli_names_every_missing_required_environment_setting(self):
        import subprocess
        for name in ['CACHE', 'PUBLISHED', 'LEASE', 'RUN', 'SCRAMBLER', 'EXTRACTED']:
            environment = dict(os.environ)
            environment.pop(f'AXIOM_BENCH_{name}', None)
            result = subprocess.run([sys.executable, cache.__file__, 'validate'], env=environment,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(f'AXIOM_BENCH_{name}', result.stderr)
            self.assertNotIn('Traceback', result.stderr)

    def test_python_allocator_entrypoint_is_supported(self):
        lease = self.root / 'allocator.py'
        lease.write_text('import json\nprint(json.dumps({"config":{"per_thread":0}}))\n')
        self.assertEqual(cache.lease_status(lease), {'config': {'per_thread': 0}})

    def row(self, answers, track='sq'):
        return dict(path=str(self.file), answers=answers, track=track)

    def test_key_includes_each_input_and_normalizes_numeric_limit(self):
        base = ['a', 'b', 60, 'sq', ['--competition=single-query']]
        key = cache.cache_key(*base)
        for index, value in enumerate(['c', 'd', 61, 'inc', ['--competition']]):
            changed = list(base)
            changed[index] = value
            self.assertNotEqual(key, cache.cache_key(*changed))
        self.assertEqual(key, cache.cache_key('a', 'b', 60.0, 'sq', base[4]))
        for limit in [0, -1, float('nan'), float('inf')]:
            with self.assertRaises(ValueError):
                cache.cache_key('a', 'b', limit, 'sq', [])

    def test_concurrent_dedup_runs_once_and_content_changes_run_again(self):
        calls = []

        def measure(*args):
            calls.append(1)
            return dict(answers=['sat'], memory_peak=1000)

        with patch.object(cache, 'measure', side_effect=measure):
            with ThreadPoolExecutor(4) as pool:
                rows = list(pool.map(lambda _: cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows), range(4)))
            self.assertEqual(len(calls), 1)
            self.assertEqual(len(cache.read_rows(self.rows)), 1)
            self.assertEqual(len({r['key'] for r in rows}), 1)
            self.file.write_text(self.file.read_text() + '; changed\n')
            cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows)
            self.assertEqual(len(calls), 2)
            self.assertEqual(len(cache.read_rows(self.rows)), 2)

    def test_append_is_whole_rows_under_concurrency(self):
        with ThreadPoolExecutor(8) as pool:
            list(pool.map(lambda i: cache.append(self.rows, {'i': i}), range(40)))
        self.assertEqual({r['i'] for r in cache.read_rows(self.rows)}, set(range(40)))

    def test_peak_uses_all_binaries_same_content_and_caps_at_30(self):
        rows = [dict(file_sha256='a', memory_peak=8 * cache.GB),
                dict(file_sha256='a', memory_peak=10 * cache.GB),
                dict(file_sha256='b', memory_peak=29 * cache.GB)]
        self.assertEqual(cache.expected_peak([], 'a'), 4)
        self.assertEqual(cache.expected_peak(rows, 'a'), 15)
        self.assertEqual(cache.expected_peak(rows, 'b'), 30)

    def test_killed_wrapper_rss_is_unavailable_but_scope_peak_is_retained(self):
        logs = self.root / 'timing'
        logs.mkdir()
        timing = logs / 'time.txt'
        timing.write_text('Command terminated by signal 9\n1.00 1600\n')
        row = dict(self.row([]), logs=str(logs), peak_rss_kib=1600, memory_peak=64 * cache.GB)
        checked = cache.validate(row, {})
        self.assertIsNone(checked['peak_rss_kib'])
        self.assertEqual(checked['memory_peak'], row['memory_peak'])
        timing.write_text('Command exited with non-zero status 137\n1.00 66000\n')
        row['peak_rss_kib'] = 66000
        self.assertEqual(cache.validate(row, {})['peak_rss_kib'], 66000)

    def test_status_has_precedence_and_contradiction_is_wrong(self):
        votes = {'QF_UF/family/a.smt2': 'unsat'}
        self.assertEqual(cache.validate(self.row(['sat']), votes)['correct_answers'], 1)
        self.assertEqual(cache.validate(self.row(['unsat']), votes)['wrong'], 1)
        self.assertEqual(cache.validate(self.row(['unknown']), votes)['wrong'], 0)

    def test_published_majority_of_distinct_answering_solvers_and_ties(self):
        rows = []
        for name, results in [('a.smt2', [('s1', 'sat'), ('s1', 'sat'), ('s2', 'unsat'), ('s3', 'sat'), ('s4', 'Timeout')]),
                              ('tie.smt2', [('s1', 'sat'), ('s1', 'sat'), ('s2', 'unsat')])]:
            for solver, answer in results:
                rows.append(dict(solver=solver, result=answer,
                                 file=dict(logic='QF_UF', family=['family'], name=name)))
        published = self.root / 'results.json.gz'
        with gzip.open(published, 'wt') as stream:
            json.dump(dict(results=rows), stream)
        votes = cache.published_votes(published)
        self.assertEqual(votes, {'QF_UF/family/a.smt2': 'sat'})
        self.file.write_text('(set-logic QF_UF)(check-sat)')
        self.assertEqual(cache.validate(self.row(['sat']), votes)['correct_answers'], 1)
        self.assertEqual(cache.validate(self.row(['unsat']), votes)['wrong'], 1)

    def test_absent_status_and_vote_are_unverified(self):
        self.file.write_text('(set-logic QF_UF)(check-sat)')
        result = cache.validate(self.row(['sat']), {})
        self.assertEqual(result['validation'][0]['verdict'], 'unverified')
        self.assertEqual(result['correct_answers'], 0)
        self.assertEqual(result['wrong'], 0)

    def test_smtlib_backslash_is_ordinary_and_cannot_hide_status_or_check(self):
        self.file.write_text('(set-logic QF_UF)\n(set-info :source "ends-with-\\")\n'
                             '(set-info :status sat)(check-sat)(set-info :notes "last")')
        self.assertEqual(cache.file_info(self.file), dict(logic='QF_UF', expected=['sat']))
        self.assertEqual(cache.validate(self.row(['unsat']), {})['wrong'], 1)

    def test_incremental_statuses_align_with_checks_and_unknown_positions(self):
        self.file.write_text('(set-logic QF_UF)(set-info :source |(set-info :status unsat)|)\n'
                             '; (set-info :status unsat)\n'
                             '(set-info :status sat)(check-sat)(set-info :status unknown)(check-sat)'
                             '(set-info :status unsat)(check-sat-assuming ())')
        result = cache.validate(self.row(['sat', 'unknown', 'sat'], 'inc'), {})
        self.assertEqual([c['expected'] for c in result['validation']], ['sat', None, 'unsat'])
        self.assertEqual(result['wrong'], 1)
        self.assertEqual(result['correct_answers'], 1)
        prefix = cache.validate(self.row(['sat'], 'inc'), {})
        self.assertEqual(prefix['correct_answers'], 1)
        self.assertEqual(prefix['expected_count'], 3)
        extra = cache.validate(self.row(['sat', 'sat', 'unsat', 'sat'], 'inc'), {})
        self.assertEqual(extra['wrong'], 0)
        self.assertIsNone(extra['validation'][-1]['position'])
        self.assertFalse(extra['validation'][-1]['scorable'])

    def test_answer_prefix_survives_later_failure_without_inventing_positions(self):
        logs = self.root / 'responses'
        logs.mkdir()
        output = logs / 'stdout'
        output.write_text('sat\n(error "command failed")\n')
        for rc in (0, 1):
            checked = cache.validate(dict(self.row(['sat']), logs=str(logs), rc=rc), {})
            self.assertEqual(checked['correct_answers'], 1)
            self.assertFalse(checked['response_valid'])
            self.assertTrue(cache.decided(checked))
        output.write_text('success\nsat\n')
        self.assertTrue(cache.validate(dict(self.row(['sat']), logs=str(logs), rc=0), {})['response_valid'])
        output.write_text('(error "failed command")\nsat\n')
        checked = cache.validate(dict(self.row(['sat']), logs=str(logs), rc=1), {})
        self.assertFalse(cache.decided(checked))
        self.assertEqual(checked['correct_answers'], 0)
        output.write_text('(error "message\nsat\nunsat\n")\n')
        checked = cache.validate(dict(self.row(['sat', 'unsat'], 'inc'), logs=str(logs), rc=1), {})
        self.assertEqual(checked['answers'], [])
        self.assertEqual(checked['wrong'], 0)
        self.file.write_text('(set-logic QF_UF)(set-info :status sat)(check-sat)(set-info :status unsat)(check-sat)')
        output.write_text('success\nsat\n(error "failed check")\nsat\n')
        checked = cache.validate(dict(self.row(['sat', 'sat'], 'inc'), logs=str(logs), rc=1), {})
        self.assertEqual(checked['correct_answers'], 1)
        self.assertEqual(checked['wrong'], 0)
        self.assertEqual([c['position'] for c in checked['validation']], [0, None])
        self.assertFalse(checked['validation'][1]['scorable'])
        output.write_text('success\nsat\n')
        prefix = dict(self.row(['sat'], 'inc'), logs=str(logs), rc=137, wall=60, limit=60)
        self.assertTrue(cache.validate(prefix, {})['response_valid'])
        self.assertFalse(cache.validate(dict(prefix, wall=1), {})['response_valid'])
        self.assertFalse(cache.validate(dict(prefix, rc=1), {})['response_valid'])
        output.write_text('unsat\n(error "command failed")\n')
        self.assertEqual(cache.validate(dict(prefix, rc=1), {})['wrong'], 1)
        output.unlink()
        self.assertFalse(cache.validate(prefix, {})['response_valid'])
        self.assertEqual(cache.validate(prefix, {})['correct_answers'], 0)

    def test_no_query_cannot_earn_a_decision_and_sq_contradictions_always_count(self):
        self.file.write_text('(set-logic QF_UF)')
        checked = cache.validate(self.row(['sat']), {})
        self.assertFalse(cache.decided(checked))
        self.assertEqual(checked['expected_count'], 0)
        self.file.write_text('(set-logic QF_UF)(check-sat)')
        checked = cache.validate(self.row(['sat', 'unsat']), {})
        self.assertEqual(checked['wrong'], 1)
        self.assertFalse(cache.decided(checked))
        self.assertFalse(cache.decided(cache.validate(self.row(['unknown', 'sat']), {})))

    def test_unterminated_response_quotes_cannot_create_status_answers(self):
        logs = self.root / 'broken-output'
        logs.mkdir()
        for marker in ('"unfinished', '|unfinished', '"', '|'):
            (logs / 'stdout').write_text('sat\n' + marker + '\nunsat\n')
            checked = cache.validate(dict(self.row(['sat', 'unsat']), logs=str(logs), rc=1), {})
            self.assertEqual(checked['answers'], ['sat'])
            self.assertEqual(checked['correct_answers'], 1)
            self.assertEqual(checked['wrong'], 0)
            self.assertTrue(cache.decided(checked))
            (logs / 'stdout').write_text(marker + '\nunsat\n')
            checked = cache.validate(dict(self.row(['unsat']), logs=str(logs), rc=1), {})
            self.assertEqual(checked['answers'], [])
            self.assertEqual(checked['wrong'], 0)
            self.assertFalse(cache.decided(checked))

    def test_cli_validation_checks_requested_raw_alias_and_refuses_missing_rows(self):
        other = self.root / 'QF_UF/family/other.smt2'
        other.write_text('(set-logic QF_UF)(set-info :status unsat)(check-sat)')
        prepared_file = self.root / 'shared.smt2'
        prepared_file.write_text('(check-sat)')

        def prepare(path, *args):
            return dict(config=dict(source_sha256=cache.digest_file(path)), path=str(prepared_file),
                        sha256=cache.digest_file(prepared_file), failure=None)

        targets = self.root / 'targets.txt'
        targets.write_text(str(other) + '\n')
        argv = ['bench_cache.py', '--cache', str(self.rows), 'validate', '--binary', str(self.binary), '--files', str(targets)]
        with patch.object(cache, 'prepare_input', side_effect=prepare), patch.object(
                cache, 'measure', return_value=dict(answers=['sat'], memory_peak=1)) as measure:
            original = cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows)
            output = io.StringIO()
            with patch.object(sys, 'argv', argv), patch.object(
                    cache, 'published_votes', return_value={}), redirect_stdout(output):
                with self.assertRaises(SystemExit) as ended:
                    cache.main()
            self.assertEqual(ended.exception.code, 1)
            checked = json.loads(output.getvalue())
            self.assertEqual(len(checked), 1)
            self.assertEqual(checked[0]['path'], str(other))
            self.assertEqual(checked[0]['key'], original['key'])
            self.assertEqual(checked[0]['wrong'], 1)
            self.assertEqual(measure.call_count, 1)
        with patch.object(cache, 'prepare_input', return_value=dict(sha256='different')):
            with self.assertRaisesRegex(ValueError, 'no cached row'):
                cache.select_cached(cache.read_rows(self.rows), [other], self.root)
        with self.assertRaisesRegex(ValueError, 'empty'):
            cache.select_cached([], [], self.root)

    def test_incremental_cache_hit_recounts_correct_answers_for_requested_raw_alias(self):
        self.scrambler.write_text('#!/usr/bin/env python3\nimport re,sys\n'
                                  'raw=sys.stdin.read()\n'
                                  'sys.stdout.write(re.sub(r"\\(set-info :status (sat|unsat)\\)", "", raw))\n')
        other = self.root / 'QF_UF/family/other.smt2'
        other.write_text(self.file.read_text().replace(':status sat', ':status unsat'))
        with patch.object(cache, 'measure', return_value=dict(answers=['sat'], memory_peak=1)) as measure:
            original = cache.run_one(self.binary, self.file, 60, 'inc', 'w', self.rows)
            alias = cache.run_one(self.binary, other, 60, 'inc', 'w', self.rows)
        self.assertEqual(original['key'], alias['key'])
        self.assertEqual(original['correct_answers'], 1)
        self.assertEqual(alias['correct_answers'], 0)
        self.assertEqual(measure.call_count, 1)
        self.assertEqual(len(cache.read_rows(self.rows)), 1)
        self.assertEqual(cache.read_rows(self.rows)[0]['correct_answers'], 1)

    def test_incremental_status_persists_across_checks_and_push_pop_until_reset(self):
        self.file.write_text('(set-logic QF_UF)(set-info :status sat)(check-sat)'
                             '(push 1)(check-sat)(pop 1)(reset-assertions)(check-sat)'
                             '(set-info :status unsat)(check-sat)(reset)(check-sat)')
        self.assertEqual(cache.file_info(self.file)['expected'], ['sat', 'sat', 'sat', 'unsat', None])
        result = cache.validate(self.row(['sat', 'unsat', 'sat', 'unsat', 'sat'], 'inc'), {})
        self.assertEqual(result['wrong'], 1)
        self.assertEqual(result['correct_answers'], 3)
        self.assertEqual(result['validation'][-1]['verdict'], 'unverified')

    def test_incremental_cached_row_has_correct_prefix_count(self):
        with patch.object(cache, 'measure', return_value=dict(answers=['sat'], memory_peak=1)):
            row = cache.run_one(self.binary, self.file, 60, 'inc', 'w', self.rows)
        self.assertEqual(row['correct_answers'], 1)
        self.assertEqual(cache.read_rows(self.rows)[0]['correct_answers'], 1)

    def test_held_cpu_siblings_share_one_slot_and_wrong_owner_is_rejected(self):
        report = dict(cores=[dict(core=1, cpus=[1, 9], state='hold', worker='w')])
        with patch.object(cache.subprocess, 'run') as run, patch.object(
                cache.core_lease, 'read_topology', return_value={1: dict(cpus=[1, 9])}):
            run.return_value.stdout = json.dumps(report)
            self.assertEqual(cache.held_cpus('1,9', 'w', cache.LEASE), [1])
            for cpus, worker in [('1', 'x'), ('2', 'w')]:
                with self.assertRaises(ValueError):
                    cache.held_cpus(cpus, worker, cache.LEASE)

    def test_file_runner_serializes_each_held_core_and_preserves_order(self):
        active, lock = set(), threading.Lock()

        def run(binary, path, limit, track, worker, rows, lease, arguments, cpu):
            with lock:
                self.assertNotIn(cpu, active)
                active.add(cpu)
                active.remove(cpu)
            return path

        entries = [dict(path=f'/input/{i}', limit=60, track='sq') for i in range(12)]
        with patch.object(cache, 'held_cpus', return_value=[1, 2]), patch.object(cache, 'run_one', side_effect=run):
            rows = cache.run_files(self.binary, entries, 'w', cpus='1,2')
        self.assertEqual(rows, [e['path'] for e in entries])

    def test_measured_run_captures_answers_metrics_and_deduplicates(self):
        self.binary.write_text('#!/usr/bin/env bash\n[ "$1" = --competition=single-query ] || exit 2\nprintf "sat\\n"\n')
        self.binary.chmod(0o755)
        lease = self.root / 'lease.sh'
        lease.write_text(f'exec python3 "{self.root}/fake_lease.py" "$@"\n')
        (self.root / 'fake_lease.py').write_text(
            'import json,subprocess,sys,time\n'
            'from pathlib import Path\n'
            'args=sys.argv[1:]\n'
            'if args[0] == "status":\n'
            ' print(json.dumps({"config":{"per_thread":0}}))\n'
            'else:\n'
            ' start=time.time()\n'
            ' rc=subprocess.run(args[args.index("--")+1:]).returncode\n'
            ' Path(args[args.index("--ledger")+1]).write_text(json.dumps('
            '{"start":start,"rc":rc,"wall_s":time.time()-start,"instructions":7,"memory_peak":1234})+"\\n")\n'
            ' sys.exit(rc)\n')
        result = cache.run_one(self.binary, self.file, 1, 'sq', 'w', self.rows, lease)
        self.assertEqual(result['answers'], ['sat'])
        self.assertEqual(result['instructions'], 7)
        self.assertEqual(result['rc'], 0)
        self.assertGreater(result['peak_rss_kib'], 0)
        self.assertEqual(len(result['host_load']), 3)
        self.assertTrue((Path(result['logs']) / 'stdout').is_file())
        self.assertEqual(cache.run_one(self.binary, self.file, 1, 'sq', 'w', self.rows, lease), result)

    def test_per_thread_allocator_cannot_silently_share_a_physical_core(self):
        with patch.object(cache.subprocess, 'run') as run:
            run.return_value.stdout = json.dumps(dict(config=dict(per_thread=1)))
            with self.assertRaisesRegex(ValueError, 'whole physical cores'):
                cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, self.root / 'logs', 4)

    def test_interrupted_lease_does_not_create_a_cached_result(self):
        with patch.object(cache, 'measure', side_effect=RuntimeError('lease interrupted')):
            with self.assertRaisesRegex(RuntimeError, 'interrupted'):
                cache.run_one(self.binary, self.file, 1, 'sq', 'w', self.rows)
        self.assertFalse(self.rows.exists())

    def test_timeout_reaps_solver_and_preserves_its_peak_rss(self):
        self.binary.write_text(f'#!{sys.executable}\nimport time\n'
                               'data = bytearray(64 * 1024 * 1024)\ntime.sleep(10)\n')
        logs = self.root / 'timeout-run'
        wrapper = self.root / 'measure.py'
        wrapper.write_text('import json, subprocess, sys\nfrom pathlib import Path\n'
                           'rc = subprocess.run(sys.argv[2:]).returncode\n'
                           'Path(sys.argv[1]).write_text(json.dumps({"rc": rc, "peak": 70000000}))\n'
                           'sys.exit(rc)\n')

        def launch(*args):
            return [sys.executable, str(wrapper), str(logs / 'measure.json'), *args[5]]

        with patch.object(cache.core_lease, 'launch_argv', side_effect=launch), patch.object(
                cache.core_lease, 'parse_counters', return_value=dict(instructions=1)):
            result = cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, logs, 4, cpu=1)
        self.assertEqual(result['rc'], 137)
        self.assertGreaterEqual(result['peak_rss_kib'], 64 * 1024)

    def test_started_scope_signal_receipt_is_retained_and_queued_interruption_is_not(self):
        def launch(*args):
            logs = args[4]
            script = ('import json; from pathlib import Path; '
                      f'p=Path({str(logs)!r}); '
                      '(p/"time.txt").write_text(""); '
                      '(p/"perf.csv").write_text(""); '
                      '(p/"measure.json").write_text(json.dumps({"rc":-15,"peak":30000000000})); '
                      'raise SystemExit(143)')
            return [sys.executable, '-c', script]

        with patch.object(cache.core_lease, 'launch_argv', side_effect=launch) as invocation:
            row = cache.run_one(self.binary, self.file, 1200, 'sq', 'w', self.rows, cpu=1)
            cached = cache.run_one(self.binary, self.file, 1200, 'sq', 'w', self.rows, cpu=1)
        self.assertEqual(invocation.call_count, 1)
        self.assertEqual(row, cached)
        self.assertEqual(row['rc'], -15)
        self.assertEqual(row['memory_peak'], 30 * cache.GB)
        self.assertIsNone(row['instructions'])
        self.assertIsNone(row['peak_rss_kib'])
        self.assertEqual(row['answers'], [])
        self.assertEqual(len(cache.read_rows(self.rows)), 1)
        with patch.object(cache.core_lease, 'launch_argv', return_value=[sys.executable, '-c', 'raise SystemExit(143)']):
            with self.assertRaisesRegex(RuntimeError, 'without a result'):
                cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, self.root / 'queued', 4, cpu=1)
        for rc in (1, 137):
            with patch.object(cache.core_lease, 'launch_argv', return_value=[sys.executable, '-c', f'raise SystemExit({rc})']):
                with self.assertRaisesRegex(RuntimeError, 'did not record one run'):
                    cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, self.root / f'failed-{rc}', 4, cpu=1)
        logs = self.root / 'missing-metrics'
        script = ('from pathlib import Path; '
                  f'p=Path({str(logs)!r}); (p/"time.txt").write_text(""); '
                  '(p/"measure.json").write_text(\'{"rc":0,"peak":1}\')')
        with patch.object(cache.core_lease, 'launch_argv', return_value=[sys.executable, '-c', script]):
            with self.assertRaisesRegex(RuntimeError, 'resource metrics'):
                cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, logs, 4, cpu=1)

    def test_stale_input_and_nonexecutable_binary_are_rejected(self):
        with self.assertRaisesRegex(ValueError, 'cached input changed'):
            cache.validate(dict(self.row(['sat']), file_sha256='wrong'), {})
        self.binary.chmod(0o644)
        with self.assertRaisesRegex(ValueError, 'not executable'):
            cache.run_one(self.binary, self.file, 1, 'sq', 'w', self.rows)

    def test_one_held_thread_is_insufficient_when_sibling_is_busy(self):
        report = dict(cores=[dict(core=1, cpus=[1], state='hold', worker='w'),
                             dict(core=9, cpus=[9], state='timed', worker='x')])
        with patch.object(cache.subprocess, 'run') as run, patch.object(
                cache.core_lease, 'read_topology', return_value={1: dict(cpus=[1, 9])}):
            run.return_value.stdout = json.dumps(report)
            with self.assertRaisesRegex(ValueError, 'physical core'):
                cache.held_cpus('1', 'w', cache.LEASE)

    def test_held_measurement_reuses_allocator_counters_and_scope_peak(self):
        logs = self.root / 'held-logs'
        script = (
            'import json; from pathlib import Path; '
            f'p=Path({str(logs)!r}); '
            '(p/"time.txt").write_text("0.10 20\\n"); '
            '(p/"perf.csv").write_text("70,,instructions:u,1,100.00,,\\n"); '
            '(p/"measure.json").write_text(json.dumps({"rc":0,"peak":500})); '
            'print("sat")')
        with patch.object(cache.core_lease, 'launch_argv', return_value=[sys.executable, '-c', script]) as launch:
            result = cache.measure(self.binary, self.file, 1, [], 'w', cache.LEASE, logs, 4, cpu=1)
        self.assertEqual(result['answers'], ['sat'])
        self.assertEqual(result['instructions'], 70)
        self.assertEqual(result['peak_rss_kib'], 20)
        self.assertEqual(result['memory_peak'], 500)
        self.assertEqual(cache.read_rows(logs / 'lease.jsonl')[0]['kind'], 'held')
        self.assertEqual(launch.call_args.args[1], [1])

    def test_preparation_is_stable_for_both_arms_and_keeps_raw_validation(self):
        first = cache.prepare_input(self.file, 'sq', self.root)
        second = cache.prepare_input(self.file, 'sq', self.root)
        self.assertEqual(first, second)
        self.assertIn(first['config']['seed'], cache.SCRAMBLE_SEEDS)
        self.assertNotEqual(first['sha256'], first['config']['source_sha256'])
        self.assertTrue(Path(first['path']).read_bytes().startswith(b'(set-option :print-success false)'))
        with patch.object(cache, 'measure', return_value=dict(answers=['sat'], memory_peak=1)):
            row = cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows)
            other = self.root / 'other-binary'
            other.write_bytes(b'other')
            other.chmod(0o755)
            train = cache.run_one(other, self.file, 60, 'sq', 'w', self.rows)
        self.assertEqual(row['input_path'], train['input_path'])
        self.assertEqual(row['file_sha256'], train['file_sha256'])
        self.assertEqual(cache.validate(row, {})['correct_answers'], 1)

    def test_incremental_preparation_and_failed_preparation_are_separate(self):
        prepared = cache.prepare_input(self.file, 'inc', self.root)
        self.assertTrue(Path(prepared['path']).read_bytes().startswith(b'(set-option :print-success true)'))
        self.file.write_text('(set-logic QF_UF)\n; prepare-refuse\n(check-sat)')
        with patch.object(cache, 'measure') as measure:
            row = cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows)
        measure.assert_not_called()
        self.assertEqual(row['answers'], [])
        self.assertIsNone(row['rc'])
        self.assertTrue(row['preparation']['failure'])

    def test_matching_shared_copy_is_reused_and_changed_prepared_bytes_rejected(self):
        source_sha = cache.digest_file(self.file)
        seed = cache.SCRAMBLE_SEEDS[int(source_sha, 16) % len(cache.SCRAMBLE_SEEDS)]
        shared = self.root / f'shared/scrambled-{seed}/non-incremental/QF_UF/family/a.smt2'
        shared.parent.mkdir(parents=True)
        shared.write_bytes(b'(set-option :print-success false)\n' + self.file.read_bytes())
        with patch.object(cache, 'EXTRACTED', self.root / 'shared'):
            prepared = cache.prepare_input(self.file, 'sq', self.root)
            self.assertEqual(prepared['path'], str(shared))
            self.assertEqual(prepared['reused_from'], str(shared))
            shared.write_text('changed')
            with self.assertRaisesRegex(ValueError, 'prepared input changed'):
                cache.prepare_input(self.file, 'sq', self.root)

    def test_changed_check_count_is_a_preparation_failure(self):
        with patch.object(cache.division_scramble, 'scramble', return_value=(b'(set-logic QF_UF)', None)):
            prepared = cache.prepare_input(self.file, 'sq', self.root)
        self.assertEqual(prepared['failure'], 'scrambler changed the number of checks')
        self.assertIsNone(prepared['path'])

    def test_equal_prepared_bytes_reuse_measurement_with_current_raw_identity(self):
        second = self.file.with_name('other.smt2')
        second.write_text('(set-logic QF_UF)(set-info :status unsat)(check-sat)')
        prepared = b'(set-option :print-success false)(set-logic QF_UF)(check-sat)'
        with patch.object(cache.division_scramble, 'scramble', return_value=(prepared, None)), patch.object(
                cache, 'measure', return_value=dict(answers=['sat'], memory_peak=1)) as measure:
            first = cache.run_one(self.binary, self.file, 60, 'sq', 'w', self.rows)
            alias = cache.run_one(self.binary, second, 60, 'sq', 'w', self.rows)
        self.assertEqual(measure.call_count, 1)
        self.assertEqual(first['key'], alias['key'])
        self.assertEqual(alias['source_sha256'], cache.digest_file(second))
        self.assertEqual(alias['preparation']['config']['source_sha256'], cache.digest_file(second))
        self.assertEqual(cache.validate(alias, {})['wrong'], 1)

    def test_automatic_block_excludes_ccd_zero_and_releases_only_its_cores(self):
        topology = {0: dict(cpus=[0, 8], ccd=0), 1: dict(cpus=[1, 9], ccd=1),
                    2: dict(cpus=[2, 10], ccd=2)}
        states = {cpu: dict(cpus=[cpu], state='free') for p in topology.values() for cpu in p['cpus']}
        for cpu in (2, 10):
            states[cpu].update(state='hold', worker='w', pid=777)
        calls = []

        def command(argv, **kwargs):
            action = argv[2]
            calls.append(argv)
            if action == 'status':
                return SimpleNamespace(stdout=json.dumps(dict(config=dict(timed_ccds=[1, 2]),
                                                               cores=list(states.values()))), returncode=0)
            cpus = cache.core_lease.parse_cpu_list(argv[argv.index('--cores') + 1])
            for cpu in cpus:
                states[cpu].update(state='hold' if action == 'hold' else 'free', worker='w', pid=999)
            return SimpleNamespace(returncode=0)

        def hold(lease, worker, cpus):
            command(['bash', str(lease), 'hold', '--worker', worker, '--cores', cpus])
            return SimpleNamespace(returncode=0, pid=999), '', ''

        with patch.object(cache.core_lease, 'read_topology', return_value=topology), patch.object(
                cache.subprocess, 'run', side_effect=command), patch.object(
                cache, 'hold_cores', side_effect=hold), patch.object(cache.os, 'sched_setaffinity'):
            with self.assertRaisesRegex(RuntimeError, 'body failure'):
                with cache.whole_core_block('w', 1) as cpus:
                    self.assertEqual(cpus, '1,9')
                    raise RuntimeError('body failure')
        self.assertEqual(states[0]['state'], 'free')
        self.assertEqual(states[8]['state'], 'free')
        self.assertEqual(states[1]['state'], 'free')
        self.assertEqual(states[2]['state'], 'hold')
        self.assertEqual(calls[-1][-2:], ['--cores', '1,9'])

    def test_block_requests_are_atomic_and_contention_retries_without_partial_holds(self):
        topology = {1: dict(cpus=[1, 9], ccd=1), 2: dict(cpus=[2, 10], ccd=2)}
        report = dict(config=dict(timed_ccds=[1, 2]),
                      cores=[dict(cpus=p['cpus'], state='free') for p in topology.values()])
        requests = []

        def hold(lease, worker, cpus):
            requests.append(cpus)
            if len(requests) == 1:
                return SimpleNamespace(returncode=2, pid=888), '', 'core_lease: taken: core 1'
            for row in report['cores']:
                row.update(state='hold', worker='w', pid=999)
            return SimpleNamespace(returncode=0, pid=999), '', ''

        def release(argv, **kwargs):
            for row in report['cores']:
                row['state'] = 'free'
            return SimpleNamespace(returncode=0)

        with patch.object(cache.core_lease, 'read_topology', return_value=topology), patch.object(
                cache, 'lease_status', side_effect=lambda *a: report), patch.object(
                cache, 'hold_cores', side_effect=hold), patch.object(cache.subprocess, 'run', side_effect=release), patch.object(
                cache.time, 'sleep'), patch.object(cache.os, 'sched_setaffinity'):
            with cache.whole_core_block('w', 2) as cpus:
                self.assertEqual(cpus, '1,9,2,10')
        self.assertEqual(requests, ['1,9,2,10', '1,9,2,10'])

    def test_failed_holder_launch_releases_only_units_owned_by_that_request_pid(self):
        topology = {1: dict(cpus=[1, 9], ccd=1)}
        report = dict(config=dict(timed_ccds=[1]), cores=[dict(cpus=[1], state='free'), dict(cpus=[9], state='free')])
        released = []

        def hold(*args):
            report['cores'][0].update(state='hold', worker='w', pid=999)
            report['cores'][1].update(state='hold', worker='w', pid=777)
            return SimpleNamespace(returncode=1, pid=999), '', 'holder launch failed'

        def release(argv, **kwargs):
            released.append(argv[-1])
            report['cores'][0]['state'] = 'free'
            return SimpleNamespace(returncode=0)

        with patch.object(cache.core_lease, 'read_topology', return_value=topology), patch.object(
                cache, 'lease_status', side_effect=lambda *a: report), patch.object(
                cache, 'hold_cores', side_effect=hold), patch.object(cache.subprocess, 'run', side_effect=release):
            with self.assertRaisesRegex(RuntimeError, 'holder launch failed'):
                with cache.whole_core_block('w', 1):
                    self.fail('failed hold cannot start work')
        self.assertEqual(released, ['1'])
        self.assertEqual(report['cores'][1]['state'], 'hold')

    def test_supplied_ccd_zero_block_is_rejected_even_when_owned(self):
        topology = {0: dict(cpus=[0, 8], ccd=0)}
        report = dict(cores=[dict(cpus=[0, 8], state='hold', worker='w')])
        with patch.object(cache.core_lease, 'read_topology', return_value=topology), patch.object(
                cache, 'lease_status', return_value=report):
            with self.assertRaisesRegex(ValueError, 'CCD 0 is reserved'):
                cache.held_cpus('0,8', 'w', cache.LEASE)


if __name__ == '__main__':
    unittest.main()
