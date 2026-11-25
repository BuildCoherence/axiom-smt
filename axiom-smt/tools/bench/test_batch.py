#!/usr/bin/env python3
"""Tests for batch acceptance arithmetic and repeatable draws."""

import unittest
from collections import Counter
import hashlib
import io
import json
import os
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
import tempfile
from unittest.mock import patch

import batch
import batch_set


def row(answer='sat', logic='QF_UF', instructions=100, wall=1, track='sq'):
    verdict = 'correct' if answer in ('sat', 'unsat') else 'undecided'
    return dict(path='/file.smt2', file_sha256='a', limit=60, track=track, arguments=[],
                logic=logic, answers=[answer], wrong=0, expected_count=1,
                instructions=instructions, wall=wall,
                validation=[dict(position=0, verdict=verdict)])


class BatchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.settings_root = Path(temporary.name)
        settings = {f'AXIOM_BENCH_{name}': str(self.settings_root / name.lower()) for name in
                    ('CACHE', 'PUBLISHED', 'LEASE', 'RUN', 'SCRAMBLER', 'EXTRACTED',
                     'UNIVERSE', 'SQ_ROOT', 'INC_ROOT', 'ARCHIVES', 'SAMPLE_ROOT', 'HEAD_CACHE')}
        configuration = patch.dict(os.environ, settings)
        configuration.start()
        self.addCleanup(configuration.stop)
        for name in ('UNIVERSE', 'SQ_ROOT', 'INC_ROOT', 'ARCHIVES', 'SAMPLE_ROOT'):
            replacement = patch.object(batch_set, name, Path(settings[f'AXIOM_BENCH_{name}']))
            replacement.start()
            self.addCleanup(replacement.stop)

    def test_manifest_serializes_configured_roots_and_loads_actual_files(self):
        nested = patch.dict(os.environ, AXIOM_BENCH_INC_ROOT=str(Path(os.environ['AXIOM_BENCH_SQ_ROOT']) / 'inc'))
        nested.start()
        self.addCleanup(nested.stop)
        sq = Path(os.environ['AXIOM_BENCH_SQ_ROOT']) / 'QF_UF/example.smt2'
        inc = Path(os.environ['AXIOM_BENCH_INC_ROOT']) / 'QF_UFLIA/history.smt2'
        files = [dict(path=str(sq), track='sq', limit=60), dict(path=str(inc), track='inc', limit=60)]
        manifest = self.settings_root / 'set.json'
        batch_set.write_manifest(manifest, files, preparation_failures=[dict(path=str(inc), reason='refused')])
        data = json.loads(manifest.read_text())
        self.assertEqual([entry['path'] for entry in data['files']],
                         ['sq:QF_UF/example.smt2', 'inc:QF_UFLIA/history.smt2'])
        self.assertEqual(data['preparation_failures'][0]['path'], 'inc:QF_UFLIA/history.smt2')
        self.assertNotIn(str(self.settings_root), manifest.read_text())
        self.assertEqual(batch.cache.entries(manifest), files)


    def test_identity_has_zero_changes_and_unit_ratios(self):
        report = batch.compare([row()], [row()])
        self.assertTrue(report['accepted'])
        self.assertEqual((report['gained'], report['lost'], report['wrong']), (0, 0, 0))
        self.assertEqual(report['changed'], [])
        self.assertEqual(report['instruction_geomean'], 1)
        self.assertEqual(report['wall_geomean'], 1)

    def test_wrong_either_arm_blocks(self):
        wrong = dict(row(), wrong=1)
        for a, b in [(wrong, row()), (row(), wrong)]:
            self.assertFalse(batch.compare([a], [b])['criteria']['wrong'])

    def test_opposite_unverified_answers_are_a_contradiction_without_double_counting_known_errors(self):
        a = dict(row('sat'), validation=[dict(position=0, verdict='unverified')])
        b = dict(row('unsat'), validation=[dict(position=0, verdict='unverified')])
        result = batch.compare([a], [b])
        self.assertEqual(result['wrong'], 1)
        self.assertFalse(result['accepted'])
        known = dict(b, wrong=1, validation=[dict(position=0, verdict='WRONG')])
        self.assertEqual(batch.compare([a], [known])['wrong'], 1)
        self.assertEqual(batch.compare([a], [row('unknown')])['wrong'], 0)

    def test_net_loss_blocks_and_gain_counts(self):
        report = batch.compare([row('unknown')], [row()])
        self.assertEqual((report['gained'], report['lost']), (1, 0))
        self.assertTrue(report['criteria']['net_decided'])
        report = batch.compare([row()], [row('unknown')])
        self.assertFalse(report['criteria']['net_decided'])

    def test_later_failure_does_not_erase_valid_sq_or_incremental_answers(self):
        for track in ('sq', 'inc'):
            base = row(track=track)
            report = batch.compare([base, row()], [dict(base, response_valid=False), row()])
            self.assertEqual(report['lost'], 0)
            self.assertTrue(report['accepted'])

    def test_incremental_alignment_loss_is_listed_even_when_answer_text_is_unchanged(self):
        base = dict(row(track='inc'), expected_count=3, answers=['sat', 'sat'],
                    validation=[dict(position=i, verdict='correct', scorable=True) for i in range(2)])
        train = dict(base, validation=[base['validation'][0], dict(position=None, verdict='unverified', scorable=False)])
        report = batch.compare([base, row()], [train, row()])
        self.assertEqual(report['lost'], 1)
        self.assertEqual(len(report['changed']), 1)
        self.assertEqual(report['changed'][0]['lost'], 1)

    def test_repeated_sq_responses_do_not_double_count_known_errors(self):
        bad = dict(row('unsat'), answers=['unsat', 'sat'], wrong=1,
                   validation=[dict(position=0, verdict='WRONG', scorable=True),
                               dict(position=0, verdict='correct', scorable=False)])
        self.assertEqual(batch.compare([bad], [row()])['wrong'], 1)

    def test_fresh_and_unit_contradictions_fail_global_correctness(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            base = [dict(row('unknown'), key='base-new', path='/new'),
                    dict(row(), key='base-common', path='/common')]
            train = [dict(row(), key='train-new', path='/new'), base[1]]
            bad = dict(row('unsat'), key='bad', path='/new', wrong=1,
                       validation=[dict(position=0, verdict='WRONG')])
            files = [dict(path=r['path'], track='sq', limit=60) for r in base]
            for source in ('unit', 'fresh'):
                args = SimpleNamespace(set=root / 'batch.json', main_ref='main', train_ref='train',
                                       unit=['u=unit'] if source == 'unit' else [],
                                       fresh=root / 'fresh.json' if source == 'fresh' else None,
                                       fresh_seed='seed', cache=root / 'rows.jsonl', output=root / 'result.json')
                arms = [base, train, [bad]] if source == 'unit' else [base, train, [base[0]], [bad]]
                with patch.object(batch.cache, 'entries', return_value=files), patch.object(
                        batch.cache, 'read_rows', return_value=[]), patch.object(
                        batch.cache, 'published_votes', return_value={}), patch.object(
                        batch.cache, 'append'), patch.object(batch, 'run_arm', side_effect=arms), redirect_stdout(io.StringIO()):
                    with self.assertRaises(SystemExit):
                        batch.execute_batch(args)
                result = json.loads(args.output.read_text())
                self.assertEqual(result['wrong'], 1)
                self.assertFalse(result['criteria']['wrong'])
                self.assertFalse(result['accepted'])
                if source == 'fresh':
                    self.assertEqual(result['fresh_files'], files)

    def test_each_logic_must_meet_one_percent_of_its_files(self):
        base = [row()] * 100 + [row('unknown', 'QF_BV')]
        train = [row()] * 99 + [row('unknown')] + [row(logic='QF_BV')]
        report = batch.compare(base, train)
        self.assertTrue(report['criteria']['per_logic'])
        self.assertTrue(report['criteria']['net_decided'])
        self.assertEqual(report['per_logic']['QF_UF']['lost'], 1)
        self.assertFalse(batch.compare(base[1:], train[1:])['criteria']['per_logic'])

    def test_instruction_geomean_threshold_and_missing_counters(self):
        base = [row(), row()]
        train = [row(instructions=200), row(instructions=50)]
        report = batch.compare(base, train)
        self.assertEqual(report['instruction_geomean'], 1)
        self.assertTrue(report['criteria']['instructions'])
        self.assertTrue(batch.compare([row()], [row(instructions=102)])['criteria']['instructions'])
        self.assertFalse(batch.compare([row()], [row(instructions=103)])['criteria']['instructions'])
        self.assertFalse(batch.compare([row()], [row(instructions=None)])['criteria']['instructions'])
        self.assertFalse(batch.compare([row('unknown')], [row('unknown')])['criteria']['instructions'])

    def test_wall_is_informational_and_unpaired_rows_rejected(self):
        self.assertTrue(batch.compare([row()], [row(wall=100)])['accepted'])
        with self.assertRaises(ValueError):
            batch.compare([row()], [])
        with self.assertRaises(ValueError):
            batch.compare([row()], [dict(row(), file_sha256='b')])

    def test_incremental_prefix_counts_and_complete_history_decision(self):
        a = row(track='inc')
        a['expected_count'] = 2
        b = dict(a, answers=['sat', 'unsat'], validation=[dict(position=i, verdict='correct') for i in range(2)])
        report = batch.compare([a], [b])
        self.assertEqual(report['incremental_answers'], dict(main=1, train=2, gained=1, lost=0))
        self.assertEqual(report['gained'], 1)
        self.assertEqual(report['per_logic']['inc:QF_UF']['train'], 2)

    def test_lost_incremental_prefix_answer_blocks_even_when_neither_history_completes(self):
        a = dict(row(track='inc'), expected_count=3, answers=['sat', 'sat'],
                 validation=[dict(position=i, verdict='correct') for i in range(2)])
        b = dict(a, answers=['sat'], validation=[dict(position=0, verdict='correct')])
        report = batch.compare([a, row()], [b, row()])
        self.assertEqual(report['lost'], 1)
        self.assertEqual(report['per_logic']['inc:QF_UF']['main'], 2)
        self.assertEqual(report['per_logic']['inc:QF_UF']['train'], 1)
        self.assertFalse(report['criteria']['net_decided'])
        self.assertTrue(report['criteria']['instructions'])
        self.assertFalse(report['accepted'])

    def test_draw_is_seeded_unique_weighted_and_fresh_seed_changes_members(self):
        rows = [dict(path=str(i), logic='large' if i < 900 else 'small') for i in range(1000)]
        weights = {'large': 9, 'small': 1}
        a = batch_set.draw(rows, 100, weights, 'one')
        self.assertEqual(a, batch_set.draw(rows, 100, weights, 'one'))
        self.assertEqual(len({r['path'] for r in a}), 100)
        self.assertGreater(sum(r['logic'] == 'large' for r in a), 75)
        b = batch_set.fresh_draw(rows, 'two', weights)
        self.assertNotEqual({r['path'] for r in a}, {r['path'] for r in b})

    def test_stratified_draw_covers_small_logics_and_redistributes_shortages(self):
        rows = [dict(path=f'{logic}/{i}', logic=logic) for logic, size in
                [('large', 30), ('small', 2), ('rare', 1)] for i in range(size)]
        weights = dict(large=900, small=90, rare=1)
        selected = batch_set.draw(rows, 20, weights, 'fixed')
        self.assertEqual(Counter(r['logic'] for r in selected), dict(large=17, small=2, rare=1))
        capped = batch_set.draw(rows, 20, dict(large=1, small=900, rare=1), 'fixed')
        self.assertEqual(Counter(r['logic'] for r in capped), dict(large=17, small=2, rare=1))
        self.assertEqual(batch_set.draw(rows, 0, weights, 'fixed'), [])
        self.assertEqual(len(batch_set.draw(rows, 100, weights, 'fixed')), len(rows))
        self.assertEqual([r['logic'] for r in batch_set.draw(rows, 1, weights, 'fixed')], ['large'])

    def test_incremental_selection_replaces_preparation_failures_and_reports_exhaustion(self):
        rows = [dict(path=f'/input/{i}', logic='QF_UF') for i in range(3)]
        weights = dict(QF_UF=3)
        first = batch_set.draw(rows, 2, weights, 'seed')[0]['path']

        def prepare(path, *args):
            return dict(failure='syntax error' if str(path) == first else None)

        with patch.object(batch_set.cache, 'prepare_input', side_effect=prepare):
            selected, failures = batch_set.incremental_selection(rows, 2, weights, 'seed', Path('/cache'))
            self.assertEqual({r['path'] for r in selected}, {r['path'] for r in rows} - {first})
            self.assertEqual(failures, [dict(path=first, reason='syntax error')])
            with self.assertRaisesRegex(RuntimeError, 'prepared histories'):
                batch_set.incremental_selection(rows, 3, weights, 'seed', Path('/cache'))

    def test_materializer_reuses_matching_bytes_and_checks_extracted_hash(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            identity = 'non-incremental/QF_UF/family/a.smt2'
            expected = hashlib.sha256(b'input').hexdigest()

            def extract(archive, keys, destination):
                path = destination / 'inputs' / identity
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b'input')
                keys[identity] = dict(sha256=expected, bytes=5)

            with patch.object(batch_set, 'extract_archive', side_effect=extract) as extraction:
                paths = batch_set.materialize([identity], {identity: expected}, root)
                self.assertEqual(paths[identity].read_bytes(), b'input')
                self.assertEqual(batch_set.materialize([identity], {identity: expected}, root), paths)
                self.assertEqual(extraction.call_count, 1)
                with self.assertRaisesRegex(ValueError, 'hash mismatch'):
                    batch_set.materialize([identity], {identity: 'wrong'}, root)

    def test_absolute_tree_binary_lookup_never_needs_git_ref_resolution(self):
        with patch.object(batch.head_binary, 'source_inputs', return_value={}) as inputs, patch.object(
                batch.head_binary, 'source_key', return_value='key'), patch.object(
                batch.head_binary, 'verified_binary', return_value=Path('/binary')):
            self.assertEqual(batch.binary('/source-tree', 'certify', 'w', batch.cache.LEASE), Path('/binary'))
            inputs.assert_called_once_with(Path('/source-tree'), None)

    def test_fixed_seed_screen_does_not_depend_on_worker_count(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            inc = root / 'incremental/QF_UF'
            inc.mkdir(parents=True)
            (inc / '0.smt2').write_text('')
            identities = [f'non-incremental/QF_UF/family/{i}.smt2' for i in range(8)]
            ordered = list(batch_set.weighted_order({'QF_UF': identities}, {'QF_UF': 8}, 'fixed'))
            paths = {identity: root / 'sq' / Path(identity).relative_to('non-incremental') for identity in identities}
            solved = {str(paths[identity]) for _, identity in ordered[:3] + ordered[7:]}
            population = [(identity, 'QF_UF', 'sha') for identity in identities]

            def run(binary, entries, *args):
                return [dict(e, key=e['path'] + str(e['limit']), wall=1,
                             answers=['sat'] if e['path'] in solved else [], file_sha256='sha') for e in entries]

            results = []
            for jobs in (1, 8):
                output = root / str(jobs)
                argv = ['batch_set.py', '--sq-binary', '/sq', '--inc-binary', '/inc', '--worker', 'w',
                        '--jobs', str(jobs), '--seed', 'fixed', '--output', str(output)]
                with patch.object(batch_set, 'PREPARE_COUNT', 8), patch.object(
                        batch_set, 'FRESH_POOL_SIZE', 2), patch.object(batch_set, 'COUNTS',
                        dict(decided=3, undecided=2, incremental=1, fresh=1)), patch.object(
                        batch_set, 'INC_ROOT', inc.parent), patch.object(batch_set, 'SQ_ROOT', root / 'sq'), patch.dict(
                        os.environ, AXIOM_BENCH_SQ_ROOT=str(root / 'sq'), AXIOM_BENCH_INC_ROOT=str(inc.parent)), patch.object(batch_set.gzip, 'open',
                        side_effect=lambda *a: io.StringIO('{"results":[{"file":{"logic":"QF_UF"}}]}')), patch.object(
                        batch_set.sqlite3, 'connect') as db, patch.object(
                        batch_set, 'materialize', side_effect=lambda requested, *a: {p: paths[p] for p in requested}), patch.object(
                        batch_set.cache, 'published_votes', return_value={}), patch.object(
                        batch_set.cache, 'read_rows', return_value=[]), patch.object(
                        batch_set.cache, 'run_files', side_effect=run), patch.object(
                        batch_set.cache, 'prepare_input', return_value=dict(failure=None)), patch.object(
                        batch_set.cache, 'validate', side_effect=lambda r, _: dict(
                            r, wrong=0, response_valid=True, expected_count=1,
                            validation=[dict(verdict='correct' if r['answers'] == ['sat'] else 'undecided')])), patch.object(
                        batch.sys, 'argv', argv), redirect_stdout(io.StringIO()):
                    db.return_value.__enter__.return_value.execute.return_value.fetchall.return_value = population
                    batch_set.main()
                results.append(json.loads((output / 'batch.json').read_text()))
            self.assertEqual(results[0]['files'], results[1]['files'])
            self.assertEqual(results[0]['screened'], {'decided': 4, 'undecided': 4})
            self.assertEqual(results[1]['screened'], results[0]['screened'])


if __name__ == '__main__':
    unittest.main()
