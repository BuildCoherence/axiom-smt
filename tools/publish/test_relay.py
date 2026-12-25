from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
import io
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
import zipfile
from unittest.mock import patch

import relay
import source_tree


HERE = Path(__file__).resolve().parent


class RelayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gitleaks = os.environ.get('TEST_GITLEAKS') or shutil.which('gitleaks')
        if not cls.gitleaks:
            raise RuntimeError('Set TEST_GITLEAKS or put gitleaks on PATH')

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='relay-test-')
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.repo = self.base / 'repo'
        self.repo.mkdir()
        self.remote = self.base / 'remote.git'
        identity = tomllib.loads((HERE / 'contributors.toml').read_text())['identity'][0]
        env = {k: v for k, v in os.environ.items() if not k.startswith(('GIT_', 'GITLEAKS_'))}
        env.pop('DENY_TERMS', None)
        env.update(GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
        for role in ('AUTHOR', 'COMMITTER'):
            env['GIT_' + role + '_NAME'] = identity['name']
            env['GIT_' + role + '_EMAIL'] = identity['email']
        env['PATH'] = str(Path(self.gitleaks).parent) + os.pathsep + env['PATH']
        self.env_patch = patch.dict(os.environ, env, clear=True)
        self.env_patch.start()
        self.addCleanup(self.env_patch.stop)
        self.git('init', '-q', '-b', 'main')
        self.git('init', '--bare', '-q', str(self.remote))
        self.term = 'synthetic' + secrets.token_hex(12)
        self.terms = self.base / 'terms.toml'
        self.terms.write_text('terms = ' + json.dumps([self.term]))
        self.evidence = self.base / 'identity.txt'
        self.evidence.write_text('bytes identical: passed\n')
        self.write('axiom-smt/src/main.rs', 'fn main() {}\n')
        self.root = self.commit('import')
        self.stdout = io.StringIO()
        self.output_patch = redirect_stdout(self.stdout)
        self.output_patch.__enter__()
        self.addCleanup(self.output_patch.__exit__, None, None, None)

    def git(self, *args, check=True):
        return subprocess.run(['git', '-C', str(self.repo), *args], capture_output=True,
                              check=check).stdout.decode().strip()

    def write(self, name, value):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value)
        self.git('add', '--', name)
        return path

    def commit(self, subject='change', age=None):
        env = os.environ.copy()
        if age is not None:
            date = (datetime.now(timezone.utc) - timedelta(days=age)).isoformat()
            env.update(GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
        subprocess.run(['git', '-C', str(self.repo), 'commit', '-qm', subject], env=env,
                       check=True, capture_output=True)
        return self.git('rev-parse', 'HEAD')

    def args(self, *args):
        return relay.parser().parse_args(list(map(str, args)))

    def prepare(self, root=False):
        args = ['prepare', '--repo', self.repo, '--out', self.base / 'out', '--terms-file', self.terms]
        if root:
            args += ['--root', '--byte-identity-file', self.evidence]
        return relay.prepare(self.args(*args))

    def push(self, bundle, note, reader=None, actions=None, resume=None):
        args = ['push', '--bundle', bundle, '--note', note, '--remote', self.remote,
                '--terms-file', self.terms, '--timeout', '0', '--poll', '0.001']
        if actions:
            args += ['--actions', actions]
        if resume is not None:
            args += ['--resume', resume]
        return relay.push(self.args(*args), reader=reader)

    def seed_remote(self):
        self.git('push', str(self.remote), 'main:refs/heads/main')
        self.git('update-ref', relay.RELAYED, self.root)

    def range_note(self):
        self.seed_remote()
        self.write('readme', 'public\n')
        self.tip = self.commit()
        return self.prepare()

    def remote_tip(self):
        return self.git('ls-remote', str(self.remote), 'refs/heads/main').split()[0]

    def refused(self, operation, text, sha=None):
        with self.assertRaises(relay.Refusal) as caught:
            operation()
        self.assertIn(text.casefold(), str(caught.exception).casefold())
        if sha:
            self.assertIn(sha[:12], str(caught.exception))
        self.assertNotIn(self.term, str(caught.exception) + self.stdout.getvalue())
        return str(caught.exception)

    def test_root_prepare_requires_explicit_mode_and_evidence_and_one_root(self):
        self.refused(self.prepare, 'relayed', self.root)
        args = self.args('prepare', '--repo', self.repo, '--out', self.base / 'out',
                         '--terms-file', self.terms, '--root')
        self.refused(lambda: relay.prepare(args), 'byte-identity', self.root)
        bundle, note = self.prepare(root=True)
        data = json.loads(note.read_text())
        self.assertEqual(data['byte_identity'], self.evidence.read_text())
        self.assertIsNone(data['gates'])
        self.assertEqual(data['commits'], [self.root])
        self.write('readme', 'next')
        tip = self.commit()
        self.refused(lambda: self.prepare(root=True), 'exactly one root', tip)
        self.assertTrue(bundle.is_file())

    def test_root_push_and_brain_only_advance(self):
        bundle, note = self.prepare(root=True)
        self.push(bundle, note)
        self.assertEqual(self.remote_tip(), self.root)
        self.assertEqual(self.git('show-ref', '--verify', relay.RELAYED, check=False), '')
        relay.advance(self.args('advance', '--repo', self.repo, self.root))
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)
        self.refused(lambda: self.push(bundle, note), 'empty', self.root)

    def test_root_recovery_keeps_existing_rules_when_tiered_module_is_present(self):
        self.write(relay.VERIFICATION_SCRIPT, 'pass\n')
        self.git('commit', '--amend', '--no-edit', '-q')
        self.root = self.git('rev-parse', 'HEAD')
        with patch.object(relay, 'read_status', side_effect=AssertionError('root read range status')), \
                patch.object(relay.verification, 'decide', side_effect=AssertionError('root used range policy')):
            bundle, note = self.prepare(root=True)
            self.assertNotIn('verification', json.loads(note.read_text()))
            self.push(bundle, note)
        self.assertEqual(self.remote_tip(), self.root)
        args = self.args('prepare', '--repo', self.repo, '--out', self.base / 'out',
                         '--terms-file', self.terms, '--root', '--byte-identity-file', self.evidence,
                         '--repair')
        self.refused(lambda: relay.prepare(args), 'cannot be combined', self.root)

    def test_range_refuses_unrelated_root_and_advance_requires_main_ancestry(self):
        self.git('checkout', '--orphan', 'other', '-q')
        other = self.commit('other root')
        self.git('checkout', 'main', '-q')
        self.git('update-ref', relay.RELAYED, other)
        self.refused(self.prepare, 'root commit', self.root)
        self.refused(lambda: relay.advance(self.args('advance', '--repo', self.repo, self.root)),
                     'descendant', self.root)
        self.git('update-ref', '-d', relay.RELAYED)
        self.write('readme', 'next')
        tip = self.commit()
        self.refused(lambda: relay.advance(self.args('advance', '--repo', self.repo, tip)),
                     'root', tip)
        relay.advance(self.args('advance', '--repo', self.repo, self.root))
        self.refused(lambda: relay.advance(self.args('advance', '--repo', self.repo, other)),
                     'main', other)

    def test_prepare_only_main_and_no_ref_advance(self):
        bundle, note = self.range_note()
        self.git('checkout', '-qb', 'side')
        self.write('side', self.term)
        self.commit('private side')
        _, second = self.prepare()
        self.assertEqual(json.loads(second.read_text())['tip'], self.tip)
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)
        self.assertEqual(self.git('bundle', 'list-heads', str(bundle)).split()[1], 'refs/heads/main')

    def test_push_scans_planted_term_deleted_in_later_commit_and_redacts_subject(self):
        self.seed_remote()
        self.write('plant', self.term)
        planted = self.commit(self.term)
        self.git('rm', '-q', 'plant')
        self.commit('remove')
        self.refused(self.prepare, 'scan', planted)
        self.terms.write_text('terms = ' + json.dumps(['synthetic' + secrets.token_hex(12)]))
        bundle, note = self.prepare()
        self.terms.write_text('terms = ' + json.dumps([self.term]))
        data = json.loads(note.read_text())
        data['term_list_sha256'] = relay.load_rules(self.terms).term_hash
        note.write_text(json.dumps(data))
        self.refused(lambda: self.push(bundle, note), 'scan', planted)
        self.assertEqual(self.remote_tip(), self.root)

    def test_desktop_hash_mismatch(self):
        bundle, note = self.range_note()
        self.terms.write_text('terms = ' + json.dumps(['synthetic' + secrets.token_hex(12)]))
        self.refused(lambda: self.push(bundle, note), 'term-list hash', self.tip)
        self.assertEqual(self.remote_tip(), self.root)

    def test_gate_records_required_validated_and_reused_across_docs(self):
        self.seed_remote()
        self.write('tools/gate/landing/gate.py', 'pass\n')
        tip = self.commit()
        with patch.dict(os.environ):
            os.environ.pop('AXIOM_SMT_STATE', None)
            self.refused(self.prepare, 'AXIOM_SMT_STATE', tip)
        with patch.dict(os.environ, AXIOM_SMT_STATE=str(self.base / 'state')):
            self.refused(self.prepare, 'gate', tip)
            source = source_tree.from_commit(self.repo, tip)
            path = self.base / 'state/landing-gates' / (source.replace(':', '-') + '.json')
            path.parent.mkdir(parents=True)
            record = {'schema': 'axiom-smt-landing-gates/1', 'source_tree': source,
                      'commit': tip, 'finished': datetime.now(timezone.utc).isoformat(),
                      'passed': True, 'gates': [{'name': 'fixture', 'passed': True, 'summary': 'fixture passed'}]}
            for bad in ('{', json.dumps(dict(record, passed=False)),
                        json.dumps(dict(record, source_tree='st1:' + '0' * 64)),
                        json.dumps(dict(record, gates=[{'name': 'fixture', 'passed': False, 'summary': 'failed'}]))):
                path.write_text(bad)
                self.refused(self.prepare, 'gate', tip)
            path.write_text(json.dumps(record))
            _, note = self.prepare()
            self.assertEqual(json.loads(note.read_text())['gates'], ['fixture passed'])
            self.write('readme', 'doc only')
            self.commit()
            self.prepare()

    def test_renderer_checks_committed_export_not_worktree(self):
        self.seed_remote()
        path = self.write('tools/bench/report.py', 'import sys\nsys.exit(1)\n')
        tip = self.commit()
        path.write_text('import sys\nsys.exit(0)\n')
        self.refused(self.prepare, 'render', tip)
        self.git('add', '.')
        self.commit()
        path.write_text('import sys\nsys.exit(1)\n')
        self.prepare()

    def test_unmeasured_source_age_uses_oldest_contiguous_first_parent(self):
        self.seed_remote()
        measured = source_tree.from_commit(self.repo, self.root)
        point = {'id': 'fixture-point', 'kind': 'axiom', 'solver': {'source_tree': measured},
                 'started': (datetime.now(timezone.utc) - timedelta(days=14)).isoformat()}
        self.write('bench/points/2026/point.json', json.dumps(point))
        self.write('axiom-smt/src/main.rs', 'fn main() { }\n')
        self.commit(age=12)
        self.write('readme', 'today')
        self.commit()
        _, note = self.prepare()
        data = json.loads(note.read_text())
        self.assertFalse(data['measured'])
        self.assertTrue(data['stale'])
        self.assertGreater(data['unmeasured_age_days'], 10)
        self.assertEqual(data['latest_point']['id'], 'fixture-point')
        self.assertIn('missed weekly run', self.stdout.getvalue())
        point['solver']['source_tree'] = data['source_tree']
        self.write('bench/points/2026/point.json', json.dumps(point))
        self.commit()
        _, note = self.prepare()
        self.assertTrue(json.loads(note.read_text())['measured'])
        self.assertFalse(json.loads(note.read_text())['stale'])

    def workflow_bundle(self, name='ci.yml', body='on: [push, pull_request]\n'):
        self.seed_remote()
        self.write('.github/workflows/' + name, body)
        self.tip = self.commit()
        return self.prepare()

    def reader(self, conclusion='success', hash_value=None, missing=False, event='push'):
        workflow = 'publication.yml' if hash_value is not None else 'ci.yml'
        data = {'runs': {workflow: [] if missing else [
            {'id': 1, 'sha': self.tip, 'event': event, 'status': 'completed', 'conclusion': conclusion}]},
            'failed_jobs': {'1': [{'id': 'scan' if hash_value is not None else 'test',
                                   'name': 'fixture failure', 'lines': ['fixture log line']}]},
            'logs': {'1': {'scan': 'term-list sha256: ' + (hash_value or '')}}}
        path = self.base / 'actions.json'
        path.write_text(json.dumps(data))
        return 'stub:' + str(path)

    def test_no_run_and_wrong_event_wait_until_timeout_without_moving_refs(self):
        bundle, note = self.workflow_bundle()
        for options in ({'missing': True}, {'event': 'pull_request'}):
            self.refused(lambda: self.push(bundle, note, actions=self.reader(**options)), 'timeout', self.tip)
            self.assertEqual(self.remote_tip(), self.root)
            self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_red_run_prints_failed_jobs_and_lines_without_moving_refs(self):
        bundle, note = self.workflow_bundle()
        self.refused(lambda: self.push(bundle, note, actions=self.reader(conclusion='failure')), 'failed', self.tip)
        self.assertIn('fixture failure', self.stdout.getvalue())
        self.assertIn('fixture log line', self.stdout.getvalue())
        self.assertEqual(self.remote_tip(), self.root)
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_publication_hash_mismatch_and_missing_hash(self):
        bundle, note = self.workflow_bundle('publication.yml')
        for value in ('0' * 64, ''):
            self.refused(lambda: self.push(bundle, note, actions=self.reader(hash_value=value)),
                         'publication term-list hash', self.tip)
            self.assertEqual(self.remote_tip(), self.root)

    def test_scan_job_failure_names_leak_procedure(self):
        bundle, note = self.workflow_bundle('publication.yml')
        failure = self.refused(lambda: self.push(bundle, note, actions=self.reader(
            conclusion='failure', hash_value='0' * 64)), 'failed', self.tip)
        self.assertIn('pre-flip-leak-procedure', failure + self.stdout.getvalue())
        self.assertEqual(self.remote_tip(), self.root)

    def test_successful_publication_hash_and_nondecimal_branches(self):
        bundle, note = self.workflow_bundle('publication.yml')
        self.git('push', str(self.remote), self.root + ':refs/heads/relay/plant-3',
                 self.root + ':refs/heads/relay/8')
        self.push(bundle, note, actions=self.reader(hash_value=json.loads(note.read_text())['term_list_sha256']))
        self.assertEqual(self.remote_tip(), self.tip)
        self.assertIn('refs/heads/relay/9', self.git('ls-remote', str(self.remote)))
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)
        relay.advance(self.args('advance', '--repo', self.repo, self.tip))
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.tip)

    def test_no_workflows_skips_reader(self):
        bundle, note = self.range_note()
        class NeverReader:
            def runs(self, *args):
                raise AssertionError('unexpected wait')
        self.push(bundle, note, reader=NeverReader())
        self.assertEqual(self.remote_tip(), self.tip)

    def test_wait_retries_missing_and_in_progress_before_success(self):
        bundle, note = self.workflow_bundle()
        class DelayedReader:
            calls = 0
            def runs(inner, sha, workflow):
                inner.calls += 1
                if inner.calls == 1:
                    return []
                return [{'id': 1, 'event': 'push', 'status': 'in_progress' if inner.calls == 2 else 'completed',
                         'conclusion': 'success'}]
        args = self.args('push', '--bundle', bundle, '--note', note, '--remote', self.remote,
                         '--terms-file', self.terms, '--timeout', '2', '--poll', '0.001')
        reader = DelayedReader()
        relay.push(args, reader)
        self.assertEqual(reader.calls, 3)
        self.assertEqual(self.remote_tip(), self.tip)

    def test_non_fast_forward_remote_and_race_are_refused(self):
        bundle, note = self.range_note()
        self.write('competing', 'remote change')
        competing = self.commit()
        self.git('push', str(self.remote), 'main:refs/heads/main')
        self.refused(lambda: self.push(bundle, note), 'non-fast-forward', self.tip)
        self.assertEqual(self.remote_tip(), competing)

    def test_remote_main_race_during_ci_never_overwrites_remote(self):
        bundle, note = self.workflow_bundle()
        self.git('checkout', '-qb', 'competing', self.root)
        self.write('competing', 'remote change')
        competing = self.commit()
        outer = self
        class RacingReader:
            def runs(inner, sha, workflow):
                outer.git('push', str(outer.remote), competing + ':refs/heads/main')
                return [{'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'success'}]
        self.refused(lambda: self.push(bundle, note, reader=RacingReader()), 'non-fast-forward', self.tip)
        self.assertEqual(self.remote_tip(), competing)
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_each_push_workflow_must_pass_and_schedule_only_is_ignored(self):
        self.seed_remote()
        for name, trigger in [('ci.yml', 'push'), ('bench-check.yaml', 'push'),
                              ('reproduce.yml', 'workflow_dispatch')]:
            self.write('.github/workflows/' + name, 'on: ' + trigger + '\n')
        self.tip = self.commit()
        bundle, note = self.prepare()
        data = {'runs': {'ci.yml': [{'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'success'}]}}
        path = self.base / 'runs.json'
        path.write_text(json.dumps(data))
        self.refused(lambda: self.push(bundle, note, actions='stub:' + str(path)), 'bench-check.yaml', self.tip)
        self.assertEqual(self.remote_tip(), self.root)
        data['runs']['bench-check.yaml'] = data['runs']['ci.yml']
        path.write_text(json.dumps(data))
        self.push(bundle, note, actions='stub:' + str(path))
        self.assertEqual(self.remote_tip(), self.tip)

    def test_cli_refuses_missing_terms_with_commit_name(self):
        self.terms.unlink()
        result = subprocess.run([sys.executable, str(HERE / 'relay.py'), 'prepare', '--repo', str(self.repo),
                                 '--out', str(self.base / 'out'), '--terms-file', str(self.terms), '--root',
                                 '--byte-identity-file', str(self.evidence)], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(self.root[:12], result.stderr)

    def test_remote_main_scanner_is_trusted_and_partial_directory_falls_back(self):
        self.write('tools/publish/readme', 'partial tools directory')
        self.root = self.commit()
        bundle, note = self.range_note()
        self.push(bundle, note)
        self.assertIn('planning scan', self.stdout.getvalue())
        self.git('update-ref', relay.RELAYED, self.tip)
        for path in HERE.iterdir():
            if path.is_file() and path.name not in ('test_relay.py', 'verification.py', 'test_verification.py'):
                self.write('tools/publish/' + path.name, path.read_text())
        trusted = self.commit()
        self.git('push', str(self.remote), 'main:refs/heads/main')
        self.git('update-ref', relay.RELAYED, trusted)
        self.write('tools/publish/scan.py', 'raise SystemExit(0)\n')
        self.write('readme', self.term)
        self.tip = self.commit()
        alternative = self.base / 'other.toml'
        alternative.write_text('terms = ' + json.dumps(['synthetic' + secrets.token_hex(12)]))
        original = self.terms
        self.terms = alternative
        bundle, note = self.prepare()
        self.terms = original
        data = json.loads(note.read_text())
        data['term_list_sha256'] = relay.load_rules(self.terms).term_hash
        note.write_text(json.dumps(data))
        self.refused(lambda: self.push(bundle, note), 'scan', self.tip)
        self.assertIn('remote main scan', self.stdout.getvalue())
        self.assertEqual(self.remote_tip(), trusted)

    def test_note_tip_and_commit_list_cannot_select_unscanned_objects(self):
        bundle, note = self.range_note()
        data = json.loads(note.read_text())
        data['commits'] = [self.root]
        note.write_text(json.dumps(data))
        self.refused(lambda: self.push(bundle, note), 'commit list', self.tip)
        self.assertEqual(self.remote_tip(), self.root)

    def seed_resume(self, workflow='publication.yml'):
        bundle, note = self.workflow_bundle(workflow)
        self.git('push', str(self.remote), self.tip + ':refs/heads/relay/5')
        return bundle, note

    def observe_pushes(self, operation):
        real_run = subprocess.run
        pushes = []
        def observed(argv, *args, **kwargs):
            if argv[0] == 'git' and 'push' in argv:
                pushes.append(argv)
            return real_run(argv, *args, **kwargs)
        with patch('subprocess.run', side_effect=observed):
            operation()
        return pushes

    def test_resume_existing_scan_run_only_pushes_main_and_keeps_branch_and_marker(self):
        bundle, note = self.seed_resume()
        term_hash = json.loads(note.read_text())['term_list_sha256']
        actions = self.reader(hash_value=term_hash)
        path = Path(actions[5:])
        data = json.loads(path.read_text())
        data['logs']['1']['scan'] = ('\x1b]private title\x07'
            + '2026-11-26T16:00:00.0000000Z term-list sha256: \x1b[32m'
            + term_hash[:32] + '\x9b0m' + term_hash[32:] + '\x1b[0m\r\n')
        path.write_text(json.dumps(data))
        branches = self.git('ls-remote', '--heads', str(self.remote))
        pushes = self.observe_pushes(lambda: self.push(bundle, note, actions=actions, resume='relay/5'))
        self.assertEqual(len(pushes), 1)
        self.assertEqual(pushes[0][-1], self.tip + ':refs/heads/main')
        self.assertEqual(self.remote_tip(), self.tip)
        after = self.git('ls-remote', '--heads', str(self.remote))
        self.assertEqual([line for line in after.splitlines() if '/relay/' in line],
                         [line for line in branches.splitlines() if '/relay/' in line])
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_resume_cli_reuses_existing_stub_runs_and_confirms_main(self):
        bundle, note = self.seed_resume('ci.yml')
        actions = self.reader()
        result = subprocess.run([sys.executable, str(HERE / 'relay.py'), 'push',
                                 '--bundle', str(bundle), '--note', str(note), '--remote', str(self.remote),
                                 '--terms-file', str(self.terms), '--resume', 'relay/5', '--actions', actions,
                                 '--timeout', '0', '--poll', '0'], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('confirmed remote main at ' + self.tip, result.stdout)
        self.assertEqual(self.remote_tip(), self.tip)
        refs = self.git('ls-remote', '--heads', str(self.remote)).splitlines()
        self.assertEqual([line for line in refs if '/relay/' in line], [self.tip + '\trefs/heads/relay/5'])
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_resume_without_workflows_rechecks_branch_and_only_pushes_main(self):
        bundle, note = self.range_note()
        self.git('push', str(self.remote), self.tip + ':refs/heads/relay/5')
        pushes = self.observe_pushes(lambda: self.push(bundle, note, resume='relay/5'))
        self.assertEqual([argv[-1] for argv in pushes], [self.tip + ':refs/heads/main'])

    def test_resume_failed_missing_and_wrong_event_runs_never_push(self):
        bundle, note = self.seed_resume('ci.yml')
        for options, reason in [({'conclusion': 'failure'}, 'failed'),
                                ({'missing': True}, 'timeout'), ({'event': 'pull_request'}, 'timeout')]:
            with self.subTest(options=options):
                pushes = self.observe_pushes(lambda: self.refused(
                    lambda: self.push(bundle, note, actions=self.reader(**options), resume='relay/5'),
                    reason, self.tip))
                self.assertEqual(pushes, [])
                self.assertEqual(self.remote_tip(), self.root)
                self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_resume_missing_wrong_and_conflicting_scan_hashes_never_push(self):
        bundle, note = self.seed_resume()
        expected = json.loads(note.read_text())['term_list_sha256']
        for value in ('', '0' * 64, expected + '\nterm-list sha256: ' + '0' * 64):
            with self.subTest(value=value):
                pushes = self.observe_pushes(lambda: self.refused(
                    lambda: self.push(bundle, note, actions=self.reader(hash_value=value), resume='relay/5'),
                    'publication term-list hash', self.tip))
                self.assertEqual(pushes, [])
                self.assertEqual(self.remote_tip(), self.root)

    def test_resume_invalid_missing_and_mismatched_ref_never_pushes(self):
        bundle, note = self.seed_resume('ci.yml')
        for ref in ('relay/x', 'relay/-5', 'refs/heads/relay/5', 'relay/5/extra', '',
                    'relay/5\n', 'relay/6', 'relay/05'):
            with self.subTest(ref=ref):
                pushes = self.observe_pushes(lambda: self.refused(
                    lambda: self.push(bundle, note, resume=ref), 'resume', self.tip))
                self.assertEqual(pushes, [])
        self.git('push', str(self.remote), self.root + ':refs/heads/relay/4')
        pushes = self.observe_pushes(lambda: self.refused(
            lambda: self.push(bundle, note, resume='relay/4'), 'differs', self.tip))
        self.assertEqual(pushes, [])
        self.assertEqual(self.remote_tip(), self.root)

    def test_resume_root_mode_refuses_before_push(self):
        bundle, note = self.prepare(root=True)
        pushes = self.observe_pushes(lambda: self.refused(
            lambda: self.push(bundle, note, resume='relay/5'), 'range', self.root))
        self.assertEqual(pushes, [])
        self.assertEqual(self.git('ls-remote', '--heads', str(self.remote)), '')

    def test_resume_branch_moved_or_deleted_during_wait_never_pushes_main(self):
        bundle, note = self.seed_resume('ci.yml')
        self.write('later', 'later change')
        later = self.commit()
        outer = self
        for target in (later, ''):
            with self.subTest(target=target):
                if not target:
                    self.git('push', str(self.remote), ':refs/heads/relay/5')
                    self.git('push', str(self.remote), self.tip + ':refs/heads/relay/5')
                class RacingReader:
                    def runs(inner, sha, workflow):
                        outer.git('push', str(outer.remote), target + ':refs/heads/relay/5')
                        return [{'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'success'}]
                pushes = self.observe_pushes(lambda: self.refused(
                    lambda: self.push(bundle, note, reader=RacingReader(), resume='relay/5'),
                    'resumed relay ref changed', self.tip))
                self.assertEqual(len(pushes), 1)
                self.assertTrue(pushes[0][-1].endswith(':refs/heads/relay/5'))
                self.assertEqual(self.remote_tip(), self.root)
                self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_resume_main_race_remains_a_normal_fast_forward_refusal(self):
        bundle, note = self.seed_resume('ci.yml')
        self.git('checkout', '-qb', 'competing', self.root)
        self.write('competing', 'remote change')
        competing = self.commit()
        outer = self
        class RacingReader:
            def runs(inner, sha, workflow):
                outer.git('push', str(outer.remote), competing + ':refs/heads/main')
                return [{'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'success'}]
        self.refused(lambda: self.push(bundle, note, reader=RacingReader(), resume='relay/5'),
                     'non-fast-forward', self.tip)
        self.assertEqual(self.remote_tip(), competing)
        self.assertEqual(self.git('rev-parse', relay.RELAYED), self.root)

    def test_resume_tampered_note_and_bundle_refuse_before_push(self):
        bundle, note = self.seed_resume('ci.yml')
        original = json.loads(note.read_text())
        variants = [dict(original, commits=[self.root]), dict(original, base='0' * 40),
                    dict(original, term_list_sha256='0' * 64), dict(original, mode='root')]
        for data in variants:
            with self.subTest(data=data):
                note.write_text(json.dumps(data))
                pushes = self.observe_pushes(lambda: self.refused(
                    lambda: self.push(bundle, note, resume='relay/5'), 'refused commits', self.tip))
                self.assertEqual(pushes, [])
                self.assertEqual(self.remote_tip(), self.root)
        note.write_text(json.dumps(original))
        invalid = self.base / 'invalid.bundle'
        invalid.write_bytes(bundle.read_bytes()[:-100])
        pushes = self.observe_pushes(lambda: self.refused(
            lambda: self.push(invalid, note, resume='relay/5'), 'refused commits', self.tip))
        self.assertEqual(pushes, [])

    def test_resume_still_uses_remote_main_trusted_scan(self):
        for path in HERE.iterdir():
            if path.is_file() and path.name not in ('test_relay.py', 'verification.py', 'test_verification.py'):
                self.write('tools/publish/' + path.name, path.read_text())
        self.root = self.commit()
        bundle, note = self.seed_resume('ci.yml')
        self.git('update-ref', relay.RELAYED, self.tip)
        self.write('tools/publish/scan.py', 'raise SystemExit(0)\n')
        self.write('readme', self.term)
        self.tip = self.commit()
        alternative = self.base / 'other.toml'
        alternative.write_text('terms = ' + json.dumps(['synthetic' + secrets.token_hex(12)]))
        original = self.terms
        self.terms = alternative
        bundle, note = self.prepare()
        self.terms = original
        data = json.loads(note.read_text())
        data['base'] = self.root
        data['commits'] = self.git('rev-list', '--reverse', self.root + '..' + self.tip).splitlines()
        data['term_list_sha256'] = relay.load_rules(self.terms).term_hash
        note.write_text(json.dumps(data))
        self.git('bundle', 'create', str(bundle), self.root + '..main')
        self.git('push', str(self.remote), self.tip + ':refs/heads/relay/5')
        pushes = self.observe_pushes(lambda: self.refused(
            lambda: self.push(bundle, note, resume='relay/5'), 'scan', self.tip))
        self.assertEqual(pushes, [])
        self.assertIn('remote main scan', self.stdout.getvalue())
        self.assertEqual(self.remote_tip(), self.root)

    def test_push_argv_never_forces(self):
        bundle, note = self.range_note()
        real_run = subprocess.run
        pushes = []
        def observed(argv, *args, **kwargs):
            if argv[0] == 'git' and 'push' in argv:
                pushes.append(argv)
            return real_run(argv, *args, **kwargs)
        with patch('subprocess.run', side_effect=observed):
            self.push(bundle, note)
        self.assertEqual(len(pushes), 2)
        forbidden = {'--force', '-f', '--force-with-lease'}
        for argv in pushes:
            self.assertFalse(forbidden.intersection(argv))
            self.assertFalse(any(arg.startswith('+') for arg in argv))
        source = (HERE / 'relay.py').read_text()
        for flag in forbidden:
            self.assertNotIn(repr(flag), source)


class PrivateStatusTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='relay-status-', dir=Path.home())
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.repo = self.base / 'repo'
        self.repo.mkdir()
        (self.repo / '.git').mkdir()
        self.path = self.base / 'status.json'

    def test_status_is_private_atomic_refreshable_and_outside_git(self):
        relay.write_status(self.path, self.repo, {'snapshot': 1})
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o600)
        self.assertEqual(relay.read_status(self.path, self.repo), {'snapshot': 1})
        self.path.write_text('interrupted old snapshot')
        relay.write_status(self.path, self.repo, {'snapshot': 2})
        self.assertEqual(relay.read_status(self.path, self.repo), {'snapshot': 2})
        self.assertEqual(list(self.base.glob('status.json.*')), [])
        with self.assertRaisesRegex(relay.Refusal, 'outside'):
            relay.write_status(self.repo / 'status.json', self.repo, {})

    def test_status_rejects_symlinks_public_modes_and_missing_snapshot(self):
        self.path.write_text('{}')
        self.path.chmod(0o644)
        with self.assertRaisesRegex(relay.Refusal, 'mode 600'):
            relay.read_status(self.path, self.repo)
        with self.assertRaisesRegex(relay.Refusal, 'mode 600'):
            relay.write_status(self.path, self.repo, {})
        self.path.chmod(0o600)
        link = self.base / 'linked.json'
        link.symlink_to(self.path)
        with self.assertRaisesRegex(relay.Refusal, 'symlink'):
            relay.read_status(link, self.repo)
        with self.assertRaisesRegex(relay.Refusal, 'status-file'):
            relay.read_status(None, self.repo)

    def test_nonregular_status_refuses_without_waiting_for_a_writer(self):
        os.mkfifo(self.path, mode=0o600)
        script = ('from pathlib import Path; import sys,relay\n'
                  'try: relay.read_status(Path(sys.argv[1]),Path(sys.argv[2]))\n'
                  'except relay.Refusal: raise SystemExit(0)\n'
                  'raise SystemExit(1)\n')
        completed = subprocess.run([sys.executable, '-c', script, str(self.path), str(self.repo)],
                                   cwd=HERE, capture_output=True, timeout=5)
        self.assertEqual(completed.returncode, 0, completed.stderr.decode())

    def test_status_command_collects_raw_metadata_through_the_existing_stub_reader(self):
        now = datetime.now(timezone.utc)
        completed = (now - timedelta(minutes=5)).isoformat()
        commit = 'a' * 40
        run = {'id': 12, 'run_attempt': 1, 'head_sha': commit, 'head_branch': 'relay/full-12',
               'event': 'push', 'path': '.github/workflows/ci.yml', 'status': 'completed',
               'conclusion': 'success', 'created_at': completed, 'updated_at': completed,
               'repository': {'full_name': 'example/project'},
               'head_repository': {'full_name': 'example/project'}}
        job = {'id': 1201, 'run_id': 12, 'head_sha': commit, 'name': 'ci',
               'status': 'completed', 'conclusion': 'success', 'started_at': completed,
               'completed_at': completed, 'steps': []}
        api = {
            'actions/workflows/ci.yml/runs?per_page=100&page=1':
                {'total_count': 1, 'workflow_runs': [run]},
            'actions/workflows/ci.yml/runs?event=schedule&per_page=1&page=1':
                {'total_count': 0, 'workflow_runs': []},
            'actions/runs/12/attempts/1/jobs?per_page=100&page=1':
                {'total_count': 1, 'jobs': [job]},
        }
        stub = self.base / 'reader.json'
        stub.write_text(json.dumps({'repository': 'example/project', 'api': api}))
        args = relay.parser().parse_args(['status', '--repo', str(self.repo), '--remote',
            'https://github.com/example/project.git', '--actions', 'stub:' + str(stub),
            '--out', str(self.path)])
        output = io.StringIO()
        with patch.object(relay.scan, 'Git') as git, \
                patch.object(relay, 'remote_branches', return_value={'refs/heads/main': commit}), \
                patch.object(relay.verification, 'utc_now', return_value=now), redirect_stdout(output):
            git.return_value.repo = self.repo
            relay.status(args)
        snapshot = relay.read_status(self.path, self.repo)
        self.assertEqual(snapshot['main_sha'], commit)
        self.assertEqual(snapshot['runs'], [{'run': run, 'jobs': [job]}])
        self.assertNotIn('workflow_runs', output.getvalue())
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o600)


class TieredWaitActionsTests(unittest.TestCase):
    def test_wait_selects_only_the_exact_push_branch_and_returns_run_identity(self):
        class Reader:
            def runs(self, sha, workflow):
                return [
                    {'id': 99, 'run_attempt': 2, 'event': 'push', 'head_branch': 'relay/plant-1',
                     'status': 'completed', 'conclusion': 'success'},
                    {'id': 4, 'run_attempt': 3, 'event': 'push', 'head_branch': 'relay/full-12',
                     'status': 'completed', 'conclusion': 'success'},
                ]
        selected = relay.wait_actions(Reader(), 'b' * 40, ['ci.yml'], 'a' * 64, 0, 0, None,
                                      branch='relay/full-12')
        self.assertEqual((selected['ci.yml']['id'], selected['ci.yml']['run_attempt']), (4, 3))
        with self.assertRaisesRegex(relay.Refusal, 'timeout'):
            relay.wait_actions(Reader(), 'b' * 40, ['ci.yml'], 'a' * 64, 0, 0, None, branch='relay/12')


class TieredRelayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        RelayTests.setUpClass()

    def setUp(self):
        self.fixture = RelayTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        fixture = self.fixture
        fixture.git('remote', 'add', 'origin', 'https://github.com/example/project.git')
        fixture.seed_remote()
        fixture.write(relay.VERIFICATION_SCRIPT, 'pass\n')
        fixture.write('tools/gate/landing/gate.py', 'pass\n')
        fixture.write('.github/workflows/ci.yml', "'on': push\n")
        fixture.tip = fixture.commit('tiered fixture')
        self.inputs = 'pi1:' + 'a' * 64
        self.mode = 'full'
        self.blocking = None
        status_directory = tempfile.TemporaryDirectory(prefix='relay-status-', dir=Path.home())
        self.addCleanup(status_directory.cleanup)
        self.path = Path(status_directory.name) / 'status.json'
        self.snapshot = {'schema': 'axiom-smt-verification-status/1', 'repository': 'example/project',
                         'main_sha': fixture.root, 'fetched_at': datetime.now(timezone.utc).isoformat(), 'runs': []}
        relay.write_status(self.path, fixture.repo, self.snapshot)
        self.state = fixture.base / 'state'
        self.environment = patch.dict(os.environ, AXIOM_SMT_STATE=str(self.state))
        self.environment.start()
        self.addCleanup(self.environment.stop)
        self.inputs_patch = patch.object(relay.verification, 'proof_inputs', return_value=self.inputs)
        self.inputs_patch.start()
        self.addCleanup(self.inputs_patch.stop)
        self.decision_patch = patch.object(relay.verification, 'decide', side_effect=self.decision)
        self.decision_patch.start()
        self.addCleanup(self.decision_patch.stop)
        self.record_path = self.state / 'landing-gates' / (
            source_tree.from_commit(fixture.repo, fixture.tip).replace(':', '-') + '.json')
        self.record_path.parent.mkdir(parents=True)
        self.record = {'schema': relay.GATE_SCHEMA, 'source_tree': source_tree.from_commit(fixture.repo, fixture.tip),
                       'proof_inputs': self.inputs, 'commit': fixture.tip,
                       'finished': datetime.now(timezone.utc).isoformat(), 'passed': True,
                       'gates': [{'name': name, 'passed': True, 'summary': name + ' OK tested'}
                                 for name in sorted(relay.FULL_GATE_NAMES)]}
        self.record_path.write_text(json.dumps(self.record))

    def decision(self, repo, tip, snapshot, event='push', repair=False, branch='', now=None):
        if snapshot.get('red') and not repair:
            raise relay.verification.VerificationError('scheduled verification is red')
        proof = None
        mode = 'full' if repair else self.mode
        if mode == 'reuse':
            proof = {'sha': self.fixture.root, 'run_id': 1, 'run_attempt': 1,
                     'verified_at': datetime.now(timezone.utc).isoformat(), 'source_tree': self.record['source_tree'],
                     'proof_inputs': self.inputs, 'event': 'push', 'branch': 'relay/1'}
        return {'schema': 'axiom-smt-verification-decision/1', 'tip': tip,
                'source_tree': source_tree.from_commit(repo, tip), 'proof_inputs': self.inputs,
                'mode': mode, 'reason': 'fixture full proof' if mode == 'full' else 'identical verified inputs',
                'repair': repair, 'blocking_failed_at': self.blocking, 'proof': proof}

    def prepare(self, repair=False):
        fixture = self.fixture
        args = fixture.args('prepare', '--repo', fixture.repo, '--out', fixture.base / 'out',
                            '--terms-file', fixture.terms, '--status-file', self.path)
        args.repair = repair
        return relay.prepare(args)

    def test_prepare_binds_full_record_and_reuses_it_only_for_identical_inputs(self):
        _, note = self.prepare()
        data = json.loads(note.read_text())
        self.assertEqual(data['verification']['mode'], 'full')
        self.assertEqual(data['local_gates']['commit'], self.fixture.tip)
        self.fixture.write('readme', 'pure documentation\n')
        self.fixture.tip = self.fixture.commit('docs')
        self.mode = 'reuse'
        _, note = self.prepare()
        data = json.loads(note.read_text())
        self.assertEqual(data['verification']['proof']['sha'], self.fixture.root)
        self.assertEqual(data['local_gates']['commit'], self.record['commit'])
        self.fixture.write('axiom-smt/src/main.rs', 'fn main() { println!("changed"); }\n')
        self.fixture.tip = self.fixture.commit('source')
        with self.assertRaisesRegex(relay.Refusal, 'gate'):
            self.prepare()

    def test_prepare_rejects_stale_foreign_main_and_nonprivate_status(self):
        for replacement, message in [
                ({'fetched_at': (datetime.now(timezone.utc) - timedelta(minutes=16)).isoformat()}, '15 minutes'),
                ({'repository': 'other/project'}, 'repository'), ({'main_sha': 'c' * 40}, 'main')]:
            with self.subTest(replacement=replacement):
                self.path.write_text(json.dumps(dict(self.snapshot, **replacement)))
                with self.assertRaisesRegex(relay.Refusal, message):
                    self.prepare()
        self.path.write_text(json.dumps(self.snapshot))
        self.path.chmod(0o644)
        with self.assertRaisesRegex(relay.Refusal, 'mode 600'):
            self.prepare()

    def test_prepare_and_desktop_refuse_removing_an_existing_tiered_module(self):
        fixture = self.fixture
        _, old_note = self.prepare()
        data = json.loads(old_note.read_text())
        base = fixture.tip
        fixture.git('push', str(fixture.remote), base + ':refs/heads/main')
        fixture.git('update-ref', relay.RELAYED, base)
        fixture.git('rm', relay.VERIFICATION_SCRIPT)
        fixture.tip = fixture.commit('remove verification module')
        with self.assertRaisesRegex(relay.Refusal, 'cannot be removed'):
            self.prepare()
        bundle = fixture.base / 'downgrade.bundle'
        fixture.git('bundle', 'create', str(bundle), relay.RELAYED + '..main')
        data.update(base=base, tip=fixture.tip, commits=[fixture.tip])
        data.pop('verification')
        data.pop('local_gates')
        note = fixture.base / 'downgrade.note.json'
        note.write_text(json.dumps(data))
        with self.assertRaisesRegex(relay.Refusal, 'cannot be removed'):
            fixture.push(bundle, note)
        self.assertEqual(fixture.remote_tip(), base)

    def test_full_local_record_rejects_missing_duplicate_skipped_and_wrong_origin(self):
        variants = [dict(self.record, gates=self.record['gates'][:-1]),
                    dict(self.record, gates=[self.record['gates'][0]] * len(relay.FULL_GATE_NAMES)),
                    dict(self.record, proof_inputs='pi1:' + 'b' * 64), dict(self.record, passed=False),
                    dict(self.record, commit='c' * 40),
                    dict(self.record, gates=[dict(gate, summary=gate['name'] + ' OK skipped: fixture')
                                            for gate in self.record['gates']])]
        for record in variants:
            with self.subTest(record=record):
                self.record_path.write_text(json.dumps(record))
                with self.assertRaisesRegex(relay.Refusal, 'gate'):
                    self.prepare()

    def test_full_local_record_accepts_the_extra_matrix_rows_but_no_unknown_gate(self):
        for names, accepted in ((relay.MATRIX_GATE_NAMES, True), (('unknown-gate',), False)):
            extra = [{'name': name, 'passed': True, 'summary': name + ' OK tested'} for name in names]
            self.record_path.write_text(json.dumps(dict(self.record, gates=self.record['gates'] + extra)))
            with self.subTest(names=names):
                if accepted:
                    _, note = self.prepare()
                    self.assertEqual(len(json.loads(note.read_text())['gates']), len(self.record['gates']) + len(extra))
                else:
                    with self.assertRaisesRegex(relay.Refusal, 'gate'):
                        self.prepare()

    def test_repair_requires_new_full_local_checks_and_is_named_in_note(self):
        self.blocking = (datetime.now(timezone.utc) - timedelta(minutes=5)).isoformat()
        for finished in ((datetime.now(timezone.utc) - timedelta(hours=25)).isoformat(),
                         (datetime.now(timezone.utc) - timedelta(minutes=10)).isoformat()):
            self.record_path.write_text(json.dumps(dict(self.record, finished=finished)))
            with self.assertRaisesRegex(relay.Refusal, 'fresh full local'):
                self.prepare(repair=True)
        self.record_path.write_text(json.dumps(self.record))
        _, note = self.prepare(repair=True)
        self.assertTrue(json.loads(note.read_text())['verification']['repair'])
        self.assertIn('repair relay', self.fixture.stdout.getvalue())

    def reader(self, branch):
        class Reader:
            repository = 'example/project'
            def runs(self, sha, workflow):
                return [{'id': 5, 'run_attempt': 1, 'event': 'push', 'head_sha': sha,
                         'head_branch': branch, 'status': 'completed', 'conclusion': 'success'}]
        return Reader()

    def test_repair_full_ref_counter_resume_and_live_checks_precede_main(self):
        fixture = self.fixture
        fixture.git('push', str(fixture.remote), fixture.root + ':refs/heads/relay/full-8')
        fixture.git('push', str(fixture.remote), fixture.root + ':refs/heads/relay/plant-99')
        bundle, note = self.prepare(repair=True)
        with patch.object(relay, 'live_status', return_value=self.snapshot) as live, \
                patch.object(relay.verification, 'require_ci_run', return_value={'mode': 'full'}) as selected, \
                patch.object(relay.verification, 'require_full', return_value={}) as full:
            fixture.push(bundle, note, reader=self.reader('relay/full-9'))
        self.assertEqual(fixture.remote_tip(), fixture.tip)
        self.assertEqual(live.call_count, 2)
        self.assertEqual(live.call_args_list[-1].kwargs, {'run_id': 5})
        self.assertEqual(selected.call_args.kwargs['branch'], 'relay/full-9')
        self.assertEqual(full.call_args.kwargs['run_id'], 5)

    def test_live_red_after_snapshot_and_repair_reused_run_never_advance(self):
        fixture = self.fixture
        bundle, note = self.prepare()
        with patch.object(relay, 'live_status', return_value={'red': True}):
            with self.assertRaisesRegex(relay.Refusal, 'scheduled verification is red'):
                fixture.push(bundle, note, reader=self.reader('relay/full-1'))
        self.assertEqual(fixture.remote_tip(), fixture.root)
        bundle, note = self.prepare(repair=True)
        with patch.object(relay, 'live_status', return_value=self.snapshot), \
                patch.object(relay.verification, 'require_ci_run', return_value={'mode': 'reuse'}):
            with self.assertRaisesRegex(relay.Refusal, 'full relay note'):
                fixture.push(bundle, note, reader=self.reader('relay/full-1'))
        self.assertEqual(fixture.remote_tip(), fixture.root)
        with patch.object(relay, 'live_status', return_value=self.snapshot), \
                patch.object(relay.verification, 'require_ci_run', return_value={'mode': 'full'}), \
                patch.object(relay.verification, 'require_full', return_value={}):
            fixture.push(bundle, note, reader=self.reader('relay/full-1'), resume='relay/full-1')
        self.assertEqual(fixture.remote_tip(), fixture.tip)


class GhActionsLogTests(unittest.TestCase):
    def setUp(self):
        self.expected = 'a' * 64
        self.timestamp = '2026-11-26T16:00:00.0000000Z '
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, 'w') as logs:
            for name in ('0_publication.txt', 'publication/system.txt', 'publication/3_Check.txt',
                         '1_licenses.txt', 'licenses/system.txt', '2_scan.txt', 'scan/system.txt',
                         '3_rules.txt', 'rules/system.txt', 'rules/4_Check.txt'):
                text = ('scan system metadata only\n' if name == 'scan/system.txt' else
                        self.timestamp + 'term-list sha256: ' + self.expected + '\r\n')
                logs.writestr(name, text)
        self.archive = archive.getvalue()

    def reader(self, text, jobs=None, unavailable=False):
        reader = relay.GhActions('https://github.com/example/project.git')
        calls = []
        if jobs is None:
            jobs = [{'id': 12, 'name': 'scan'}, {'id': 13, 'name': 'scan-helper'}]

        def api(endpoint):
            calls.append(endpoint)
            if endpoint.startswith('actions/runs/1/jobs?'):
                return json.dumps({'jobs': jobs}).encode()
            if endpoint == 'actions/jobs/12/logs':
                if unavailable:
                    raise relay.Refusal('Actions reader failed')
                return text.encode()
            if endpoint == 'actions/runs/1/logs':
                return self.archive
            raise AssertionError('unexpected Actions endpoint: ' + endpoint)

        reader.api = api
        reader.runs = lambda sha, workflow: [
            {'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'success'}]
        return reader, calls

    def wait(self, reader):
        relay.wait_actions(reader, 'b' * 40, ['publication.yml'], self.expected, 0, 0, None)

    def test_numbered_scan_archive_layout_uses_the_scan_job_log(self):
        reader, calls = self.reader(self.timestamp + 'term-list sha256: ' + self.expected + '\r\n')
        self.wait(reader)
        self.assertIn('actions/jobs/12/logs', calls)
        self.assertNotIn('actions/runs/1/logs', calls)

    def test_other_job_and_archive_hashes_cannot_replace_the_scan_hash(self):
        for text in ('no hash\n', 'term-list sha256: ' + 'b' * 64 + '\n',
                     'term-list sha256: ' + self.expected + '\nterm-list sha256: ' + 'b' * 64 + '\n'):
            with self.subTest(text=text):
                reader, calls = self.reader(text)
                with self.assertRaisesRegex(relay.Refusal, 'publication term-list hash'):
                    self.wait(reader)
                self.assertNotIn('actions/runs/1/logs', calls)

    def test_missing_ambiguous_and_invalid_scan_jobs_refuse(self):
        variants = [[], [{'id': 12, 'name': 'scan-helper'}],
                    [{'id': 12, 'name': 'scan'}, {'id': 13, 'name': 'scan'}]]
        variants += [[{'id': value, 'name': 'scan'}] for value in (None, True, 0, -1, '12')]
        for jobs in variants:
            with self.subTest(jobs=jobs):
                reader, calls = self.reader('term-list sha256: ' + self.expected, jobs=jobs)
                with self.assertRaisesRegex(relay.Refusal, 'publication scan job'):
                    self.wait(reader)
                self.assertFalse(any('/logs' in endpoint for endpoint in calls))

    def test_scan_log_api_failure_refuses_without_archive_fallback(self):
        reader, calls = self.reader('', unavailable=True)
        with self.assertRaisesRegex(relay.Refusal, 'Actions reader failed'):
            self.wait(reader)
        self.assertNotIn('actions/runs/1/logs', calls)

    def test_numeric_failed_job_logs_keep_their_existing_text(self):
        text = self.timestamp + 'failure details\r\n'
        reader, calls = self.reader(text)
        self.assertEqual(reader.log(1, '12'), text.replace('\r', ''))
        self.assertEqual(calls, ['actions/jobs/12/logs'])



class TerminalLogTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='relay-terminal-test-')
        self.addCleanup(temporary.cleanup)
        self.term = 'synthetic' + secrets.token_hex(12)
        terms = Path(temporary.name) / 'terms.toml'
        terms.write_text('terms = ' + json.dumps([self.term]))
        self.rules = relay.load_rules(terms)

    def sequences(self):
        yield '\x1b[31m'
        yield '\x9b31m'
        yield '\x1b7'
        yield '\x1b(B'
        for start in ('\x1b]', '\x9d'):
            for end in ('\x07', '\x1b\\', '\x9c'):
                yield start + 'hidden payload' + end
        for start in ('\x1bP', '\x1bX', '\x1b^', '\x1b_', '\x90', '\x98', '\x9e', '\x9f'):
            for end in ('\x1b\\', '\x9c'):
                yield start + 'hidden payload\x07still hidden' + end
        for control in ('\x00', '\t', '\r', '\x07', '\x7f', '\x80', '\x85', '\x9c', '\u200b', '\u202e'):
            yield control

    def test_all_terminal_families_and_remaining_controls_preserve_readable_utf8(self):
        for sequence in self.sequences():
            with self.subTest(sequence=repr(sequence)):
                self.assertEqual(relay.strip_terminal('café ' + sequence + 'λ\nnext'), 'café λ\nnext')
        self.assertEqual(relay.strip_terminal('first\r\nsecond\n'), 'first\nsecond\n')

    def test_truncated_controls_discard_the_payload(self):
        prefixes = ('\x1b', '\x1b[31;', '\x9b31;', '\x1b(', '\x1b]', '\x9d',
                    '\x1bP', '\x1bX', '\x1b^', '\x1b_', '\x90', '\x98', '\x9e', '\x9f')
        for prefix in prefixes:
            truncated = prefix if prefix in ('\x1b', '\x1b[31;', '\x9b31;', '\x1b(') else prefix + 'hidden\n' + self.term
            with self.subTest(prefix=repr(prefix)):
                self.assertEqual(relay.strip_terminal('visible' + truncated), 'visible')

    def test_controls_cannot_split_private_terms_before_emission_redaction(self):
        split = len(self.term) // 2
        for sequence in self.sequences():
            with self.subTest(sequence=repr(sequence)):
                output = io.StringIO()
                with redirect_stdout(output):
                    relay.emit('job: ' + self.term[:split] + sequence + self.term[split:] + ' café\n', self.rules)
                self.assertNotIn(self.term, output.getvalue())
                self.assertNotIn(self.term[:split], output.getvalue())
                self.assertIn('café', output.getvalue())
                self.assertNotIn('hidden payload', output.getvalue())
                self.assertNotIn('\x1b', output.getvalue())

    def test_stub_failed_job_name_and_lines_are_sanitized_before_redaction(self):
        split = len(self.term) // 2
        private = self.term[:split] + '\x1b[31m' + self.term[split:]
        class Reader:
            def runs(inner, sha, workflow):
                return [{'id': 1, 'event': 'push', 'status': 'completed', 'conclusion': 'failure'}]
            def failed_jobs(inner, run_id):
                return [{'id': '12', 'name': private, 'lines': [private + '\x1b]hidden\x07 λ']}]
        output = io.StringIO()
        with redirect_stdout(output), self.assertRaisesRegex(relay.Refusal, 'workflow failed'):
            relay.wait_actions(Reader(), 'b' * 40, ['ci.yml'], self.rules.term_hash, 0, 0, self.rules)
        self.assertNotIn(self.term[:split], output.getvalue())
        self.assertNotIn('hidden', output.getvalue())
        self.assertIn('λ', output.getvalue())


class GhActionsApiTests(unittest.TestCase):
    def setUp(self):
        self.sha = 'b' * 40
        self.expected = 'a' * 64
        self.timestamp = '2026-11-26T16:00:00.0000000Z '
        self.reader = relay.GhActions('https://github.com/example/project.git')
        self.calls = []

    def fake_gh(self, argv, **kwargs):
        self.assertEqual(argv[:2], ['gh', 'api'])
        self.assertTrue(kwargs.get('capture_output'))
        endpoint = argv[2].removeprefix('repos/example/project/')
        self.calls.append(endpoint)
        if endpoint == 'actions/jobs/12/logs':
            self.assertEqual(argv[3:], ['--allow-escape-sequences'])
            text = (self.timestamp + 'term-list sha256: \x1b[32m' + self.expected[:32]
                    + '\x9b0m' + self.expected[32:] + '\x1b[0m\r\n')
            return subprocess.CompletedProcess(argv, 0, text.encode(), b'')
        self.assertEqual(len(argv), 3)
        if endpoint.startswith('actions/runs?'):
            data = {'total_count': 2, 'workflow_runs': [
                {'id': 1, 'head_sha': self.sha, 'event': 'push', 'status': 'completed',
                 'conclusion': 'success', 'path': '.github/workflows/publication.yml@refs/heads/relay/5'},
                {'id': 99, 'head_sha': 'c' * 40, 'event': 'push', 'status': 'completed',
                 'conclusion': 'success', 'path': '.github/workflows/publication.yml'}]}
        elif endpoint == 'actions/runs/1/jobs?filter=latest&per_page=100&page=1':
            data = {'total_count': 101, 'jobs': [{'id': number + 100, 'name': 'other-' + str(number),
                     'status': 'completed', 'conclusion': 'success'} for number in range(100)]}
        elif endpoint == 'actions/runs/1/jobs?filter=latest&per_page=100&page=2':
            data = {'total_count': 101, 'jobs': [{'id': 12, 'name': 'scan', 'status': 'completed',
                                               'conclusion': 'success'}]}
        else:
            self.fail('unexpected Actions request: ' + endpoint)
        return subprocess.CompletedProcess(argv, 0, json.dumps(data).encode(), b'')

    def test_gh_real_paginated_job_shapes_flag_only_exact_numeric_logs_and_parse_hash(self):
        with patch('subprocess.run', side_effect=self.fake_gh):
            relay.wait_actions(self.reader, self.sha, ['publication.yml'], self.expected, 0, 0, None)
        self.assertIn('actions/runs/1/jobs?filter=latest&per_page=100&page=2', self.calls)
        self.assertEqual(self.calls[-1], 'actions/jobs/12/logs')
        self.assertNotIn('actions/runs/1/logs', self.calls)

    def test_old_gh_flag_refusal_is_specific_and_never_prints_raw_output(self):
        private = 'synthetic' + secrets.token_hex(12)
        output = io.StringIO()
        result = subprocess.CompletedProcess([], 1, ('raw stdout ' + private).encode(),
                                            ('unknown flag: --allow-escape-sequences\n' + private).encode())
        with patch('subprocess.run', return_value=result), redirect_stdout(output):
            with self.assertRaisesRegex(relay.Refusal, 'upgrade gh') as caught:
                self.reader.log(1, '12')
        self.assertIn('--allow-escape-sequences', str(caught.exception))
        self.assertNotIn(private, str(caught.exception) + output.getvalue())
        self.assertEqual(output.getvalue(), '')

    def test_other_gh_errors_remain_generic_and_do_not_leak_response(self):
        for endpoint in ('actions/jobs/12/logs', 'actions/runs?head_sha=' + self.sha):
            result = subprocess.CompletedProcess([], 1, b'raw stdout',
                                                b'HTTP 403: private details --allow-escape-sequences')
            with self.subTest(endpoint=endpoint), patch('subprocess.run', return_value=result):
                with self.assertRaisesRegex(relay.Refusal, 'check desktop gh access') as caught:
                    self.reader.api(endpoint)
                self.assertNotIn('private details', str(caught.exception))

    def test_failed_numeric_job_logs_are_sanitized_and_keep_upgrade_reason(self):
        jobs = {'jobs': [{'id': 12, 'name': 'test', 'conclusion': 'failure'}]}
        for old_gh in (False, True):
            def fake_gh(argv, **kwargs):
                if '/jobs?' in argv[2]:
                    self.assertEqual(len(argv), 3)
                    return subprocess.CompletedProcess(argv, 0, json.dumps(jobs).encode(), b'')
                self.assertTrue(argv[2].endswith('/actions/jobs/12/logs'))
                self.assertEqual(argv[3:], ['--allow-escape-sequences'])
                if old_gh:
                    return subprocess.CompletedProcess(argv, 1, b'withheld stdout',
                                                      b'unknown flag: --allow-escape-sequences\nwithheld stderr')
                return subprocess.CompletedProcess(argv, 0, b'caf\xc3\xa9\x1b]hidden\x07\x1b[31m failure\r\n', b'')
            with self.subTest(old_gh=old_gh), patch('subprocess.run', side_effect=fake_gh):
                lines = self.reader.failed_jobs(1)[0]['lines']
            if old_gh:
                self.assertIn('upgrade gh', lines[0])
                self.assertNotIn('withheld', lines[0])
            else:
                self.assertEqual(lines, ['café failure'])


class SourceTreeTests(unittest.TestCase):
    def workspace(self, root):
        for name in (*source_tree.WORKSPACE_SINGLE_FILES,
                     'crates/axiom-smt/src/lib.rs', 'crates/native-consumer/src/main.rs'):
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b'workspace input\n')

    def test_workspace_commit_directory_agreement_and_every_input_is_bound(self):
        with tempfile.TemporaryDirectory(prefix='source-tree-test-') as temp:
            root = Path(temp)
            self.workspace(root)
            expected = source_tree.from_directory(root)
            env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
            for role in ('AUTHOR', 'COMMITTER'):
                env['GIT_' + role + '_NAME'] = 'Synthetic'
                env['GIT_' + role + '_EMAIL'] = 'synthetic' + '@example.org'
            for args in (['init', '-q', '-b', 'main'], ['add', '.'], ['commit', '-qm', 'workspace']):
                subprocess.run(['git', '-C', temp, *args], env=env, check=True, capture_output=True)
            self.assertEqual(source_tree.from_commit(root, 'main'), expected)
            (root / 'README.md').write_text('documentation')
            self.assertEqual(source_tree.from_directory(root), expected)
            for path in [root / name for name in source_tree.WORKSPACE_SINGLE_FILES] + [
                    root / 'crates/axiom-smt/src/lib.rs', root / 'crates/native-consumer/src/main.rs']:
                with self.subTest(path=path.relative_to(root)):
                    payload = path.read_bytes()
                    path.write_bytes(payload + b'changed')
                    self.assertNotEqual(source_tree.from_directory(root), expected)
                    path.write_bytes(payload)

    def test_incomplete_mixed_and_symlinked_workspace_inputs_refuse(self):
        with tempfile.TemporaryDirectory(prefix='source-tree-test-') as temp:
            root = Path(temp)
            self.workspace(root)
            required = root / 'Cargo.lock'
            payload = required.read_bytes()
            required.unlink()
            with self.assertRaises(relay.scan.InputError):
                source_tree.from_directory(root)
            required.write_bytes(payload)
            old = root / 'axiom-smt/src/lib.rs'
            old.parent.mkdir(parents=True)
            old.write_bytes(b'old layout')
            with self.assertRaises(relay.scan.InputError):
                source_tree.from_directory(root)
            old.unlink()
            required.unlink()
            required.symlink_to(root / 'missing')
            with self.assertRaises(relay.scan.InputError):
                source_tree.from_directory(root)

    def test_literal_vector_commit_and_directory_agree_including_absent_pins(self):
        with tempfile.TemporaryDirectory(prefix='source-tree-test-') as temp:
            root = Path(temp)
            (root / 'axiom-smt/src').mkdir(parents=True)
            (root / 'axiom-smt/src/main.rs').write_bytes(b'fn main() {}\n')
            (root / 'axiom-smt/Cargo.toml').write_bytes(b'[package]\n')
            (root / 'axiom-smt/build.rs').write_bytes(b'fn main() {}\n')
            (root / 'axiom-smt/build.rs').chmod(0o755)
            expected = 'st1:3d241a182de256689137b135f68440a612d9422fe164143cd212c559727ece6d'
            self.assertEqual(source_tree.from_directory(root), expected)
            env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
            for role in ('AUTHOR', 'COMMITTER'):
                env['GIT_' + role + '_NAME'] = 'Synthetic'
                env['GIT_' + role + '_EMAIL'] = 'synthetic' + '@example.org'
            for args in (['init', '-q', '-b', 'main'], ['add', '.'], ['commit', '-qm', 'vector']):
                subprocess.run(['git', '-C', temp, *args], env=env, check=True, capture_output=True)
            self.assertEqual(source_tree.from_commit(root, 'main'), expected)
            (root / 'readme').write_text('excluded')
            self.assertEqual(source_tree.from_directory(root), expected)
            (root / 'axiom-smt/build.rs').chmod(0o644)
            self.assertNotEqual(source_tree.from_directory(root), expected)
            (root / 'flake.lock').write_text('{}\n')
            self.assertNotEqual(source_tree.from_directory(root), expected)

    def test_all_selected_inputs_modes_and_unsupported_links(self):
        with tempfile.TemporaryDirectory(prefix='source-tree-test-') as temp:
            root = Path(temp)
            baseline = source_tree.from_directory(root)
            paths = [*source_tree.SINGLE_FILES, 'axiom-smt/Cargo.lock', 'axiom-smt/src/nested/lib.rs']
            for name in paths:
                with self.subTest(path=name):
                    target = root / name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(b'synthetic\n')
                    self.assertNotEqual(source_tree.from_directory(root), baseline)
                    target.unlink()
            target = root / 'axiom-smt/src/link'
            target.symlink_to(root / 'missing')
            with self.assertRaises(relay.scan.InputError):
                source_tree.from_directory(root)

    def test_commit_and_directory_both_refuse_source_and_input_parent_symlinks(self):
        with tempfile.TemporaryDirectory(prefix='source-tree-test-') as temp:
            root = Path(temp)
            (root / 'axiom-smt').mkdir()
            env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
            for role in ('AUTHOR', 'COMMITTER'):
                env['GIT_' + role + '_NAME'] = 'Synthetic'
                env['GIT_' + role + '_EMAIL'] = 'synthetic' + '@example.org'
            subprocess.run(['git', '-C', temp, 'init', '-q', '-b', 'main'], env=env, check=True)
            for name in ('src', '.cargo'):
                target = root / 'axiom-smt' / name
                target.symlink_to('missing')
                for args in (['add', '.'], ['commit', '-qm', 'link']):
                    subprocess.run(['git', '-C', temp, *args], env=env, check=True, capture_output=True)
                with self.assertRaises(relay.scan.InputError):
                    source_tree.from_directory(root)
                with self.assertRaises(relay.scan.InputError):
                    source_tree.from_commit(root, 'main')
                target.unlink()

    def test_workflow_on_scalar_list_mapping_forms_and_schedule_only(self):
        for text in ('on: push\n', 'on: [pull_request, push]\n',
                     'on:\n  push:\n    branches: ["relay/*"]\n  pull_request:\n',
                     "'on': {push: {}, pull_request: {}}\n", 'on:\n  - push\n  - pull_request\n',
                     'on: [\n  push,\n  pull_request\n]\n'):
            with self.subTest(text=text):
                self.assertTrue(relay.push_trigger(text))
        for text in ('on: workflow_dispatch\n', 'on:\n  schedule:\n    - cron: "0 0 * * *"\n',
                     '# on: push\nname: push\non: [pull_request]\n'):
            self.assertFalse(relay.push_trigger(text))

    def test_workflow_yaml_aliases_and_tags_refuse_instead_of_skipping_ci(self):
        for text in ('on: *events\n', 'on: &events\n  push:\n', 'on: !trigger push\n'):
            with self.assertRaises(relay.Refusal):
                relay.push_trigger(text)


if __name__ == '__main__':
    unittest.main()
