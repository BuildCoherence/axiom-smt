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

    def push(self, bundle, note, reader=None, actions=None):
        args = ['push', '--bundle', bundle, '--note', note, '--remote', self.remote,
                '--terms-file', self.terms, '--timeout', '0', '--poll', '0.001']
        if actions:
            args += ['--actions', actions]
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
        self.write('axiom-smt/tools/gate/landing/gate.py', 'pass\n')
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
        path = self.write('axiom-smt/tools/bench/report.py', 'import sys\nsys.exit(1)\n')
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
            if path.is_file() and path.name != 'test_relay.py':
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
        self.assertEqual(reader.log(1, '12'), text)
        self.assertEqual(calls, ['actions/jobs/12/logs'])



class SourceTreeTests(unittest.TestCase):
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
