import gzip
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest import mock
import zipfile
import zlib


HERE = Path(__file__).resolve().parent
SCAN = HERE / 'scan.py'
IDENTITY = ('AgentOfCoherence', 'agent@coherencelabs.net')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pdf_text(parts):
    stream = zlib.compress(b'BT [' + b' -25 '.join(b'(' + p + b')' for p in parts) + b'] TJ ET')
    return (b'%PDF-1.5\n1 0 obj\n<< /Filter /FlateDecode /Length ' + str(len(stream)).encode()
            + b' >>\nstream\n' + stream + b'\nendstream\nendobj\n%%EOF\n')


class ScanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gitleaks = os.environ.get('TEST_GITLEAKS') or shutil.which('gitleaks')
        if not cls.gitleaks:
            raise RuntimeError('Set TEST_GITLEAKS or put gitleaks on PATH')

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='publication-test-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.repo = self.base / 'repo'
        self.repo.mkdir()
        self.config = self.base / 'config'
        self.config.mkdir()
        for name in ('deny-public.txt', 'scan-allow.toml', 'contributors.toml', '.gitleaksignore',
                     'gitleaks.toml', 'gitleaks-version.txt'):
            shutil.copyfile(HERE / name, self.config / name)
        self.term = 'synthetic' + secrets.token_hex(8)
        self.terms = self.base / 'terms.toml'
        self.terms.write_text('terms = ' + json.dumps([self.term]) + '\n')
        self.env = os.environ.copy()
        self.env.pop('DENY_TERMS', None)
        for key in list(self.env):
            if key.startswith(('GIT_', 'GITLEAKS_')):
                self.env.pop(key)
        self.env.update(dict(zip(('GIT_AUTHOR_NAME', 'GIT_AUTHOR_EMAIL'), IDENTITY)))
        self.env.update(dict(zip(('GIT_COMMITTER_NAME', 'GIT_COMMITTER_EMAIL'), IDENTITY)))
        self.env['GIT_CONFIG_NOSYSTEM'] = '1'
        self.env['GIT_CONFIG_GLOBAL'] = os.devnull
        self.git('init', '-q', '-b', 'main')

    def git(self, *args, env=None, check=True):
        return subprocess.run(['git', '-C', str(self.repo), *args], env=env or self.env,
                              capture_output=True, check=check)

    def write(self, path, data):
        dest = self.repo / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data.encode() if isinstance(data, str) else data)
        self.git('add', '--', path)

    def commit(self, message='clean', env=None):
        self.git('commit', '-qm', message, env=env)
        return self.git('rev-parse', 'HEAD').stdout.decode().strip()

    def scan(self, mode='full', extra=(), env=None, terms=True):
        cmd = [sys.executable, str(SCAN), mode, '--repo', str(self.repo), '--config', str(self.config),
               '--gitleaks', self.gitleaks]
        if terms:
            cmd += ['--terms-file', str(self.terms)]
        result = subprocess.run(cmd + list(extra), env=env or self.env, capture_output=True, text=True)
        self.assertNotIn(self.term, result.stdout + result.stderr)
        return result

    def hit(self, result, pattern):
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(pattern, result.stdout)

    def test_gzip_home_and_concatenated_members(self):
        home = '/' + 'home/' + self.term + '/data'
        self.write('root.gz', gzip.compress(b'clean') + gzip.compress(home.encode()))
        self.commit()
        result = self.scan()
        self.hit(result, 'home directory')
        self.assertNotIn(home, result.stdout)

    def test_pdf_kerned_literal_hex_and_operators(self):
        self.write('paper.pdf', pdf_text([self.term[:8].encode(), self.term[8:].encode()]))
        self.commit()
        self.hit(self.scan(), 'private term')
        spec = importlib.util.spec_from_file_location('publication_scan', SCAN)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        token = self.term.encode()
        for suffix in (b'Tj', b"'", b'"'):
            self.assertIn(self.term, mod.pdf_text(b'<'+token.hex().encode()+b'> '+suffix))
        self.assertIn('a(b)c', mod.pdf_text(br'(a\(b\)c) Tj'))

    def test_broken_gzip_and_pdf_streams_fail(self):
        for path, content in [('bad.gz', b'\x1f\x8bno'), ('bad.pdf', b'%PDF-1.5\n<< /Filter /FlateDecode >>\nstream\nbad\nendstream')]:
            with self.subTest(path=path):
                self.write(path, content)
        self.commit()
        self.hit(self.scan(), 'container decode')

    def test_range_deleted_blob(self):
        self.write('base', 'clean')
        root = self.commit()
        self.write('gone', self.term)
        self.commit()
        self.git('rm', '-q', 'gone')
        self.commit()
        self.hit(self.scan('range', ['--range', root + '..main']), 'private term')

    def test_path_ref_tag_and_author_email(self):
        self.write(self.term + '/file', 'clean')
        self.commit()
        self.git('branch', self.term)
        self.git('tag', '-a', 'release', '-m', self.term)
        env = dict(self.env, GIT_AUTHOR_EMAIL=self.term + '@example.org')
        self.write('base', 'clean')
        self.commit(env=env)
        result = self.scan()
        self.hit(result, 'private term')
        for field in ('path', 'ref', 'tag', 'author'):
            self.assertIn(field, result.stdout)
        self.assertIn('identity', result.stdout)

    def test_unknown_binaries(self):
        archive = io.BytesIO()
        with zipfile.ZipFile(archive, 'w') as out:
            out.writestr('x', 'clean')
        tar = io.BytesIO()
        with tarfile.open(fileobj=tar, mode='w') as out:
            info = tarfile.TarInfo('x')
            info.size = 5
            out.addfile(info, io.BytesIO(b'clean'))
        for name, data in [('zip', archive.getvalue()), ('tar', tar.getvalue()), ('nul', b'a\x00b'), ('utf', b'\xff')]:
            self.write(name, data)
        self.commit()
        result = self.scan()
        self.hit(result, 'unknown binary')
        self.assertEqual(result.stdout.count('unknown binary'), 4)

    def test_unknown_binary_inside_gzip(self):
        self.write('binary.gz', gzip.compress(b'a\x00b'))
        self.commit()
        self.hit(self.scan(), 'unknown binary')

    def test_path_in_direct_tree_ref(self):
        self.write(self.term + '/file', 'clean')
        root = self.commit()
        tree = self.git('rev-parse', root + '^{tree}').stdout.decode().strip()
        self.git('update-ref', 'refs/archive/tree', tree)
        self.git('rm', '-qr', self.term)
        self.write('base', 'clean')
        self.commit()
        self.git('checkout', '--orphan', 'detached-root', '-q')
        self.commit()
        self.git('branch', '-D', 'main')
        self.hit(self.scan(), 'private term')

    def test_compressed_location_full_range_staged(self):
        self.write('base', 'clean')
        root = self.commit()
        self.write('new.gz', gzip.compress(b'clean'))
        self.hit(self.scan('staged'), 'compressed location')
        self.commit()
        self.hit(self.scan(), 'compressed location')
        self.hit(self.scan('range', ['--range', root + '..main']), 'compressed location')

    def test_compressed_allowed_and_root_staged(self):
        self.write('old.gz', gzip.compress(b'clean'))
        self.assertEqual(self.scan('staged').returncode, 0)
        self.commit()
        self.write('crates/axiom-smt/tests/fixtures/new.gz', gzip.compress(b'clean'))
        self.write('tools/submission/system-description.pdf', pdf_text([b'clean']))
        self.write('axiom-smt/tests/fixtures/old.gz', gzip.compress(b'clean'))
        self.write('axiom-smt/tools/submission/system-description.pdf', pdf_text([b'clean']))
        self.commit()
        result = self.scan()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_reference_gzip_pin_rejects_changed_bytes_and_still_scans_decompressed_text(self):
        spec = importlib.util.spec_from_file_location('publication_scan', SCAN)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        paths = ('axiom-smt/tools/bench/evidence/qf_uf_reference.tsv.gz',
                 'tools/bench/evidence/qf_uf_reference.tsv.gz')
        decoded = b'reference\n'
        original = gzip.compress(decoded, mtime=1)
        changed = gzip.compress(decoded, mtime=0)
        self.assertNotEqual(original, changed)

        def scan(mode='full'):
            args = mod.parser().parse_args([mode, '--repo', str(self.repo), '--config', str(self.config),
                                           '--terms-file', str(self.terms), '--gitleaks', self.gitleaks])
            output = io.StringIO()
            with mock.patch.object(mod, 'QF_UF_REFERENCE_SHA256', digest(original)), contextlib.redirect_stdout(output):
                code = mod.Scanner(args).run()
            return subprocess.CompletedProcess([], code, output.getvalue(), '')

        self.write('readme', 'clean')
        self.commit()
        for path in paths:
            self.write(path, original)
        result = scan('staged')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.commit()
        for path in paths:
            with self.subTest(path=path):
                self.write(path, changed)
                self.hit(scan('staged'), 'compressed blob digest')
                self.write(path, original)
        header = next(line for line in decoded.splitlines() if line.strip()).decode()
        self.terms.write_text('terms = ' + json.dumps([header]) + '\n')
        result = scan()
        self.hit(result, 'private term')
        self.assertNotIn(header, result.stdout + result.stderr)

    def test_frozen_trace_locations_allow_only_existing_names_and_still_scan_payloads(self):
        self.write('readme', 'clean')
        self.commit()
        allowed = []
        for prefix in ('axiom-smt/tools/bench', 'tools/bench'):
            for directory, case in (('traces', 1), ('traces-v2', 68)):
                path = f'{prefix}/checkpoint/{directory}/checkpoint-{case:03d}.trace.gz'
                allowed.append(path)
                self.write(path, gzip.compress(b'clean'))
        result = self.scan('staged')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.commit()
        result = self.scan()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.write(allowed[0], gzip.compress(self.term.encode()))
        self.hit(self.scan('staged'), 'private term')
        self.write(allowed[0], gzip.compress(b'clean'))
        for directory, case in (('traces', 38), ('traces-v2', 61), ('traces-v2', 69)):
            self.write(f'tools/bench/checkpoint/{directory}/checkpoint-{case:03d}.trace.gz',
                       gzip.compress(b'clean'))
        self.hit(self.scan('staged'), 'compressed location')

    def test_gitleaks_tree_and_deleted(self):
        fake = 'gh' + 'p_' + ''.join(secrets.choice('abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789') for _ in range(36))
        self.write('token', fake)
        self.commit()
        result = self.scan()
        self.hit(result, 'gitleaks')
        self.assertNotIn(fake, result.stdout + result.stderr)
        self.git('rm', '-q', 'token')
        self.commit()
        result = self.scan()
        self.hit(result, 'gitleaks')
        self.assertNotIn(fake, result.stdout + result.stderr)

    def test_baseline_key_allowlist_needs_rule_path_and_line_shape(self):
        value = hashlib.sha256(b'synthetic baseline row').hexdigest()
        line = '  "baseline_key": "' + value + '",\n'
        listed = 'tools/bench/sets/batch/list.json'
        self.write(listed, '{\n' + line + '  "limit": 60\n}\n')
        self.commit()
        result = self.scan()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        cases = {
            'tools/bench/other/list.json': line,
            'tools/bench/sets/batch/renamed.json': line.replace('baseline_key', 'api_key'),
            'tools/bench/sets/batch/token.json': '  "baseline_key": "gh' + 'p_' + value[:36] + '",\n',
        }
        for path, text in cases.items():
            self.write(path, '{\n' + text + '  "limit": 60\n}\n')
        self.commit()
        result = self.scan()
        self.hit(result, 'gitleaks')
        for path in cases:
            self.assertIn(path + ':', result.stdout)
        self.assertNotIn(listed + ':', result.stdout)
        self.assertNotIn(value, result.stdout + result.stderr)

    def test_missing_terms_and_generic_only(self):
        self.write('base', self.term)
        self.commit()
        self.assertEqual(self.scan(terms=False).returncode, 2)
        result = self.scan(extra=['--generic-only'], terms=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('no terms', result.stdout)
        self.terms.write_text('not valid input')
        result = self.scan()
        self.assertEqual(result.returncode, 2)
        self.assertNotIn('not valid input', result.stderr)

    def test_missing_inputs(self):
        self.write('base', 'clean')
        self.commit()
        for name in ('deny-public.txt', 'contributors.toml', 'scan-allow.toml', '.gitleaksignore', 'gitleaks.toml', 'gitleaks-version.txt'):
            path = self.config / name
            backup = path.read_bytes()
            path.unlink()
            self.assertEqual(self.scan().returncode, 2, name)
            path.write_bytes(backup)
        self.assertEqual(self.scan(extra=['--gitleaks', str(self.base / 'absent')]).returncode, 2)

    def test_pattern_file_requires_built_in_names_and_accepts_more(self):
        self.write('base', 'marker-' + self.term)
        self.commit()
        patterns = self.config / 'deny-public.txt'
        original = patterns.read_text()
        lines = original.splitlines(keepends=True)
        without_cgnat = ''.join(line for line in lines if not line.startswith('CGNAT\t'))
        for broken in (without_cgnat, original + lines[-1]):
            patterns.write_text(broken)
            self.assertEqual(self.scan(extra=['--generic-only']).returncode, 2)
        patterns.write_text(original + 'extra marker\tmarker-' + self.term[:4] + '\n')
        self.hit(self.scan(extra=['--generic-only']), 'extra marker')

    def test_generic_allowlist_bound_to_path_and_line(self):
        line = '/' + 'Users/' + self.term + '/data'
        self.write('one', line)
        (self.config / 'scan-allow.toml').write_text('[[allow]]\npath="one"\nline_sha256="' + digest(line.encode()) + '"\npattern="home directory"\nreason="synthetic"\n')
        self.commit()
        self.assertEqual(self.scan(extra=['--generic-only']).returncode, 0)
        self.write('two', line)
        self.commit()
        self.hit(self.scan(extra=['--generic-only']), 'home directory')

    def test_private_allowlist_and_hash(self):
        line = self.term.upper()
        self.write('one', line)
        self.commit()
        content = 'terms = ' + json.dumps([self.term]) + '\n[[allow]]\npath="one"\nline_sha256="' + digest(line.encode()) + '"\nterm="' + self.term + '"\n'
        self.terms.write_text(content)
        first = self.scan()
        self.assertEqual(first.returncode, 0, first.stdout)
        expected = next(x for x in first.stdout.splitlines() if x.startswith('term-list sha256:'))
        for variant in (content.rstrip(), '# comment\r\n' + content.replace('\n', '\r\n') + '\r\n'):
            env = dict(self.env, DENY_TERMS=variant)
            result = self.scan(env=env, terms=False)
            self.assertIn(expected, result.stdout)
        self.terms.write_text(content.replace('path="one"', 'path="other"'))
        self.assertNotIn(expected, self.scan().stdout)
        self.terms.write_text('terms = ' + json.dumps([self.term + 'x']))
        self.assertNotIn(expected, self.scan().stdout)
        self.terms.write_text(content)
        self.write('two', line)
        self.commit()
        self.hit(self.scan(), 'private term')

    def test_allowlist_does_not_hide_historical_copy(self):
        self.write('one', self.term)
        self.commit()
        self.write('two', self.term)
        self.commit()
        self.git('rm', '-q', 'two')
        self.commit()
        self.terms.write_text('terms = ' + json.dumps([self.term]) + '\n[[allow]]\npath="one"\nline_sha256="' + digest(self.term.encode()) + '"\nterm="' + self.term + '"\n')
        result = self.scan()
        self.hit(result, 'private term')
        self.assertIn('two', result.stdout)

    def test_unicode_casefold_path_redaction(self):
        folded = 'stra' + 'sse'
        original = 'Stra' + chr(223) + 'e'
        self.terms.write_text('terms = ' + json.dumps([folded]))
        self.write(original + '/file', 'clean')
        self.commit()
        result = self.scan()
        self.hit(result, 'private term')
        self.assertNotIn(original, result.stdout + result.stderr)

    def test_nul_in_pdf_does_not_hide_kerned_text(self):
        stream = zlib.compress(b'BT\x00[(' + self.term[:8].encode() + b') -20 (' + self.term[8:].encode() + b')] TJ ET')
        self.write('paper.pdf', b'%PDF-1.5\n<< /Filter /FlateDecode /Length ' + str(len(stream)).encode() + b' >>\nstream\n' + stream + b'\nendstream\n%%EOF')
        self.commit()
        self.hit(self.scan(), 'private term')

    def test_all_pdf_streams_and_gzip_members_checked(self):
        good = pdf_text([b'clean'])
        bad = b'2 0 obj\n<< /Filter /FlateDecode >>\nstream\ninvalid\nendstream\nendobj\n'
        self.write('paper.pdf', good + bad)
        self.write('members.gz', gzip.compress(b'clean') + b'\x1f\x8bbad')
        self.commit()
        result = self.scan()
        self.hit(result, 'container decode')
        self.assertEqual(result.stdout.count('container decode'), 2)

    def test_nested_gzip_pdf_and_hex_runs(self):
        stream = zlib.compress(b'BT [<' + self.term[:8].encode().hex().encode() + b'> 25 <' + self.term[8:].encode().hex().encode() + b'>] TJ ET')
        paper = b'%PDF-1.5\n<< /Filter /FlateDecode >>\nstream\n' + stream + b'\nendstream\n%%EOF'
        self.write('nested.gz', gzip.compress(gzip.compress(paper)))
        self.commit()
        self.hit(self.scan(), 'private term')

    def test_flate_payload_ending_in_line_separator(self):
        for padding in range(256):
            stream = zlib.compress(b'BT (' + self.term.encode() + b'a' * padding + b') Tj ET')
            if stream[-1:] in (b'\r', b'\n'):
                break
        else:
            self.fail('could not generate separator-ended stream')
        self.write('paper.pdf', b'%PDF-1.5\n<< /Filter /FlateDecode >>\nstream\n' + stream + b'\nendstream\n%%EOF')
        self.commit()
        self.hit(self.scan(), 'private term')

    def test_pdf_nested_stream_dictionary(self):
        stream = zlib.compress(b'BT (' + self.term.encode() + b') Tj ET')
        self.write('paper.pdf', b'%PDF-1.5\n<< /Filter /FlateDecode /DecodeParms << /Predictor 1 >> /Length ' + str(len(stream)).encode() + b' >>\nstream\n' + stream + b'\nendstream\n%%EOF')
        self.commit()
        self.hit(self.scan(), 'private term')

    def test_gitleaks_fingerprint_both_forms(self):
        fake = 'gh' + 'p_' + secrets.token_hex(18)
        self.write('token', fake)
        oid = self.commit()
        (self.config / '.gitleaksignore').write_text(oid + ':token:github-pat:1\ntoken:github-pat:1\n')
        result = self.scan()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_default_hook_directory_and_missing_scan(self):
        scan_copy = self.base / 'scanner'
        shutil.copytree(HERE, scan_copy, ignore=shutil.ignore_patterns('__pycache__'))
        result = subprocess.run([sys.executable, str(SCAN), 'install-hooks', '--repo', str(self.repo),
                                 '--scan', str(scan_copy / 'scan.py'), '--terms-file', str(self.terms),
                                 '--gitleaks', self.gitleaks], env=self.env, capture_output=True)
        self.assertEqual(result.returncode, 0)
        self.assertTrue((self.repo / '.git/hooks/pre-commit').is_file())
        (scan_copy / 'scan.py').unlink()
        self.write('base', 'clean')
        result = self.git('commit', '-m', 'clean', check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'missing scan location', result.stdout + result.stderr)

    def test_missing_gitleaks_on_path(self):
        self.write('base', 'clean')
        self.commit()
        binary_dir = self.base / 'bin'
        binary_dir.mkdir()
        (binary_dir / 'git').symlink_to(shutil.which('git'))
        env = dict(self.env, PATH=str(binary_dir))
        result = subprocess.run([sys.executable, str(SCAN), 'full', '--repo', str(self.repo),
                                 '--terms-file', str(self.terms)], env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn('missing gitleaks binary', result.stderr)

    def test_email_identities(self):
        self.write('base', 'contact@coherencelabs.net\n' + IDENTITY[1] + '\nuser@1004.service')
        self.commit()
        self.assertEqual(self.scan().returncode, 0)
        for role in ('AUTHOR', 'COMMITTER'):
            env = dict(self.env, **{'GIT_' + role + '_EMAIL': 'contact@coherencelabs.net'})
            self.write('next', role)
            self.commit(env=env)
            self.hit(self.scan(), 'identity')

    def test_generic_patterns_and_bead_ids(self):
        self.write('base', 'axs-' + '82e.4\n1100.64.1.2\n100.128.0.1')
        self.commit()
        self.assertEqual(self.scan().returncode, 0)
        lines = ['/' + 'root/data', '/' + 'tmp/' + 'axiom-work', 'codebase/' + 'wt-demo', 'repo-' + 'wt-demo', '/' + 'worktrees/demo', '100.' + '64.1.2', '100.' + '127.255.255', 'coherence-' + 'axiom-smt-core-' + 'mgl82.1', '-----' + 'BEGIN PRIVATE KEY-----', 'sample' + '@example.org']
        for i, line in enumerate(lines):
            self.write(str(i), line)
        self.commit()
        result = self.scan()
        self.hit(result, 'old bead prefix')
        for pattern in ('home directory', 'temporary path', 'worktree path', 'CGNAT', 'private key', 'email'):
            self.assertIn(pattern, result.stdout)
        for line in lines:
            self.assertNotIn(line, result.stdout)

    def test_untracked_and_working_tree_excluded(self):
        self.write('base', 'clean')
        self.commit()
        (self.repo / 'base').write_text(self.term)
        (self.repo / 'untracked').write_text(self.term)
        self.assertEqual(self.scan().returncode, 0)
        self.assertEqual(self.scan('staged').returncode, 0)

    def install(self):
        return subprocess.run([sys.executable, str(SCAN), 'install-hooks', '--repo', str(self.repo),
                               '--scan', str(SCAN), '--terms-file', str(self.terms), '--config', str(self.config),
                               '--gitleaks', self.gitleaks], capture_output=True, text=True, env=self.env)

    def test_hooks_commit_message_identity_and_missing_terms(self):
        self.git('config', 'core.hooksPath', '.custom-hooks')
        self.assertEqual(self.install().returncode, 0)
        self.assertTrue((self.repo / '.custom-hooks/pre-commit').is_file())
        self.assertTrue((self.repo / '.custom-hooks/commit-msg').is_file())
        self.write('base', 'clean')
        self.commit()
        result = self.git('commit', '--allow-empty', '-m', self.term, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'private term', result.stdout + result.stderr)
        self.assertNotIn(self.term.encode(), result.stdout + result.stderr)
        env = dict(self.env, GIT_AUTHOR_EMAIL=self.term + '@example.org')
        self.assertNotEqual(self.git('commit', '--allow-empty', '-m', 'clean', env=env, check=False).returncode, 0)
        self.write('base', self.term)
        self.assertNotEqual(self.git('commit', '-m', 'clean', check=False).returncode, 0)
        self.write('base', 'clean')
        self.terms.unlink()
        result = self.git('commit', '--allow-empty', '-m', 'clean', check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'terms file', result.stdout + result.stderr)

    def test_hook_author_override_and_committer_name(self):
        self.assertEqual(self.install().returncode, 0)
        self.write('base', 'clean')
        self.commit()
        override = self.term + ' <' + IDENTITY[1] + '>'
        result = self.git('commit', '--allow-empty', '--author', override, '-m', 'clean', check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'identity', result.stdout + result.stderr)
        self.assertNotIn(self.term.encode(), result.stdout + result.stderr)
        env = dict(self.env, GIT_COMMITTER_NAME=self.term)
        result = self.git('commit', '--allow-empty', '-m', 'clean', env=env, check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'identity', result.stdout + result.stderr)
        self.assertNotIn(self.term.encode(), result.stdout + result.stderr)

    def test_own_files_generic_full_scan(self):
        for source in HERE.iterdir():
            if source.is_file():
                self.write('tools/publish/' + source.name, source.read_bytes())
        self.commit()
        result = self.scan(extra=['--generic-only'], terms=False)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
