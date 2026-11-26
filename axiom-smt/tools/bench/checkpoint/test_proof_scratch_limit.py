#!/usr/bin/env python3
"""Focused pure/failure tests for the draft confinement launcher."""

import hashlib
import json
import os
from pathlib import Path
import locations
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

if __name__ == '__main__' and len(sys.argv) >= 4 and sys.argv[1] == '_inject_fd':
    writable = os.open(sys.argv[2], os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                       os.O_NOFOLLOW, 0o600)
    os.dup2(writable, 99, inheritable=True)
    os.close(writable)
    os.execv(sys.argv[3], sys.argv[3:])

import proof_scratch_limit as target
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from integration_support import distinct_allowed_cores, requires_user_cgroups


class LauncherValidationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='proof-scratch-unit-', dir='/tmp')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.kwargs = {'tool_argv': [target.PYTHON, '-c', 'pass'],
                       'readonly_inputs': [], 'setup_marker': self.root / 'producer.setup.json',
                       'job_root': self.root, 'scratch_bytes': 1024 * 1024,
                       'inode_limit': 128, 'metadata_ceiling_bytes': 64 * 1024 * 1024}

    def test_budget_boundary_and_overflow(self):
        self.assertEqual(target.max_scratch_bytes(64 * 1024 * 1024), 896 * 1024 * 1024)
        with self.assertRaisesRegex(ValueError, 'combined proof footprint'):
            target.argv_for_stage('producer', **{**self.kwargs,
                                  'scratch_bytes': 896 * 1024 * 1024 + 4096})
        target.argv_for_stage('producer', **{**self.kwargs,
                              'scratch_bytes': 896 * 1024 * 1024})
        with self.assertRaises(ValueError):
            target.max_scratch_bytes(960 * 1024 * 1024)

    def test_read_only_argv_audit_allows_existing_marker_only_explicitly(self):
        argv = target.argv_for_stage('producer', **self.kwargs)
        parsed = target.parse_stage_argv(argv)
        self.assertEqual(parsed.stage, 'producer')
        self.assertEqual(parsed.tool_argv, self.kwargs['tool_argv'])
        with self.assertRaisesRegex(ValueError, 'exact proof scratch launcher'):
            target.parse_stage_argv([sys.executable, 'other.py', 'run', *argv[3:]])
        self.kwargs['setup_marker'].write_text('spent')
        with self.assertRaisesRegex(ValueError, 'already exists'):
            target.parse_stage_argv(argv)
        self.assertEqual(target.parse_stage_argv(argv, allow_existing_marker=True).stage,
                         'producer')

    def test_nix_python_aliases_audit_one_retained_launcher_argv(self):
        producer = shutil.which('python')
        auditor = shutil.which('python3')
        self.assertIsNotNone(producer)
        self.assertIsNotNone(auditor)
        self.assertEqual(Path(producer).resolve(strict=True),
                         Path(auditor).resolve(strict=True))
        argv_path = self.root / 'retained-argv.json'
        producer_code = (
            'import json,sys; from pathlib import Path; import proof_scratch_limit as p; '
            'root=Path(sys.argv[1]); '
            'argv=p.argv_for_stage("producer", tool_argv=[p.PYTHON,"-c","pass"], '
            'readonly_inputs=[], setup_marker=root/"producer.setup.json", '
            'job_root=root, scratch_bytes=1048576, inode_limit=128, '
            'metadata_ceiling_bytes=67108864); '
            'Path(sys.argv[2]).write_text(json.dumps(argv))')
        subprocess.run([producer, '-c', producer_code, str(self.root), str(argv_path)],
                       cwd=Path(__file__).resolve().parent, check=True, capture_output=True,
                       text=True)
        argv = locations.resolve_paths(json.loads(argv_path.read_text()))
        self.assertEqual(argv[0], str(Path(producer).resolve(strict=True)))
        auditor_code = ('import json,sys; from pathlib import Path; '
                        'import proof_scratch_limit as p; '
                        'print(p.parse_stage_argv(json.loads(Path(sys.argv[1]).read_text())).stage)')
        result = subprocess.run([auditor, '-c', auditor_code, str(argv_path)],
                                cwd=Path(__file__).resolve().parent, check=True,
                                capture_output=True, text=True)
        self.assertEqual(result.stdout, 'producer\n')

    def test_mutable_python_alias_is_not_an_exact_launcher_path(self):
        argv = target.argv_for_stage('producer', **self.kwargs)
        alias = self.root / 'mutable-python'
        alias.symlink_to(target.PYTHON)
        argv[0] = str(alias)
        with self.assertRaisesRegex(ValueError, 'exact proof scratch launcher'):
            target.parse_stage_argv(argv)

    def test_invalid_stage_paths_bind_and_existing_marker(self):
        with self.assertRaises(ValueError):
            target.argv_for_stage('other', **self.kwargs)
        with self.assertRaises(ValueError):
            target.argv_for_stage('producer', **{**self.kwargs,
                                  'setup_marker': self.root / '../producer.setup.json'})
        content = self.root / 'input'
        content.write_bytes(b'input')
        binding = target.ReadOnlyInput(content, Path('/tmp/probe/input'), 5,
                                       hashlib.sha256(b'input').hexdigest())
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            target.argv_for_stage('producer', **{**self.kwargs,
                                  'readonly_inputs': [binding, binding]})
        with self.assertRaises(ValueError):
            target.argv_for_stage('producer', **{**self.kwargs,
                                  'readonly_inputs': [target.ReadOnlyInput(
                                      content, Path('/sys/fs/cgroup/input'), 5,
                                      hashlib.sha256(b'input').hexdigest())]})
        self.kwargs['setup_marker'].write_text('existing')
        with self.assertRaisesRegex(ValueError, 'already exists'):
            target.argv_for_stage('producer', **self.kwargs)

    def test_symlink_source_and_in_place_mutation(self):
        source = self.root / 'source'
        alias = self.root / 'alias'
        source.write_bytes(b'input')
        alias.symlink_to(source)
        with self.assertRaises(OSError):
            target._open_pinned_file(alias)
        with self.assertRaisesRegex(RuntimeError, 'size mismatch'):
            target._open_pinned_file(source, 6)
        with self.assertRaisesRegex(RuntimeError, 'hash mismatch'):
            target._open_pinned_file(source, 5, '0' * 64)
        fd, identity = target._open_pinned_file(source, 5, hashlib.sha256(b'input').hexdigest())
        try:
            source.write_bytes(b'alter')
            with self.assertRaisesRegex(RuntimeError, 'changed'):
                target._check_pinned_fd(fd, identity)
        finally:
            os.close(fd)

    def test_symlink_marker_directory_and_missing_pinned_helper(self):
        alias = self.root / 'alias'
        alias.symlink_to(self.root)
        with self.assertRaises(OSError):
            target._open_owned_dir(alias)
        with mock.patch.dict(target.PINNED_SHA256,
                             {Path('/tmp/no-such-proof-sandbox-helper'): '0' * 64},
                             clear=True):
            with self.assertRaisesRegex(RuntimeError, 'dependency changed'):
                target.preflight()

    def test_path_replacement_retains_open_inode(self):
        source = self.root / 'source'
        old = self.root / 'old'
        source.write_bytes(b'input')
        fd, identity = target._open_pinned_file(source)
        try:
            source.rename(old)
            source.write_bytes(b'alter')
            try:
                target._check_pinned_fd(fd, identity)
            except RuntimeError:
                # A rename may update ctime and conservatively fail the stage.
                pass
            self.assertEqual(os.pread(fd, 5, 0), b'input')
            self.assertNotEqual(os.fstat(fd).st_ino, source.stat().st_ino)
        finally:
            os.close(fd)

    def test_marker_failure_unlinks_partial_record(self):
        marker = self.root / 'producer.setup.json'
        with mock.patch.object(target.os, 'fsync', side_effect=OSError('injected fsync fault')):
            with self.assertRaises(OSError):
                target._publish_marker(marker, {'status': 'test'})
        self.assertFalse(marker.exists())
        target._publish_marker(marker, {'status': 'test'})
        self.assertEqual(stat.S_IMODE(marker.stat().st_mode), 0o600)
        with self.assertRaises(FileExistsError):
            target._publish_marker(marker, {'status': 'again'})
        with self.assertRaisesRegex(RuntimeError, '64 KiB'):
            target._publish_marker(self.root / 'large', {'data': 'x' * 65536})

    def test_parent_directory_fsync_fault_removes_parseable_marker(self):
        marker = self.root / 'producer.setup.json'
        actual_fsync = os.fsync

        def fail_directory_only(fd):
            if stat.S_ISDIR(os.fstat(fd).st_mode):
                raise OSError('injected directory fsync fault')
            return actual_fsync(fd)

        with mock.patch.object(target.os, 'fsync', side_effect=fail_directory_only):
            with self.assertRaises(OSError):
                target._publish_marker(marker, {'success': True})
        self.assertFalse(marker.exists())

    def test_fifo_inode_replacement_fails_closed(self):
        fifo = self.root / 'attest'
        os.mkfifo(fifo, 0o600)
        original = target._fifo_identity(fifo)
        replacement = self.root / 'replacement'
        os.mkfifo(replacement, 0o600)
        incoming = target._fifo_identity(replacement)
        self.assertNotEqual((original['device'], original['inode']),
                            (incoming['device'], incoming['inode']))
        os.replace(replacement, fifo)
        with self.assertRaisesRegex(RuntimeError, 'identity changed'):
            target._fifo_identity(fifo, original)

    def test_attestation_trailing_garbage_fails_closed(self):
        attest_read, attest_write = os.pipe()
        info_read, info_write = os.pipe()
        try:
            os.write(attest_write, b'{"nonce":"n"}\nforged-trailer')
            os.write(info_write, b'{"child-pid":10}')
            os.close(attest_write)
            attest_write = None
            os.close(info_write)
            info_write = None
            process = mock.Mock()
            process.poll.return_value = None
            with self.assertRaisesRegex(RuntimeError, 'malformed attestation framing'):
                target._read_startup(attest_read, info_read, process, 'n')
        finally:
            for fd in (attest_read, attest_write, info_read, info_write):
                if fd is not None:
                    os.close(fd)

    def test_blocked_attestation_startup_times_out(self):
        attest_read, attest_write = os.pipe()
        info_read, info_write = os.pipe()
        try:
            process = mock.Mock()
            process.poll.return_value = None
            with mock.patch.object(target, 'START_SECONDS', 0.05):
                with self.assertRaisesRegex(RuntimeError, 'startup timeout'):
                    target._read_startup(attest_read, info_read, process, 'n')
        finally:
            for fd in (attest_read, attest_write, info_read, info_write):
                os.close(fd)


class RealBenchExecConfinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        for command, expected in (('runexec', 'runexec 3.27'),
                                  ('taskset', 'taskset from util-linux 2.41.3')):
            executable = shutil.which(command)
            if executable is None:
                raise RuntimeError(f'{command} must be in the dev shell')
            actual = subprocess.check_output([executable, '--version'], text=True).strip()
            if actual != expected:
                raise RuntimeError(f'{command} runtime version drift: {actual}')

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='proof-scratch-scope-test-', dir='/tmp')
        self.addCleanup(temporary.cleanup)
        self.parent = Path(temporary.name)
        self.CORES = distinct_allowed_cores(4)

    @staticmethod
    def binding(source, destination):
        source = Path(source)
        return target.ReadOnlyInput(source, Path(destination), source.stat().st_size,
                                    hashlib.sha256(source.read_bytes()).hexdigest())

    @staticmethod
    def tool_body(path):
        # BenchExec puts the argv header before the first rule and the tool stream after it.
        output = Path(path).read_text()
        return output.split('--------------------------------------------------------------------------------\n', 1)[1]

    def execute(self, name, code=None, *, tool_argv=None, readonly_inputs=(),
                stage='producer', inject_fd=False, cpu_seconds=12,
                memory_bytes=512_000_000, wall_seconds=8,
                expected_return=0, observe_pids=False, wrapped_output=False):
        job = self.parent / name
        job.mkdir(mode=0o700)
        (job / 'work').mkdir()
        if tool_argv is None:
            tool_argv = [sys.executable, '-c', code]
        argv = target.argv_for_stage(stage,
                                     tool_argv=tool_argv,
                                     readonly_inputs=readonly_inputs, job_root=job,
                                     setup_marker=job / f'{stage}.setup.json',
                                     scratch_bytes=1024 * 1024, inode_limit=128,
                                     metadata_ceiling_bytes=64 * 1024 * 1024)
        escape = self.parent / 'outside-writable-fd-target'
        if inject_fd:
            argv = [sys.executable, str(Path(__file__).resolve()), '_inject_fd',
                    str(escape), *argv]
        if wrapped_output:
            argv = [sys.executable, str(Path(__file__).with_name('proof_output_limit.py')),
                    '--stdout', str(job / 'raw.stdout'), '--stderr', str(job / 'raw.stderr'),
                    '--result', str(job / 'raw.result'), '--cap-bytes', str(128 * 1024),
                    '--', *argv]
        runexec = shutil.which('runexec')
        taskset = shutil.which('taskset')
        self.assertIsNotNone(runexec, 'BenchExec runexec must be in the dev shell')
        self.assertIsNotNone(taskset, 'taskset must be in the dev shell')
        command = [taskset, '--cpu-list', ','.join(map(str, self.CORES)),
                   runexec, '--no-container', '--walltimelimit', str(wall_seconds),
                   '--timelimit', str(cpu_seconds), '--memlimit', str(memory_bytes),
                   '--output', str(job / 'tool.stdout'), '--dir', str(job / 'work'),
                   '--', *argv]
        observed = {}
        stop = threading.Event()

        def sample_scope():
            marker_path = job / f'{stage}.setup.json'
            while not stop.wait(0.01):
                try:
                    scope_path = Path(locations.resolve_paths(json.loads(marker_path.read_text()))['scope']['scope'])
                    for cgroup_file in scope_path.rglob('cgroup.procs'):
                        for raw_pid in cgroup_file.read_text().split():
                            pid = int(raw_pid)
                            if pid in observed:
                                continue
                            status = Path(f'/proc/{pid}/status').read_text()
                            nspid = next((line.split()[1:] for line in status.splitlines()
                                          if line.startswith('NSpid:')), [])
                            raw_stat = Path(f'/proc/{pid}/stat').read_text()
                            ticks = int(raw_stat[raw_stat.rfind(')') + 2:].split()[19])
                            observed[pid] = {'nspid': [int(value) for value in nspid],
                                             'start_ticks': ticks}
                except (OSError, ValueError, KeyError, IndexError):
                    pass

        observer = threading.Thread(target=sample_scope, daemon=True) if observe_pids else None
        if observer is not None:
            observer.start()
        try:
            result = subprocess.run(command, capture_output=True, text=True,
                                    timeout=wall_seconds + 12,
                                    env={**os.environ, 'LANG': 'C', 'LC_ALL': 'C'})
        finally:
            stop.set()
            if observer is not None:
                observer.join(timeout=2)
        self.assertEqual(result.returncode, 0, result.stderr)
        if expected_return is not None:
            self.assertRegex(result.stdout, rf'(?m)^returnvalue={expected_return}$')
        self.assertRegex(result.stdout, r'(?m)^cputime=[0-9.]+s$')
        self.assertRegex(result.stdout, r'(?m)^memory=[0-9]+B$')
        marker = locations.resolve_paths(json.loads((job / f'{stage}.setup.json').read_text()))
        scope = Path(marker['scope']['scope'])
        self.assertEqual(marker['scope']['affinity'], list(self.CORES))
        self.assertRegex(scope.name, r'^benchexec_[A-Za-z0-9_-]+\.scope$')
        self.assertTrue(str(scope).startswith('/sys/fs/cgroup/'))
        deadline = time.monotonic() + 2
        while scope.exists() and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertFalse(scope.exists())
        self.assertEqual(marker['attestation']['landlock']['abi'], 6)
        self.assertEqual(marker['attestation']['status']['CapEff'], '0000000000000000')
        self.assertEqual(marker['attestation']['status']['Seccomp'], '2')
        self.assertEqual(marker['scratch']['bytes'], 1024 * 1024)
        host_mountpoint = marker['host_mountpoint']
        self.assertEqual(Path(host_mountpoint['path']).parent, job)
        self.assertRegex(Path(host_mountpoint['path']).name,
                         rf'^\.axiom-proof-{stage}-[0-9a-f]{{24}}$')
        self.assertGreater(host_mountpoint['device'], 0)
        self.assertGreater(host_mountpoint['inode'], 0)
        return job, escape, result, marker, observed

    @requires_user_cgroups
    def test_actual_owned_scope_smoke(self):
        job, _, _, _, _ = self.execute('smoke', '''
import errno, json, os, socket
observed = {'fds': [fd for fd in range(3, 64)
                    if os.path.exists(f'/proc/self/fd/{fd}')]}
try:
    open('/var/tmp/proof-scope-smoke', 'wb').write(b'escape')
    observed['outside_write'] = 'ALLOWED'
except OSError as error:
    observed['outside_write'] = error.errno
try:
    socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    observed['socket'] = 'ALLOWED'
except OSError as error:
    observed['socket'] = error.errno
print(json.dumps(observed, sort_keys=True))
assert observed == {'fds': [], 'outside_write': errno.EROFS,
                    'socket': errno.EPERM}
''')
        self.assertIn(b'"socket": 1', (job / 'tool.stdout').read_bytes())

    @requires_user_cgroups
    def test_inherited_outside_writable_fd_does_not_reach_tool(self):
        job, escape, _, _, _ = self.execute('inherited-fd', '''
import errno, json, os
try:
    os.write(99, b'ESCAPED')
    result = 'ALLOWED'
except OSError as error:
    result = error.errno
fds = [fd for fd in range(3, 128)
       if os.path.exists(f'/proc/self/fd/{fd}')]
print(json.dumps({'write_fd_99': result, 'open_fds_above_2': fds},
                 sort_keys=True))
assert result == errno.EBADF and fds == []
''', inject_fd=True)
        self.assertEqual(escape.read_bytes(), b'')
        self.assertIn(b'"write_fd_99": 9', (job / 'tool.stdout').read_bytes())

    @requires_user_cgroups
    def test_ipc_mount_cgroup_quota_inode_and_rapid_unlink(self):
        job, _, _, marker, _ = self.execute('negative-controls', '''
import ctypes, errno, json, os, socket
results = {}
def attempt(name, operation):
    try:
        operation()
    except OSError as error:
        results[name] = error.errno
    else:
        results[name] = 'ALLOWED'
attempt('outside_write', lambda: open('/var/tmp/proof-outside-probe', 'wb').write(b'x'))
attempt('repo_write', lambda: open('/var/.proof-outside-probe', 'wb').write(b'x'))
attempt('socket', lambda: socket.socket(socket.AF_UNIX, socket.SOCK_STREAM))
attempt('memfd', lambda: os.memfd_create('bypass'))
attempt('cgroup_migration', lambda: open('/sys/fs/cgroup/cgroup.procs', 'w').write(str(os.getpid())))
libc = ctypes.CDLL(None, use_errno=True)
libc.syscall.restype = ctypes.c_long
for name, number in [('mount', 165), ('unshare', 272), ('setns', 308),
                     ('io_uring_setup', 425), ('shmget', 29)]:
    value = libc.syscall(number, -1, 0, 0, 0, 0)
    results[name] = ctypes.get_errno() if value == -1 else 'ALLOWED'
attempt('quota', lambda: open('/tmp/quota-test', 'wb').write(b'x' * (2 * 1024 * 1024)))
os.unlink('/tmp/quota-test')
for i in range(32):
    with open('/tmp/rapid', 'wb') as output: output.write(b'x' * (512 * 1024))
    os.unlink('/tmp/rapid')
results['rapid_cycles'] = 32
made = []
for i in range(256):
    try:
        path = f'/tmp/inode-{i}'
        open(path, 'xb').close()
        made.append(path)
    except OSError as error:
        results['inode_exhaustion'] = {'errno': error.errno, 'created': len(made)}
        break
for path in made: os.unlink(path)
results['fifos_after_exec'] = [name for name in os.listdir('/tmp')
                               if name.startswith('.axiom-proof-')]
results['open_fds'] = [fd for fd in range(3, 64)
                       if os.path.exists(f'/proc/self/fd/{fd}')]
print(json.dumps(results, sort_keys=True))
assert results['outside_write'] == errno.EROFS
assert results['repo_write'] == errno.EROFS
assert results['socket'] == errno.EPERM
assert results['memfd'] == errno.EPERM
for name in ('mount', 'unshare', 'setns', 'io_uring_setup', 'shmget'):
    assert results[name] == errno.EPERM, (name, results[name])
assert results['cgroup_migration'] == errno.EROFS
assert results['quota'] == errno.ENOSPC
assert results['inode_exhaustion']['errno'] == errno.ENOSPC
assert results['fifos_after_exec'] == []
assert results['open_fds'] == []
''')
        output = (job / 'tool.stdout').read_text()
        self.assertIn('"rapid_cycles": 32', output)
        self.assertEqual(marker['scratch']['bytes'], 1024 * 1024)

    @requires_user_cgroups
    def test_x32_syscall_number_is_killed(self):
        job, _, result, _, _ = self.execute('x32', '''
import ctypes
ctypes.CDLL(None).syscall(0x40000000 | 41, 1, 1, 0)
print('X32_ESCAPED')
''', expected_return=None)
        self.assertNotIn('X32_ESCAPED', self.tool_body(job / 'tool.stdout'))
        self.assertIn('returnvalue=1', result.stdout)
        self.assertIn('confined producer exited 159',
                      self.tool_body(job / 'tool.stdout'))

    @requires_user_cgroups
    def test_detached_descendant_cannot_migrate_or_survive_scope(self):
        job, _, _, _, observed = self.execute('detach', '''
import json, os, time
first = os.fork()
if first == 0:
    os.setsid()
    second = os.fork()
    if second == 0:
        try:
            open('/sys/fs/cgroup/cgroup.procs', 'w').write(str(os.getpid()))
            migration = 'ALLOWED'
        except OSError as error:
            migration = error.errno
        print(json.dumps({'role': 'grandchild', 'pidns_pid': os.getpid(),
                          'pgid': os.getpgrp(), 'migration': migration}), flush=True)
        time.sleep(30)
        os._exit(0)
    os._exit(0)
os.waitpid(first, 0)
time.sleep(0.4)
print(json.dumps({'role': 'parent', 'pidns_pid': os.getpid()}), flush=True)
''', wall_seconds=3, observe_pids=True)
        output = (job / 'tool.stdout').read_text()
        self.assertIn('"role": "grandchild"', output)
        self.assertIn('"migration": 30', output)
        descendants = [(pid, identity) for pid, identity in observed.items()
                       if identity['nspid'] and identity['nspid'][-1] == 4]
        self.assertTrue(descendants, observed)
        for pid, identity in descendants:
            try:
                raw_stat = Path(f'/proc/{pid}/stat').read_text()
            except FileNotFoundError:
                continue
            current_ticks = int(raw_stat[raw_stat.rfind(')') + 2:].split()[19])
            self.assertNotEqual(current_ticks, identity['start_ticks'])

    @requires_user_cgroups
    def test_benchexec_cpu_and_memory_accounting_enforce_limits(self):
        spin, _, cpu_result, _, _ = self.execute('spin', 'while True: pass',
                                                 cpu_seconds=1, wall_seconds=8,
                                                 expected_return=None)
        self.assertIn('terminationreason=cputime', cpu_result.stdout)
        self.assertNotIn('ESCAPED', self.tool_body(spin / 'tool.stdout'))
        allocate, _, memory_result, _, _ = self.execute('allocate', '''
data = bytearray(128 * 1024 * 1024)
data[:] = b'x' * len(data)
print('ALLOC_ESCAPED')
''', memory_bytes=64_000_000, expected_return=None)
        self.assertIn('terminationreason=memory', memory_result.stdout)
        self.assertNotIn('ALLOC_ESCAPED', self.tool_body(allocate / 'tool.stdout'))

    @requires_user_cgroups
    def test_tiny_cvc5_cpc_production_and_ethos_check(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        here = Path(__file__).resolve().parent
        provision = subprocess.run(
            [sys.executable, str(here / 'provision_proof_fixtures.py')],
            capture_output=True, text=True, timeout=20)
        self.assertEqual(provision.returncode, 0,
                         f'{provision.stderr}; provision tiny tools with --download')
        fixture = here / 'proof_fixtures' / 'synthetic-qf-uf-unsat.smt2'
        cvc5 = locations.path('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion/cvc5-1.3.2-release/cvc5')
        original = self.binding(fixture, '/tmp/probe/tiny-unsat.smt2')
        producer, _, _, _, _ = self.execute(
            'tiny-cvc5', tool_argv=['/tmp/cvc5', '--dump-proofs',
                                    '--proof-format-mode=cpc', '--proof-print-reference',
                                    '--proof-granularity=dsl-rewrite',
                                    '/tmp/probe/tiny-unsat.smt2'],
            readonly_inputs=[original, self.binding(cvc5, '/tmp/cvc5')],
            wall_seconds=12)
        output = self.tool_body(producer / 'tool.stdout')
        self.assertIn('unsat\n(\n', output)
        self.assertIn('(step @p3 false :rule contra', output)

        raw = (here / 'proof_fixtures' / 'granularity-dsl-rewrite-dag.raw').read_bytes()
        self.assertTrue(raw.startswith(b'unsat\n(\n') and raw.endswith(b'\n)\n'))
        proof = self.parent / 'tiny-proof.cpc'
        proof.write_bytes(b'(include "/tmp/signature/Cpc.eo")\n'
                          b'(include "/tmp/signature/expert/CpcExpert.eo")\n'
                          b'(reference "/tmp/probe/tiny-unsat.smt2")\n' +
                          raw[len(b'unsat\n(\n'):-len(b'\n)\n')] + b'\n')
        packet = locations.resolve_paths(json.loads((here / 'proof-adjudication-execution.json').read_text()))
        signature_root = Path(packet['signature']['root'])
        bindings = [original, self.binding(proof, '/tmp/probe/tiny-proof.cpc'),
                    self.binding(locations.path('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion/ethos-0.2.4/ethos'),
                                 '/tmp/ethos')]
        for pin in packet['signature']['files']:
            source = Path(pin['path'])
            self.assertEqual((source.stat().st_size,
                              hashlib.sha256(source.read_bytes()).hexdigest()),
                             (pin['bytes'], pin['sha256']))
            bindings.append(target.ReadOnlyInput(
                source, Path('/tmp/signature') / source.relative_to(signature_root),
                pin['bytes'], pin['sha256']))
        checker, _, _, _, _ = self.execute(
            'tiny-ethos', stage='checker', tool_argv=[
                '/tmp/ethos', '--include=/tmp/signature/Cpc.eo',
                '--include=/tmp/signature/expert/CpcExpert.eo',
                '--require-proof-of-false', '/tmp/probe/tiny-proof.cpc'],
            readonly_inputs=bindings, wall_seconds=12)
        self.assertIn('correct\n', self.tool_body(checker / 'tool.stdout'))

    @requires_user_cgroups
    def test_live_aggregate_output_cap_with_launcher_child(self):
        job, _, result, _, _ = self.execute('flood-wrapped', '''
import os
os.write(1, b'x' * (1024 * 1024))
print('FLOOD_ESCAPED')
''', wrapped_output=True, expected_return=2)
        capture = locations.resolve_paths(json.loads((job / 'raw.result').read_text()))
        self.assertFalse(capture['success'])
        self.assertEqual((job / 'raw.stdout').stat().st_size, 128 * 1024)
        self.assertGreater(capture['observed_bytes'], 128 * 1024)
        self.assertIn('returnvalue=2', result.stdout)
        self.assertNotIn('FLOOD_ESCAPED', (job / 'raw.stdout').read_text())


if __name__ == '__main__':
    unittest.main()
