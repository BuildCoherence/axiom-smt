#!/usr/bin/env python3
"""Run one proof-tool stage with quota-limited private scratch and no external writes.

The confined tool is untrusted. Same-UID host processes are trusted infrastructure:
they can reach a private mount through /proc/<pid>/root and alter owned artifacts.
The FIFO nonce correlates trusted launcher halves; it is not a credential against
a hostile peer running under the same host UID.
"""

import argparse
import ctypes
from dataclasses import dataclass
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import secrets
import selectors
import signal
import stat
import struct
import subprocess
import sys
import time


HERE = Path(__file__).resolve()
PYTHON = str(Path(sys.executable).resolve(strict=True))
BWRAP = Path('/nix/store/gr9l6ql3wg70idpqlqhnfdx81hak22c8-bubblewrap-0.11.0/bin/bwrap')
UNSHARE = Path('/nix/store/g9j1acjf93mhbqn4hf6xg9acwykc7hnm-util-linux-2.41.3-bin/bin/unshare')
MOUNT = Path('/nix/store/2fpvkl2j475z3j44yfn5p405f9hhdnsw-util-linux-2.41.3-mount/bin/mount')
UMOUNT = Path('/nix/store/2fpvkl2j475z3j44yfn5p405f9hhdnsw-util-linux-2.41.3-mount/bin/umount')
LIBSECCOMP = Path('/nix/store/fgazg1ci420wj8sp0psjc4z9jlri293s-libseccomp-2.6.0-lib/lib/libseccomp.so.2.6.0')
PINNED_SHA256 = {
    BWRAP: 'db6092eb9408741f49102d4c25e149a22e5c1564e7df091989a9250fe9a5585c',
    UNSHARE: '854041eb3b7eaee9c2d069f89bd27b9ef9d5fc3f9ef7d2821aea744fd50b9640',
    MOUNT: '8257032fb15dc0ed632aa8d2a98c74ae29608dd2f271940bda6c5c56ce29261b',
    UMOUNT: '7136c75a388db8d7784c54723f628e0fef1dc0523528d6a433a17e0f2637dd20',
    LIBSECCOMP: '1b1506a95be27514b6bfca95d9961b5a2890c8d88a5bbf38db50b7c0f3baff7f',
}
METHOD_TREE_BYTES = 5 * 1024**3
RAW_AND_PROOF_BYTES = 4 * 1024**3
PROOF_MOUNT_BYTES = os.sysconf('SC_PAGE_SIZE')
PROOF_DESTINATION = Path('/var/tmp/.axiom-proof-output')
CHECKER_OUTPUT_BYTES = 64 * 1024**2
MAX_MARKER_BYTES = 64 * 1024
START_SECONDS = 8
MAX_INPUTS = 128
SCOPE_NAME = re.compile(r'benchexec_[A-Za-z0-9_-]+\.scope\Z')
DENIED_SYSCALLS = (
    'socket', 'socketpair', 'connect', 'bind', 'listen', 'accept', 'accept4',
    'shutdown', 'sendto', 'sendmsg', 'sendmmsg', 'recvfrom', 'recvmsg',
    'recvmmsg', 'getsockopt', 'setsockopt', 'getpeername', 'getsockname',
    'shmget', 'shmat', 'shmdt', 'shmctl', 'semget', 'semop', 'semtimedop',
    'semctl', 'msgget', 'msgsnd', 'msgrcv', 'msgctl',
    'mq_open', 'mq_unlink', 'mq_timedsend', 'mq_timedreceive', 'mq_notify',
    'mq_getsetattr', 'memfd_create', 'memfd_secret', 'userfaultfd',
    'io_uring_setup', 'io_uring_enter', 'io_uring_register',
    'pidfd_open', 'pidfd_getfd', 'pidfd_send_signal', 'process_vm_readv',
    'process_vm_writev', 'process_madvise', 'ptrace', 'kcmp',
    'mount', 'umount2', 'move_mount', 'fsopen', 'fsconfig', 'fsmount',
    'open_tree', 'mount_setattr', 'pivot_root', 'unshare', 'setns', 'chroot',
    'open_by_handle_at', 'name_to_handle_at',
    'bpf', 'perf_event_open', 'keyctl', 'add_key', 'request_key',
)


@dataclass(frozen=True)
class ReadOnlyInput:
    source: Path
    destination: Path
    size: int
    sha256: str


@dataclass(frozen=True)
class WritableProof:
    source: Path
    destination: Path
    device: int
    inode: int
    limit: int


def max_scratch_bytes(metadata_ceiling_bytes):
    if type(metadata_ceiling_bytes) is not int or metadata_ceiling_bytes < 0:
        raise ValueError('invalid metadata ceiling')
    maximum = METHOD_TREE_BYTES - RAW_AND_PROOF_BYTES - CHECKER_OUTPUT_BYTES - metadata_ceiling_bytes
    if maximum <= 0:
        raise ValueError('metadata leaves no scratch quota')
    return maximum


def _absolute_path(path):
    raw = os.fspath(path)
    parts = raw.split('/')
    if (not raw.startswith('/') or '\x00' in raw or
            any(part in ('', '.', '..') for part in parts[1:])):
        raise ValueError(f'unsafe path: {raw}')
    return Path(raw)


def _validate(stage, tool_argv, readonly_inputs, setup_marker, job_root,
              scratch_bytes, inode_limit, metadata_ceiling_bytes,
              *, writable_proof=None, allow_existing_marker=False):
    if stage not in ('producer', 'gate', 'checker'):
        raise ValueError('invalid proof stage')
    root = _absolute_path(job_root)
    marker = _absolute_path(setup_marker)
    if marker.parent != root or marker.name != f'{stage}.setup.json':
        raise ValueError('setup marker must use fixed owned-tree path')
    if not allow_existing_marker and (marker.exists() or marker.is_symlink()):
        raise ValueError('setup marker already exists')
    if (not isinstance(tool_argv, (tuple, list)) or not tool_argv or
            any(not isinstance(value, str) or '\x00' in value for value in tool_argv) or
            not Path(tool_argv[0]).is_absolute()):
        raise ValueError('invalid exact tool argv')
    if type(scratch_bytes) is not int or scratch_bytes <= 0 or scratch_bytes % os.sysconf('SC_PAGE_SIZE'):
        raise ValueError('scratch quota must be positive and page aligned')
    if type(inode_limit) is not int or not 64 <= inode_limit <= 100_000:
        raise ValueError('invalid scratch inode limit')
    mount_reserve = PROOF_MOUNT_BYTES if writable_proof is not None else 0
    if scratch_bytes + mount_reserve > max_scratch_bytes(metadata_ceiling_bytes):
        raise ValueError('combined proof footprint exceeds 5 GiB')
    if (not isinstance(readonly_inputs, (tuple, list)) or
            len(readonly_inputs) > MAX_INPUTS or
            any(not isinstance(item, ReadOnlyInput) for item in readonly_inputs)):
        raise ValueError('invalid read-only input list')
    destinations = set()
    for item in readonly_inputs:
        _absolute_path(item.source)
        destination = _absolute_path(item.destination)
        if (destination == Path('/tmp/.proof_scratch_limit.py') or
                Path('/tmp') not in destination.parents or
                destination.name.startswith('.axiom-proof-') or
                destination in destinations or type(item.size) is not int or item.size < 0 or
                not re.fullmatch(r'[0-9a-f]{64}', item.sha256)):
            raise ValueError('invalid or duplicate read-only binding')
        destinations.add(destination)
    if writable_proof is not None:
        if stage != 'producer' or not isinstance(writable_proof, WritableProof):
            raise ValueError('only producer may bind one writable proof')
        source = _absolute_path(writable_proof.source)
        destination = _absolute_path(writable_proof.destination)
        if (root not in source.parents or destination != PROOF_DESTINATION or
                destination in destinations or
                type(writable_proof.device) is not int or writable_proof.device <= 0 or
                type(writable_proof.inode) is not int or writable_proof.inode <= 0 or
                type(writable_proof.limit) is not int or
                not 0 < writable_proof.limit <= RAW_AND_PROOF_BYTES):
            raise ValueError('invalid writable proof binding')
    return root, marker


def argv_for_stage(stage, *, tool_argv, readonly_inputs, setup_marker, job_root,
                   scratch_bytes, inode_limit, metadata_ceiling_bytes,
                   writable_proof=None):
    _validate(stage, tool_argv, readonly_inputs, setup_marker, job_root,
              scratch_bytes, inode_limit, metadata_ceiling_bytes,
              writable_proof=writable_proof)
    argv = [PYTHON, str(HERE), 'run', '--stage', stage, '--job-root', str(job_root),
            '--setup-marker', str(setup_marker), '--scratch-bytes', str(scratch_bytes),
            '--inode-limit', str(inode_limit), '--metadata-ceiling', str(metadata_ceiling_bytes)]
    for item in readonly_inputs:
        argv += ['--input', str(item.source), str(item.destination), str(item.size), item.sha256]
    if writable_proof is not None:
        item = writable_proof
        argv += ['--writable-proof', str(item.source), str(item.destination),
                 str(item.device), str(item.inode), str(item.limit)]
    return argv + ['--', *tool_argv]


def _sha_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def preflight():
    if os.uname().machine != 'x86_64':
        raise RuntimeError('only pinned x86-64 sandbox policy is supported')
    for path, expected in PINNED_SHA256.items():
        if not path.is_file() or _sha_file(path) != expected:
            raise RuntimeError(f'pinned sandbox dependency changed: {path}')
    libc = ctypes.CDLL(None, use_errno=True)
    libc.syscall.restype = ctypes.c_long
    abi = libc.syscall(444, ctypes.c_void_p(), 0, 1)
    if abi != 6:
        raise RuntimeError(f'Landlock ABI 6 required, found {abi}')
    return {'landlock_abi': abi, 'dependencies': {str(p): h for p, h in PINNED_SHA256.items()}}


def _open_pinned_file(path, expected_size=None, expected_sha=None):
    path = _absolute_path(path)
    directory = os.open('/', os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in path.parts[1:-1]:
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                              dir_fd=directory)
            os.close(directory)
            directory = next_fd
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
    finally:
        os.close(directory)
    try:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode):
            raise ValueError(f'nonregular pinned input: {path}')
        digest = hashlib.sha256()
        offset = 0
        while offset < before.st_size:
            block = os.pread(fd, min(1024 * 1024, before.st_size - offset), offset)
            if not block:
                raise RuntimeError(f'pinned input shortened: {path}')
            digest.update(block)
            offset += len(block)
        after = os.fstat(fd)
        identity = (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
                    before.st_ctime_ns)
        if identity != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns,
                        after.st_ctime_ns):
            raise RuntimeError(f'pinned input changed during hash: {path}')
        actual_sha = digest.hexdigest()
        if expected_size is not None and before.st_size != expected_size:
            raise RuntimeError(f'pinned input size mismatch: {path}')
        if expected_sha is not None and actual_sha != expected_sha:
            raise RuntimeError(f'pinned input hash mismatch: {path}')
        return fd, {'source': str(path), 'size': before.st_size, 'sha256': actual_sha,
                    'device': before.st_dev, 'inode': before.st_ino,
                    'mtime_ns': before.st_mtime_ns, 'ctime_ns': before.st_ctime_ns}
    except BaseException:
        os.close(fd)
        raise


def verify_pinned_input(item):
    """Rehash a source against its declared size and digest for read-only audit."""
    if not isinstance(item, ReadOnlyInput):
        raise TypeError('expected ReadOnlyInput')
    fd, identity = _open_pinned_file(item.source, item.size, item.sha256)
    try:
        _check_pinned_fd(fd, identity)
        return identity
    finally:
        os.close(fd)


def _open_writable_proof(item):
    """Hold the sole writable host inode through bubblewrap startup."""
    directory = _open_owned_dir(item.source.parent)
    try:
        fd = os.open(item.source.name, os.O_RDWR | os.O_NOFOLLOW,
                     dir_fd=directory)
        try:
            opened = os.fstat(fd)
            named = os.stat(item.source.name, dir_fd=directory,
                            follow_symlinks=False)
            expected = (item.device, item.inode)
            if (not stat.S_ISREG(opened.st_mode) or opened.st_uid != os.getuid() or
                    stat.S_IMODE(opened.st_mode) != 0o600 or opened.st_nlink != 1 or
                    opened.st_size != 0 or
                    (opened.st_dev, opened.st_ino) != expected or
                    (named.st_dev, named.st_ino) != expected or
                    named.st_mode != opened.st_mode):
                raise RuntimeError('writable proof source identity changed')
            return fd
        except BaseException:
            os.close(fd)
            raise
    finally:
        os.close(directory)


def _check_pinned_fd(fd, expected):
    before = os.fstat(fd)
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
            before.st_ctime_ns) != (expected['device'], expected['inode'], expected['size'],
                                     expected['mtime_ns'], expected['ctime_ns']):
        raise RuntimeError(f'pinned input changed: {expected["source"]}')
    digest = hashlib.sha256()
    offset = 0
    while offset < expected['size']:
        block = os.pread(fd, min(1024 * 1024, expected['size'] - offset), offset)
        if not block:
            raise RuntimeError(f'pinned input shortened: {expected["source"]}')
        digest.update(block)
        offset += len(block)
    if digest.hexdigest() != expected['sha256']:
        raise RuntimeError(f'pinned input content changed: {expected["source"]}')


def _open_owned_dir(path):
    path = _absolute_path(path)
    directory = os.open('/', os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in path.parts[1:]:
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                              dir_fd=directory)
            os.close(directory)
            directory = next_fd
        if os.fstat(directory).st_uid != os.getuid():
            raise ValueError(f'unowned marker directory: {path}')
        return directory
    except BaseException:
        os.close(directory)
        raise


def _write_all(fd, data):
    while data:
        count = os.write(fd, data)
        if not count:
            raise OSError('short setup write')
        data = data[count:]


def _publish_marker(path, value):
    data = (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()
    if len(data) > MAX_MARKER_BYTES:
        raise RuntimeError('setup marker exceeds fixed 64 KiB cap')
    directory = _open_owned_dir(path.parent)
    try:
        fd = os.open(path.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                     0o600, dir_fd=directory)
        identity = os.fstat(fd)
        try:
            _write_all(fd, data)
            os.fsync(fd)
            os.close(fd)
            fd = None
            os.fsync(directory)
        except BaseException:
            if fd is not None:
                os.close(fd)
            try:
                current = os.stat(path.name, dir_fd=directory, follow_symlinks=False)
            except FileNotFoundError:
                current = None
            if current is not None and (current.st_dev, current.st_ino) == (
                    identity.st_dev, identity.st_ino):
                os.unlink(path.name, dir_fd=directory)
                try:
                    os.fsync(directory)
                except OSError:
                    pass
            raise
    finally:
        os.close(directory)


def _scope_identity():
    membership = Path('/proc/self/cgroup').read_text().strip()
    if not membership.startswith('0::/'):
        raise RuntimeError('unified cgroup membership unavailable')
    pieces = membership[4:].split('/')
    matching = [i for i, piece in enumerate(pieces) if SCOPE_NAME.fullmatch(piece)]
    if len(matching) != 1:
        raise RuntimeError('not inside one identified BenchExec-owned scope')
    scope = Path('/sys/fs/cgroup') / '/'.join(pieces[:matching[0] + 1])
    if not scope.is_dir():
        raise RuntimeError('physical BenchExec-owned scope missing')
    raw_stat = Path('/proc/self/stat').read_text()
    start_ticks = int(raw_stat[raw_stat.rfind(')') + 2:].split()[19])
    return {'membership': membership, 'scope': str(scope), 'pid': os.getpid(),
            'start_ticks': start_ticks, 'affinity': sorted(os.sched_getaffinity(0))}


def _make_seccomp_bpf():
    library = ctypes.CDLL(str(LIBSECCOMP), use_errno=True)
    library.seccomp_arch_native.restype = ctypes.c_uint32
    library.seccomp_init.argtypes = [ctypes.c_uint32]
    library.seccomp_init.restype = ctypes.c_void_p
    library.seccomp_attr_set.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_uint32]
    library.seccomp_attr_set.restype = ctypes.c_int
    library.seccomp_syscall_resolve_name_arch.argtypes = [ctypes.c_uint32, ctypes.c_char_p]
    library.seccomp_syscall_resolve_name_arch.restype = ctypes.c_int
    library.seccomp_rule_add_exact_array.argtypes = [ctypes.c_void_p, ctypes.c_uint32,
                                                      ctypes.c_int, ctypes.c_uint, ctypes.c_void_p]
    library.seccomp_rule_add_exact_array.restype = ctypes.c_int
    library.seccomp_export_bpf.argtypes = [ctypes.c_void_p, ctypes.c_int]
    library.seccomp_export_bpf.restype = ctypes.c_int
    library.seccomp_release.argtypes = [ctypes.c_void_p]
    arch = library.seccomp_arch_native()
    if arch != 0xc000003e:
        raise RuntimeError('libseccomp native architecture is not x86-64')
    context = library.seccomp_init(0x7fff0000)
    if not context:
        raise RuntimeError('libseccomp context unavailable')
    try:
        if library.seccomp_attr_set(context, 2, 0x80000000):
            raise RuntimeError('libseccomp bad-architecture action unavailable')
        for name in DENIED_SYSCALLS:
            number = library.seccomp_syscall_resolve_name_arch(arch, name.encode())
            if number < 0 or library.seccomp_rule_add_exact_array(
                    context, 0x00050001, number, 0, None):
                raise RuntimeError(f'libseccomp cannot deny syscall {name}')
        fd = os.memfd_create('axiom-proof-seccomp', os.MFD_ALLOW_SEALING)
        try:
            if library.seccomp_export_bpf(context, fd):
                raise RuntimeError('libseccomp BPF export failed')
            os.lseek(fd, 0, os.SEEK_SET)
            data = os.read(fd, 4096)
            if os.read(fd, 1) or not data or len(data) % 8:
                raise RuntimeError('invalid BPF length')
            program = list(struct.iter_unpack('HBBI', data))
            if (not any(code == 0x15 and k == 0xc000003e for code, _, _, k in program) or
                    not any(code == 0x35 and k == 0x40000000 for code, _, _, k in program) or
                    not any(code == 0x06 and k == 0x80000000 for code, _, _, k in program)):
                raise RuntimeError('generated BPF lacks arch/x32 kill guard')
            fcntl.fcntl(fd, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW |
                        fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL)
            os.lseek(fd, 0, os.SEEK_SET)
            return fd, {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
                        'denied_syscalls': list(DENIED_SYSCALLS)}
        except BaseException:
            os.close(fd)
            raise
    finally:
        library.seccomp_release(context)


def _parse_request(argv, *, allow_existing_marker=False):
    if '--' not in argv:
        raise ValueError('missing tool argv separator')
    separator = argv.index('--')
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--stage', required=True)
    parser.add_argument('--job-root', required=True)
    parser.add_argument('--setup-marker', required=True)
    parser.add_argument('--scratch-bytes', required=True, type=int)
    parser.add_argument('--inode-limit', required=True, type=int)
    parser.add_argument('--metadata-ceiling', required=True, type=int)
    parser.add_argument('--input', nargs=4, action='append', default=[])
    parser.add_argument('--writable-proof', nargs=5)
    args = parser.parse_args(argv[:separator])
    args.tool_argv = argv[separator + 1:]
    args.inputs = [ReadOnlyInput(Path(src), Path(dst), int(size), sha)
                   for src, dst, size, sha in args.input]
    args.writable_proof = (WritableProof(Path(args.writable_proof[0]),
        Path(args.writable_proof[1]), *map(int, args.writable_proof[2:]))
        if args.writable_proof is not None else None)
    _validate(args.stage, args.tool_argv, args.inputs, args.setup_marker,
              args.job_root, args.scratch_bytes, args.inode_limit,
              args.metadata_ceiling, writable_proof=args.writable_proof,
              allow_existing_marker=allow_existing_marker)
    return args


def parse_stage_argv(argv, *, allow_existing_marker=False):
    """Validate a complete launcher argv; permit an existing marker only for audit."""
    if (not isinstance(argv, (list, tuple)) or len(argv) < 4 or
            list(argv[:3]) != [PYTHON, str(HERE), 'run']):
        raise ValueError('not an exact proof scratch launcher argv')
    return _parse_request(argv[3:], allow_existing_marker=allow_existing_marker)


def _syscall(number, *args):
    libc = ctypes.CDLL(None, use_errno=True)
    libc.syscall.restype = ctypes.c_long
    result = libc.syscall(number, *args)
    if result < 0:
        value = ctypes.get_errno()
        raise OSError(value, os.strerror(value))
    return result


class _LandlockRuleset(ctypes.Structure):
    _fields_ = [('fs', ctypes.c_uint64), ('net', ctypes.c_uint64),
                ('scope', ctypes.c_uint64)]


class _LandlockPathRule(ctypes.Structure):
    _fields_ = [('allowed', ctypes.c_uint64), ('parent_fd', ctypes.c_int32)]


def _install_landlock(proof_path=None):
    if _syscall(444, ctypes.c_void_p(), 0, 1) != 6:
        raise RuntimeError('Landlock ABI changed after preflight')
    handled = sum(1 << bit for bit in (1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15))
    allowed = sum(1 << bit for bit in (1, 4, 5, 7, 8, 13, 14))
    ruleset = _LandlockRuleset(handled, 3, 3)
    ruleset_fd = _syscall(444, ctypes.byref(ruleset), ctypes.sizeof(ruleset), 0)
    scratch_fd = os.open('/tmp', os.O_PATH | os.O_CLOEXEC)
    proof_fd = None
    try:
        rule = _LandlockPathRule(allowed, scratch_fd)
        _syscall(445, ruleset_fd, 1, ctypes.byref(rule), 0)
        if proof_path is not None:
            proof_fd = os.open(proof_path, os.O_PATH | os.O_NOFOLLOW | os.O_CLOEXEC)
            proof_rule = _LandlockPathRule((1 << 1) | (1 << 14), proof_fd)
            _syscall(445, ruleset_fd, 1, ctypes.byref(proof_rule), 0)
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.prctl(38, 1, 0, 0, 0) != 0:
            value = ctypes.get_errno()
            raise OSError(value, os.strerror(value))
        _syscall(446, ruleset_fd, 0)
    finally:
        os.close(scratch_fd)
        if proof_fd is not None:
            os.close(proof_fd)
        os.close(ruleset_fd)
    return {'abi': 6, 'handled_fs': handled, 'allowed_fs': allowed,
            'handled_net': 3, 'scope': 3,
            'proof_rule': str(proof_path) if proof_path is not None else None,
            'proof_allowed_fs': ((1 << 1) | (1 << 14)) if proof_path is not None else None}


def _status_fields():
    fields = {}
    for line in Path('/proc/self/status').read_text().splitlines():
        if ':' in line:
            name, value = line.split(':', 1)
            fields[name] = value.strip()
    if (fields.get('CapEff') != '0000000000000000' or
            fields.get('NoNewPrivs') != '1' or fields.get('Seccomp') != '2'):
        raise RuntimeError('capability/no-new-privileges/seccomp guard absent')
    if Path('/proc/self/cgroup').read_text().strip() != '0::/':
        raise RuntimeError('private cgroup namespace absent')
    return {name: fields[name] for name in ('CapEff', 'NoNewPrivs', 'Seccomp')}


def _mount_evidence(path, expected_bytes, expected_inodes):
    path = Path(path)
    statfs = os.statvfs(path)
    if statfs.f_blocks * statfs.f_frsize != expected_bytes:
        raise RuntimeError('scratch block quota differs from requested cap')
    if statfs.f_files != expected_inodes:
        raise RuntimeError('scratch inode quota differs from requested cap')
    mountpoint = str(path).replace(' ', '\\040')
    matches = [line for line in Path('/proc/self/mountinfo').read_text().splitlines()
               if line.split(' - ', 1)[0].split()[4] == mountpoint]
    if len(matches) != 1 or not matches[0].split(' - ', 1)[1].startswith('tmpfs '):
        raise RuntimeError('scratch is not a dedicated tmpfs mount')
    return {'bytes': statfs.f_blocks * statfs.f_frsize,
            'inodes': statfs.f_files, 'mountinfo': matches[0]}


def _fifo_identity(path, expected=None):
    info = os.lstat(path)
    identity = {'device': info.st_dev, 'inode': info.st_ino, 'uid': info.st_uid,
                'mode': stat.S_IMODE(info.st_mode)}
    if (not stat.S_ISFIFO(info.st_mode) or info.st_uid != os.getuid() or
            identity['mode'] != 0o600 or
            (expected is not None and identity != expected)):
        raise RuntimeError(f'FIFO identity changed: {path}')
    return identity


def _attest_exec(argv):
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--stage', required=True)
    parser.add_argument('--nonce', required=True)
    parser.add_argument('--scratch-bytes', type=int, required=True)
    parser.add_argument('--inode-limit', type=int, required=True)
    parser.add_argument('--attest-fifo', required=True)
    parser.add_argument('--ack-fifo', required=True)
    parser.add_argument('--attest-device', type=int, required=True)
    parser.add_argument('--attest-inode', type=int, required=True)
    parser.add_argument('--ack-device', type=int, required=True)
    parser.add_argument('--ack-inode', type=int, required=True)
    parser.add_argument('--proof-device', type=int)
    parser.add_argument('--proof-inode', type=int)
    parser.add_argument('--proof-limit', type=int)
    if '--' not in argv:
        raise ValueError('missing exact tool argv')
    separator = argv.index('--')
    args = parser.parse_args(argv[:separator])
    tool_argv = argv[separator + 1:]
    if not tool_argv or not Path(tool_argv[0]).is_absolute():
        raise ValueError('invalid exact tool argv')
    for path, device, inode in ((args.attest_fifo, args.attest_device, args.attest_inode),
                                (args.ack_fifo, args.ack_device, args.ack_inode)):
        if Path(path).parent != Path('/tmp'):
            raise RuntimeError('attestation FIFO outside private scratch')
        info = _fifo_identity(path)
        if info['device'] != device or info['inode'] != inode:
            raise RuntimeError('attestation FIFO inode mismatch')
    proof = None
    if any(value is not None for value in
           (args.proof_device, args.proof_inode, args.proof_limit)):
        if any(value is None for value in
               (args.proof_device, args.proof_inode, args.proof_limit)):
            raise RuntimeError('incomplete writable proof attestation')
        proof_path = PROOF_DESTINATION
        info = os.stat(proof_path, follow_symlinks=False)
        if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or
                stat.S_IMODE(info.st_mode) != 0o600 or info.st_nlink != 1 or
                (info.st_dev, info.st_ino) != (args.proof_device, args.proof_inode) or
                info.st_size != 0 or not 0 < args.proof_limit <= RAW_AND_PROOF_BYTES):
            raise RuntimeError('writable proof bind inode mismatch')
        mountpoint = str(proof_path)
        mounts = [line for line in Path('/proc/self/mountinfo').read_text().splitlines()
                  if line.split(' - ', 1)[0].split()[4] == mountpoint]
        if len(mounts) != 1:
            raise RuntimeError('writable proof is not an exact bind mount')
        parent = proof_path.parent
        parent_stat = os.statvfs(parent)
        parent_mounts = [line for line in Path('/proc/self/mountinfo').read_text().splitlines()
                         if line.split(' - ', 1)[0].split()[4] == str(parent)]
        if (parent_stat.f_blocks * parent_stat.f_frsize != PROOF_MOUNT_BYTES or
                len(parent_mounts) != 1 or
                not parent_mounts[0].split(' - ', 1)[1].startswith('tmpfs ')):
            raise RuntimeError('proof bind parent is not a one-page private tmpfs')
        proof = {'path': mountpoint, 'device': info.st_dev, 'inode': info.st_ino,
                 'limit': args.proof_limit, 'mountinfo': mounts[0],
                 'parent_mountinfo': parent_mounts[0],
                 'parent_bytes': PROOF_MOUNT_BYTES}
    landlock = _install_landlock(PROOF_DESTINATION if proof is not None else None)
    status = _status_fields()
    scratch = _mount_evidence('/tmp', args.scratch_bytes, args.inode_limit)
    report = {'stage': args.stage, 'nonce': args.nonce, 'landlock': landlock,
              'status': status, 'scratch': scratch, 'proof': proof, 'pid': os.getpid()}
    data = (json.dumps(report, sort_keys=True, separators=(',', ':')) + '\n').encode()
    if len(data) > 8192:
        raise RuntimeError('attestation exceeds 8 KiB')
    write_fd = os.open(args.attest_fifo, os.O_WRONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        _write_all(write_fd, data)
    finally:
        os.close(write_fd)
    deadline = time.monotonic() + START_SECONDS
    ack_fd = os.open(args.ack_fifo, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        ack = b''
        while time.monotonic() < deadline:
            chunk = os.read(ack_fd, 256)
            if chunk:
                ack += chunk
                break
            time.sleep(0.01)
        if ack != f'ACK {args.nonce}\n'.encode():
            raise RuntimeError('missing authenticated outer ACK')
    finally:
        os.close(ack_fd)
    os.unlink(args.attest_fifo)
    os.unlink(args.ack_fifo)
    if proof is not None:
        resource.setrlimit(resource.RLIMIT_FSIZE, (proof['limit'], proof['limit']))
    limit = min(resource.getrlimit(resource.RLIMIT_NOFILE)[0], 1_000_000)
    for fd in range(3, limit):
        try:
            os.close(fd)
        except OSError as error:
            if error.errno != errno.EBADF:
                raise
    for fd in range(3, limit):
        try:
            fcntl.fcntl(fd, fcntl.F_GETFD)
        except OSError as error:
            if error.errno == errno.EBADF:
                continue
            raise
        raise RuntimeError('unexpected inherited FD before tool exec')
    os.execve(tool_argv[0], tool_argv, dict(os.environ))


def _read_startup(attest_fd, info_fd, process, nonce):
    streams = {'attest': (attest_fd, bytearray()), 'info': (info_fd, bytearray())}
    poller = selectors.DefaultSelector()
    attest_eof = False
    try:
        for name, (fd, _) in streams.items():
            os.set_blocking(fd, False)
            poller.register(fd, selectors.EVENT_READ, name)
        deadline = time.monotonic() + START_SECONDS
        while time.monotonic() < deadline:
            attest_bytes = streams['attest'][1]
            if attest_eof and (attest_bytes.count(b'\n') != 1 or
                               not attest_bytes.endswith(b'\n')):
                raise RuntimeError('malformed attestation framing')
            attestation_complete = attest_eof and attest_bytes.count(b'\n') == 1
            try:
                info_value = json.loads(bytes(streams['info'][1]))
            except (ValueError, UnicodeDecodeError):
                info_value = None
            if attestation_complete and isinstance(info_value, dict):
                break
            if process.poll() is not None and not poller.get_map():
                break
            for key, _ in poller.select(min(0.05, max(0, deadline - time.monotonic()))):
                name = key.data
                fd, buffer = streams[name]
                chunk = os.read(fd, 8192)
                if not chunk:
                    if name != 'attest' or buffer:
                        poller.unregister(fd)
                        if name == 'attest':
                            attest_eof = True
                    continue
                buffer.extend(chunk)
                if len(buffer) > 8192:
                    raise RuntimeError(f'{name} startup record too large')
        if not attestation_complete or not isinstance(info_value, dict):
            raise RuntimeError('sandbox attestation/info startup timeout')
        attest = json.loads(bytes(streams['attest'][1]).split(b'\n', 1)[0])
        info = info_value
        if attest.get('nonce') != nonce:
            raise RuntimeError('attestation nonce mismatch')
        return attest, info
    finally:
        poller.close()


def _send_ack(ack_path, nonce, expected, process):
    deadline = time.monotonic() + START_SECONDS
    while time.monotonic() < deadline:
        _fifo_identity(ack_path, expected)
        try:
            fd = os.open(ack_path, os.O_WRONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
            try:
                opened = os.fstat(fd)
                if (opened.st_dev != expected['device'] or
                        opened.st_ino != expected['inode'] or
                        opened.st_uid != expected['uid'] or
                        stat.S_IMODE(opened.st_mode) != expected['mode'] or
                        not stat.S_ISFIFO(opened.st_mode)):
                    raise RuntimeError('ACK FIFO FD inode mismatch')
                _write_all(fd, f'ACK {nonce}\n'.encode())
                return
            finally:
                os.close(fd)
        except OSError as error:
            if error.errno != errno.ENXIO:
                raise
        if process.poll() is not None:
            raise RuntimeError('sandbox exited before ACK')
        time.sleep(0.01)
    raise RuntimeError('sandbox ACK FIFO timeout')


def _check_child_scope(info, expected_membership):
    child_pid = info.get('child-pid')
    if type(child_pid) is not int or child_pid <= 1:
        raise RuntimeError('bubblewrap omitted host child PID')
    observed = Path(f'/proc/{child_pid}/cgroup').read_text().strip()
    if observed != expected_membership:
        raise RuntimeError('bubblewrap child escaped owned physical cgroup')
    for namespace in ('cgroup', 'ipc', 'mnt', 'net', 'pid', 'uts'):
        if type(info.get(f'{namespace}-namespace')) is not int:
            raise RuntimeError(f'bubblewrap omitted {namespace} namespace identity')
    return child_pid


def _namespaced(args):
    preflight_result = preflight()
    root, marker = _validate(args.stage, args.tool_argv, args.inputs,
                             args.setup_marker, args.job_root, args.scratch_bytes,
                             args.inode_limit, args.metadata_ceiling)
    if marker.exists() or marker.is_symlink():
        raise RuntimeError('setup marker already exists')
    scope = _scope_identity()
    directory = _open_owned_dir(root)
    try:
        claim_name = f'{args.stage}.scratch-claim.json'
        try:
            claim_fd = os.open(claim_name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
        except FileNotFoundError:
            claim_fd = None
        if claim_fd is None:
            scratch_name = f'.axiom-proof-{args.stage}-{secrets.token_hex(12)}'
            os.mkdir(scratch_name, 0o700, dir_fd=directory)
            host_mountpoint = os.stat(scratch_name, dir_fd=directory, follow_symlinks=False)
            mountpoint_claim = {'path': str(root / scratch_name),
                                'device': host_mountpoint.st_dev,
                                'inode': host_mountpoint.st_ino}
        else:
            try:
                claim_info = os.fstat(claim_fd)
                if (not stat.S_ISREG(claim_info.st_mode) or
                        claim_info.st_uid != os.getuid() or
                        claim_info.st_size > MAX_MARKER_BYTES):
                    raise RuntimeError('unsafe scratch claim')
                claim = json.loads(os.read(claim_fd, MAX_MARKER_BYTES + 1))
            finally:
                os.close(claim_fd)
            if (not isinstance(claim, dict) or claim.get('version') != 1 or
                    claim.get('stage') != args.stage or claim.get('job_root') != str(root) or
                    not isinstance(claim.get('host_mountpoint'), dict)):
                raise RuntimeError('scratch claim stage/root mismatch')
            mountpoint_claim = claim['host_mountpoint']
            scratch_name = Path(mountpoint_claim.get('path', '')).name
            if (mountpoint_claim.get('path') != str(root / scratch_name) or
                    not re.fullmatch(rf'\.axiom-proof-{args.stage}-[0-9a-f]{{24}}',
                                     scratch_name) or
                    type(mountpoint_claim.get('device')) is not int or
                    type(mountpoint_claim.get('inode')) is not int):
                raise RuntimeError('scratch claim path/identity mismatch')
            host_mountpoint = os.stat(scratch_name, dir_fd=directory,
                                      follow_symlinks=False)
        if (not stat.S_ISDIR(host_mountpoint.st_mode) or
                host_mountpoint.st_uid != os.getuid() or
                stat.S_IMODE(host_mountpoint.st_mode) != 0o700 or
                host_mountpoint.st_dev != os.fstat(directory).st_dev or
                (host_mountpoint.st_dev, host_mountpoint.st_ino) !=
                (mountpoint_claim['device'], mountpoint_claim['inode'])):
            raise RuntimeError('unsafe scratch host mountpoint')
    finally:
        os.close(directory)
    scratch = root / scratch_name
    mount_done = False
    sources = []
    proof_fd = None
    filter_fd = None
    attest_fd = info_read = info_write = None
    process = None
    try:
        subprocess.run([str(MOUNT), '-t', 'tmpfs', '-o',
                        f'size={args.scratch_bytes},nr_inodes={args.inode_limit},mode=0700',
                        'tmpfs', str(scratch)], check=True, stdout=subprocess.DEVNULL)
        mount_done = True
        mounted = _mount_evidence(scratch, args.scratch_bytes, args.inode_limit)
        nonce = secrets.token_hex(24)
        attest_name = f'.axiom-proof-attest-{nonce}'
        ack_name = f'.axiom-proof-ack-{nonce}'
        attest_path = scratch / attest_name
        ack_path = scratch / ack_name
        os.mkfifo(attest_path, 0o600)
        os.mkfifo(ack_path, 0o600)
        attest_identity = _fifo_identity(attest_path)
        ack_identity = _fifo_identity(ack_path)
        attest_fd = os.open(attest_path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
        if os.fstat(attest_fd).st_ino != attest_identity['inode']:
            raise RuntimeError('attestation reader inode mismatch')
        for item in args.inputs:
            fd, identity = _open_pinned_file(item.source, item.size, item.sha256)
            sources.append((fd, str(item.destination), identity))
        if args.writable_proof is not None:
            if claim_fd is None:
                raise RuntimeError('writable proof requires supervisor-owned scratch claim')
            proof_fd = _open_writable_proof(args.writable_proof)
        fd, identity = _open_pinned_file(HERE)
        sources.append((fd, '/tmp/.proof_scratch_limit.py', identity))
        filter_fd, bpf = _make_seccomp_bpf()
        info_read, info_write = os.pipe2(os.O_CLOEXEC)
        argv = [str(BWRAP), '--unshare-user', '--unshare-pid', '--unshare-net',
                '--unshare-ipc', '--unshare-uts', '--unshare-cgroup',
                '--ro-bind', '/', '/', '--bind', str(scratch), '/tmp',
                '--proc', '/proc', '--dev', '/dev', '--remount-ro', '/proc',
                '--remount-ro', '/dev', '--disable-userns',
                '--assert-userns-disabled', '--cap-drop', 'ALL', '--die-with-parent',
                '--info-fd', str(info_write), '--seccomp', str(filter_fd)]
        if proof_fd is not None:
            argv += ['--size', str(PROOF_MOUNT_BYTES), '--tmpfs', '/var/tmp']
        for fd, destination, _ in sources:
            argv += ['--ro-bind-fd', str(fd), destination]
        if proof_fd is not None:
            argv += ['--bind-fd', str(proof_fd),
                     str(args.writable_proof.destination)]
        argv += ['--', PYTHON, '/tmp/.proof_scratch_limit.py', '_attest_exec',
                 '--stage', args.stage, '--nonce', nonce,
                 '--scratch-bytes', str(args.scratch_bytes),
                 '--inode-limit', str(args.inode_limit),
                 '--attest-fifo', f'/tmp/{attest_name}',
                 '--ack-fifo', f'/tmp/{ack_name}',
                 '--attest-device', str(attest_identity['device']),
                 '--attest-inode', str(attest_identity['inode']),
                 '--ack-device', str(ack_identity['device']),
                 '--ack-inode', str(ack_identity['inode'])]
        if args.writable_proof is not None:
            argv += ['--proof-device', str(args.writable_proof.device),
                     '--proof-inode', str(args.writable_proof.inode),
                     '--proof-limit', str(args.writable_proof.limit)]
        argv += ['--', *args.tool_argv]
        pass_fds = tuple(fd for fd, _, _ in sources) + (filter_fd, info_write) + \
                   ((proof_fd,) if proof_fd is not None else ())
        process = subprocess.Popen(argv, stdin=subprocess.DEVNULL,
                                   close_fds=True, pass_fds=pass_fds)
        os.close(info_write)
        info_write = None
        attest, info = _read_startup(attest_fd, info_read, process, nonce)
        if attest.get('stage') != args.stage or attest.get('landlock', {}).get('abi') != 6:
            raise RuntimeError('sandbox attestation stage/Landlock mismatch')
        if attest.get('status') != {'CapEff': '0000000000000000',
                                    'NoNewPrivs': '1', 'Seccomp': '2'}:
            raise RuntimeError('sandbox guard status mismatch')
        if attest.get('scratch', {}).get('bytes') != mounted['bytes'] or \
                attest.get('scratch', {}).get('inodes') != mounted['inodes']:
            raise RuntimeError('sandbox scratch quota mismatch')
        if args.writable_proof is not None:
            observed = attest.get('proof') or {}
            if any(observed.get(key) != expected for key, expected in
                   (('path', str(args.writable_proof.destination)),
                    ('device', args.writable_proof.device),
                    ('inode', args.writable_proof.inode),
                    ('limit', args.writable_proof.limit))):
                raise RuntimeError('sandbox writable proof attestation mismatch')
        elif attest.get('proof') is not None:
            raise RuntimeError('unexpected writable proof attestation')
        child_pid = _check_child_scope(info, scope['membership'])
        _fifo_identity(attest_path, attest_identity)
        _fifo_identity(ack_path, ack_identity)
        marker_value = {'version': 1, 'stage': args.stage, 'nonce_sha256':
                        hashlib.sha256(nonce.encode()).hexdigest(), 'scope': scope,
                        'bwrap_host_child_pid': child_pid, 'bwrap_info': info,
                        'host_mountpoint': mountpoint_claim,
                        'scratch': {'bytes': args.scratch_bytes, 'inodes': args.inode_limit},
                        'budget': {'raw_and_proof_bytes': RAW_AND_PROOF_BYTES,
                                   'checker_output_bytes': CHECKER_OUTPUT_BYTES,
                                   'metadata_ceiling_bytes': args.metadata_ceiling,
                                   'method_tree_bytes': METHOD_TREE_BYTES},
                        'inputs': [{**identity, 'destination': destination}
                                   for _, destination, identity in sources],
                        'writable_proof': attest.get('proof'),
                        'dependencies': preflight_result['dependencies'],
                        'bpf': bpf, 'attestation': attest}
        _publish_marker(marker, marker_value)
        _send_ack(ack_path, nonce, ack_identity, process)
        result = process.wait()
        for fd, _, identity in sources:
            _check_pinned_fd(fd, identity)
        if proof_fd is not None:
            opened = os.fstat(proof_fd)
            named = os.stat(args.writable_proof.source, follow_symlinks=False)
            if ((opened.st_dev, opened.st_ino) !=
                    (args.writable_proof.device, args.writable_proof.inode) or
                    (named.st_dev, named.st_ino) !=
                    (args.writable_proof.device, args.writable_proof.inode) or
                    named.st_size >= args.writable_proof.limit):
                raise RuntimeError('writable proof source changed after tool')
        if result:
            raise RuntimeError(f'confined {args.stage} exited {result}')
        if attest_path.exists() or ack_path.exists():
            raise RuntimeError('attestation FIFOs remain after tool exec')
        return 0
    finally:
        if process is not None and process.poll() is None:
            process.kill()
            process.wait()
        for fd in (attest_fd, info_read, info_write, filter_fd):
            if fd is not None:
                os.close(fd)
        for fd, _, _ in sources:
            os.close(fd)
        if proof_fd is not None:
            os.close(proof_fd)
        if mount_done:
            subprocess.run([str(UMOUNT), str(scratch)], check=True,
                           stdout=subprocess.DEVNULL)
        os.rmdir(scratch)


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv:
        raise ValueError('missing launcher mode')
    mode, *tail = argv
    if mode == '_attest_exec':
        _attest_exec(tail)
    elif mode in ('run', '_namespaced'):
        args = _parse_request(tail)
        if mode == 'run':
            preflight()
            if Path(args.setup_marker).exists() or Path(args.setup_marker).is_symlink():
                raise RuntimeError('setup marker already exists')
            os.execve(str(UNSHARE), [str(UNSHARE), '--user', '--map-root-user',
                                    '--mount', '--propagation', 'private', '--fork',
                                    PYTHON, str(HERE), '_namespaced', *tail], dict(os.environ))
        return _namespaced(args)
    else:
        raise ValueError('unknown launcher mode')


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Exception as error:
        print(f'proof scratch confinement failed: {type(error).__name__}: {error}',
              file=sys.stderr)
        sys.exit(1)
