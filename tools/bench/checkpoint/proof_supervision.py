#!/usr/bin/env python3
"""Reserve and supervise one bounded proof-tool attempt."""

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import errno
import hashlib
import json
import os
from pathlib import Path
import locations
import re
import secrets
import select
import shutil
import signal
import stat
import subprocess
import sys
import threading
import time

import proof_output_limit
import proof_scratch_limit


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import run


IDENTITY = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")
POLL_SECONDS = 0.02
START_SECONDS = 8
CLEANUP_SECONDS = 3
# The owned scope empties when its last process exits, a moment before the worker is reaped.
EXIT_GRACE_SECONDS = 2
MAX_TREE_ENTRIES = 100_000
OUTPUT_TEMP_NAME = re.compile(rf"{re.escape(proof_output_limit.TEMP_PREFIX)}"
                              rf"[0-9a-f]{{{2 * proof_output_limit.TEMP_NONCE_BYTES}}}\.tmp\Z")
BENCH_VERSION = "3.27"
PIDFD_SIGNAL_PROCESS_GROUP = 1 << 2
METADATA_CEILING_BYTES = 64 * 1024**2
METADATA_FILE_BYTES = 64 * 1024
PRODUCER_RAW_PROOF_BYTES = 4 * 1024**3
CHECKER_OUTPUT_BYTES = 64 * 1024**2
PROOF_STAGE_BASE_BYTES = (PRODUCER_RAW_PROOF_BYTES + CHECKER_OUTPUT_BYTES +
                          METADATA_CEILING_BYTES)
WORKER_DIAGNOSTIC_BYTES = METADATA_FILE_BYTES
PROOF_PACKET_ENV = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
HANDLED_SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGQUIT)
METADATA_SUFFIXES = frozenset(("request", "scope", "tool", "worker-result", "record",
                              "output-result", "worker-stdout", "worker-stderr"))
MAX_PROOF_STAGES = 3
RESERVED_METADATA_FILES = 2 + MAX_PROOF_STAGES * (len(METADATA_SUFFIXES) + 3)
MAX_LOCAL_ORIGINAL_BYTES = METADATA_CEILING_BYTES - RESERVED_METADATA_FILES * METADATA_FILE_BYTES


def ledger_root() -> Path:
    return globals().get("LEDGER_ROOT") or locations.required_root("AXIOM_SMT_STATE") / "jobs/.proof-supervision-attempts"


def __getattr__(name: str) -> Path:
    if name == "LEDGER_ROOT":
        return ledger_root()
    raise AttributeError(name)


def now_utc():
    return datetime.now(timezone.utc).isoformat()


def fingerprint(path):
    value = hashlib.sha256()
    path = Path(path)
    directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
    finally:
        os.close(directory)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode) or before.st_uid != os.getuid():
            raise ValueError(f"unowned or nonregular file: {path}")
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
        after = os.fstat(stream.fileno())
        if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) != (
                after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
            raise ValueError(f"file changed while hashing: {path}")
    return {"bytes": after.st_size, "sha256": value.hexdigest(),
            "device": after.st_dev, "inode": after.st_ino}


def digest(path):
    return fingerprint(path)["sha256"]


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def existing_owned_directory(path):
    path = Path(path)
    if not path.is_absolute() or ".." in path.parts:
        raise ValueError(f"unsafe directory path: {path}")
    current = Path("/")
    for component in path.parts[1:]:
        current /= component
        info = current.lstat()
        if stat.S_ISLNK(info.st_mode) or not stat.S_ISDIR(info.st_mode):
            raise ValueError(f"linked or non-directory path: {current}")
    if path.stat().st_uid != os.getuid():
        raise ValueError(f"unowned directory: {path}")
    return path


def child_path(parent, name):
    if (not isinstance(name, str) or name in (".", "..") or "/" in name or "\x00" in name or
            not re.fullmatch(r"[A-Za-z0-9._-]+", name)):
        raise ValueError(f"unsafe identity: {name}")
    return existing_owned_directory(parent) / name


def _metadata_json(path, value):
    data = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    if len(data) > METADATA_FILE_BYTES:
        raise ValueError(f"metadata file ceiling exceeded: {path}")
    return data


def durable_json(path, value, *, exclusive=True):
    parent = existing_owned_directory(path.parent)
    data = _metadata_json(path, value)
    if exclusive:
        parent_fd = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        fd = None
        identity = None
        created = False
        try:
            fd = os.open(path.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                         0o600, dir_fd=parent_fd)
            created = True
            identity = os.fstat(fd)
            view = memoryview(data)
            while view:
                written = os.write(fd, view)
                if written <= 0:
                    raise OSError("metadata short write")
                view = view[written:]
            os.fsync(fd)
            closing_fd = fd
            fd = None
            os.close(closing_fd)
            os.fsync(parent_fd)
            return identity.st_dev, identity.st_ino
        except BaseException as original:
            if fd is not None:
                try:
                    os.close(fd)
                except OSError as close_error:
                    raise RuntimeError(f"exclusive metadata close unverified: {path}") from close_error
            if identity is None:
                if created:
                    raise RuntimeError(f"exclusive metadata inode unknown: {path}") from original
                raise
            try:
                current = os.stat(path.name, dir_fd=parent_fd,
                                  follow_symlinks=False)
            except FileNotFoundError:
                current = None
            if current is not None:
                if (current.st_dev, current.st_ino) != (identity.st_dev, identity.st_ino):
                    raise RuntimeError(f"exclusive metadata inode changed: {path}") from original
                try:
                    os.unlink(path.name, dir_fd=parent_fd)
                    os.fsync(parent_fd)
                except BaseException as rollback:
                    raise RuntimeError(f"exclusive metadata rollback unverified: {path}") from rollback
            raise
        finally:
            os.close(parent_fd)
    else:
        temporary = path.with_name(path.name + ".tmp")
        with temporary.open("xb") as output:
            output.write(data)
            output.flush()
            os.fsync(output.fileno())
        temporary.replace(path)
        sync_dir(parent)


def _publish_stage_record(path, record, request_path):
    """Keep a bounded, auditable negative marker if verbose evidence outgrows one file."""
    try:
        identity = durable_json(path, record)
        return record, identity
    except ValueError as exc:
        if not str(exc).startswith("metadata file ceiling exceeded:"):
            raise
    inventory = json.dumps(record["files"], sort_keys=True, separators=(",", ":")).encode()
    negative = {"schema": "proof-supervision-negative/v1",
                "identity": record["identity"], "label": record["label"],
                "root": record["root"],
                "reservation_sha256": record["reservation_sha256"],
                "stage_sha256": record["stage_sha256"],
                "request_sha256": digest(request_path) if request_path.is_file() else None,
                "inventory_sha256": hashlib.sha256(inventory).hexdigest(),
                "inventory_entries": len(record["files"]),
                "final_tree_bytes": record["final_tree_bytes"],
                "cleanup_failed": record["cleanup"]["failed"],
                "worker_started": record["worker_pid"] is not None,
                "failure_category": "record_metadata_ceiling",
                "prior_failure_category": str(record["failure_category"])[:512],
                "outer_signal": record["outer_signal"],
                "finished_at": record["finished_at"]}
    identity = durable_json(path, negative)
    return negative, identity


def _remove_published_record(path, identity):
    parent = existing_owned_directory(path.parent)
    directory = os.open(parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        current = os.stat(path.name, dir_fd=directory, follow_symlinks=False)
        if (current.st_dev, current.st_ino) != identity:
            raise RuntimeError(f"published record inode changed: {path}")
        os.unlink(path.name, dir_fd=directory)
        os.fsync(directory)
    finally:
        os.close(directory)


def _live_scratch_entry(entry, expected_device, expected_inode, scratch_bytes, inode_limit):
    try:
        info = entry.stat(follow_symlinks=False)
    except FileNotFoundError:
        return  # The launcher removed its exact reserved mountpoint after scandir.
    if (not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or
            stat.S_IMODE(info.st_mode) != 0o700):
        raise ValueError(f"unsafe scratch mountpoint: {entry.path}")
    if (info.st_dev, info.st_ino) == (expected_device, expected_inode):
        return
    try:
        proof_scratch_limit._mount_evidence(entry.path, scratch_bytes, inode_limit)
    except (OSError, RuntimeError) as exc:
        # Unmount can finish between the first stat and mountinfo inspection.
        try:
            current = os.stat(entry.path, follow_symlinks=False)
        except FileNotFoundError:
            return
        if (stat.S_ISDIR(current.st_mode) and current.st_uid == os.getuid() and
                stat.S_IMODE(current.st_mode) == 0o700 and
                (current.st_dev, current.st_ino) == (expected_device, expected_inode)):
            return
        raise ValueError(f"scratch mountpoint changed: {entry.path}") from exc


def secure_tree(root, *, exclude=(), directories=None, transient_scratch=None,
                transient_output_marker=False):
    root = existing_owned_directory(root)
    scratch_path = None
    if transient_scratch is not None:
        if (not isinstance(transient_scratch, tuple) or len(transient_scratch) != 3):
            raise ValueError("invalid live scratch observation")
        claim, scratch_bytes, inode_limit = transient_scratch
        stage = claim.get("stage") if isinstance(claim, dict) else None
        if (stage not in {"producer", "gate", "checker"} or
                type(scratch_bytes) is not int or scratch_bytes <= 0 or
                type(inode_limit) is not int or inode_limit <= 0):
            raise ValueError("invalid live scratch observation")
        name, scratch_device, scratch_inode = _scratch_mountpoint_identity(root, stage, claim)
        scratch_path = str(root / name)
    stack = [root]
    files = {}
    count = 0
    while stack:
        directory = stack.pop()
        with os.scandir(directory) as entries:
            for entry in entries:
                count += 1
                if count > MAX_TREE_ENTRIES:
                    raise ValueError("tree entry cap exceeded")
                if entry.path == scratch_path:
                    _live_scratch_entry(entry, scratch_device, scratch_inode,
                                        scratch_bytes, inode_limit)
                    continue
                if (transient_output_marker and directory == root and
                        OUTPUT_TEMP_NAME.fullmatch(entry.name)):
                    try:
                        info = entry.stat(follow_symlinks=False)
                    except FileNotFoundError:
                        continue  # Atomic publication renamed the exact temporary file.
                    if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or
                            stat.S_IMODE(info.st_mode) != 0o600 or info.st_nlink != 1 or
                            info.st_size > METADATA_FILE_BYTES):
                        raise ValueError(f"unsafe counted output temporary file: {entry.path}")
                    files[entry.name] = info.st_size
                    continue
                info = entry.stat(follow_symlinks=False)
                if info.st_uid != os.getuid():
                    raise ValueError(f"unowned tree entry: {entry.path}")
                if stat.S_ISDIR(info.st_mode):
                    if directories is not None:
                        directories.add(str(Path(entry.path).relative_to(root)))
                    stack.append(Path(entry.path))
                elif stat.S_ISREG(info.st_mode):
                    relative = str(Path(entry.path).relative_to(root))
                    if relative not in exclude:
                        files[relative] = info.st_size
                else:
                    raise ValueError(f"linked or special tree entry: {entry.path}")
    return files


def _relative_file(root, path):
    path = Path(path)
    if not path.is_absolute() or ".." in path.parts or root not in path.parents:
        raise ValueError(f"file outside owned job tree: {path}")
    relative = path.relative_to(root)
    if not relative.parts or any(part in (".", "..") for part in relative.parts):
        raise ValueError(f"unsafe owned file path: {path}")
    return str(relative)


def _closed_inventory(root, identity, stages, *, local_original=None, proof_path=None,
                      exclude=()):
    root = existing_owned_directory(root)
    if len(stages) > MAX_PROOF_STAGES or set(stages.values()) - {"producer", "gate", "checker"}:
        raise ValueError("invalid proof stage inventory")
    directories = set()
    files = secure_tree(root, exclude=exclude, directories=directories)
    allowed_metadata = set()
    raw_proof = set()
    checker_output = set()
    for label, stage in stages.items():
        allowed_metadata.update(f"{label}.{suffix}" for suffix in METADATA_SUFFIXES)
        allowed_metadata.add(f"{stage}.setup.json")
        allowed_metadata.add(f"{stage}.scratch-claim.json")
        outputs = {f"{label}.stdout", f"{label}.stderr"}
        (raw_proof if stage == "producer" else checker_output).update(outputs)
    original = None if local_original is None else _relative_file(root, local_original)
    proof = None if proof_path is None else _relative_file(root, proof_path)
    if original is not None:
        allowed_metadata.add(original)
    if proof is not None:
        if proof in allowed_metadata or proof in checker_output:
            raise ValueError("proof overlaps metadata or checker output")
        raw_proof.add(proof)
    allowed_directories = {"work"}
    for relative in (original, proof):
        if relative:
            allowed_directories.update(str(Path(*Path(relative).parts[:index]))
                                       for index in range(1, len(Path(relative).parts)))
    if directories - allowed_directories:
        raise ValueError(f"unregistered retained directory: {sorted(directories - allowed_directories)[0]}")
    unknown = set(files) - allowed_metadata - raw_proof - checker_output
    if unknown:
        raise ValueError(f"unregistered retained file: {sorted(unknown)[0]}")
    metadata = {name: size for name, size in files.items() if name in allowed_metadata}
    for name, size in metadata.items():
        ceiling = MAX_LOCAL_ORIGINAL_BYTES if name == original else METADATA_FILE_BYTES
        if size > ceiling:
            raise ValueError(f"metadata file ceiling exceeded: {name}")
    ledger = ledger_root()
    ledger_files = {f"{identity}.json",
                    "root-" + hashlib.sha256(str(root).encode()).hexdigest() + ".json"}
    ledger_files.update(f"{identity}.{label}.json" for label in stages)
    ledger_sizes = {}
    for name in ledger_files:
        path = ledger / name
        if path.is_file():
            size = fingerprint(path)["bytes"]
            if size > METADATA_FILE_BYTES:
                raise ValueError(f"ledger file ceiling exceeded: {name}")
            ledger_sizes[name] = size
    metadata_bytes = sum(metadata.values()) + sum(ledger_sizes.values())
    if metadata_bytes > METADATA_CEILING_BYTES:
        raise ValueError("cumulative metadata ceiling exceeded")
    raw_proof_bytes = sum(files.get(name, 0) for name in raw_proof)
    checker_bytes = sum(files.get(name, 0) for name in checker_output)
    if raw_proof_bytes > PRODUCER_RAW_PROOF_BYTES:
        raise ValueError("producer raw plus proof ceiling exceeded")
    if checker_bytes > CHECKER_OUTPUT_BYTES:
        raise ValueError("checker output ceiling exceeded")
    if sum(files.values()) > Limits().tree_bytes:
        raise ValueError("retained tree ceiling exceeded")
    remaining_slots = RESERVED_METADATA_FILES - len(metadata) - len(ledger_sizes)
    projected_metadata = metadata_bytes + max(0, remaining_slots) * METADATA_FILE_BYTES
    if projected_metadata > METADATA_CEILING_BYTES:
        raise ValueError("metadata future-write reservation exceeded")
    return {"files": files, "metadata": metadata,
            "ledger": ledger_sizes, "metadata_bytes": metadata_bytes,
            "projected_metadata_bytes": projected_metadata,
            "raw_proof_bytes": raw_proof_bytes, "checker_output_bytes": checker_bytes,
            "local_original": original, "proof_path": proof}


def _scratch_mountpoint_identity(root, stage, marker):
    if not isinstance(marker, dict):
        raise ValueError("scratch setup marker is not an object")
    item = marker.get("host_mountpoint")
    if not isinstance(item, dict) or set(item) != {"path", "device", "inode"}:
        raise ValueError("scratch mountpoint identity missing")
    path = item["path"]
    if not isinstance(path, str):
        raise ValueError("invalid scratch mountpoint path")
    name = Path(path).name
    if (path != str(root / name) or
            not re.fullmatch(rf"\.axiom-proof-{re.escape(stage)}-[0-9a-f]{{24}}", name) or
            type(item["device"]) is not int or item["device"] <= 0 or
            type(item["inode"]) is not int or item["inode"] <= 0):
        raise ValueError("invalid scratch mountpoint identity")
    return name, item["device"], item["inode"]


def _reserve_scratch_mountpoint(root, identity, label, stage, stage_sha256):
    root = existing_owned_directory(root)
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    mountpoint = None
    created = False
    try:
        name = f".axiom-proof-{stage}-{secrets.token_hex(12)}"
        os.mkdir(name, 0o700, dir_fd=directory)
        created = True
        info = os.stat(name, dir_fd=directory, follow_symlinks=False)
        mountpoint = {"path": str(root / name),
                      "device": info.st_dev, "inode": info.st_ino}
        if (not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or
                stat.S_IMODE(info.st_mode) != 0o700 or
                info.st_dev != os.fstat(directory).st_dev):
            raise ValueError("unsafe reserved scratch mountpoint")
        claim = {"version": 1, "identity": identity, "label": label,
                 "stage": stage, "job_root": str(root), "stage_sha256": stage_sha256,
                 "host_mountpoint": mountpoint}
        proof_scratch_limit._publish_marker(root / f"{stage}.scratch-claim.json", claim)
        return claim
    except BaseException:
        if created and mountpoint is None:
            try:
                info = os.stat(name, dir_fd=directory, follow_symlinks=False)
                mountpoint = {"path": str(root / name),
                              "device": info.st_dev, "inode": info.st_ino}
            except OSError:
                pass
        if mountpoint is not None:
            _remove_empty_scratch_mountpoint(root, stage,
                                             {"host_mountpoint": mountpoint})
        raise
    finally:
        os.close(directory)


def _read_scratch_claim(root, stage, identity=None, label=None, stage_sha256=None):
    path = root / f"{stage}.scratch-claim.json"
    fingerprint(path)
    claim = locations.resolve_paths(json.loads(path.read_text()))
    if (not isinstance(claim, dict) or
            set(claim) != {"version", "identity", "label", "stage", "job_root",
                           "stage_sha256", "host_mountpoint"} or
            claim["version"] != 1 or claim["stage"] != stage or
            claim["job_root"] != str(root) or
            (identity is not None and claim["identity"] != identity) or
            (label is not None and claim["label"] != label) or
            (stage_sha256 is not None and claim["stage_sha256"] != stage_sha256)):
        raise ValueError("scratch claim contradicts stage reservation")
    _scratch_mountpoint_identity(root, stage, claim)
    return claim


def _remove_empty_scratch_mountpoint(root, stage, marker):
    root = existing_owned_directory(root)
    name, expected_device, expected_inode = _scratch_mountpoint_identity(root, stage, marker)
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        parent = os.fstat(directory)
        pattern = re.compile(rf"\.axiom-proof-{re.escape(stage)}-[0-9a-f]{{24}}\Z")
        names = [name for name in os.listdir(directory) if pattern.fullmatch(name)]
        if not names:
            return
        if names != [name]:
            raise ValueError("scratch mountpoint set differs from setup marker")
        before = os.stat(name, dir_fd=directory, follow_symlinks=False)
        if (not stat.S_ISDIR(before.st_mode) or before.st_uid != os.getuid() or
                stat.S_IMODE(before.st_mode) != 0o700 or before.st_dev != parent.st_dev or
                (before.st_dev, before.st_ino) != (expected_device, expected_inode)):
            raise ValueError("unsafe scratch mountpoint")
        child = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                        dir_fd=directory)
        try:
            opened = os.fstat(child)
            if ((opened.st_dev, opened.st_ino) != (before.st_dev, before.st_ino) or
                    os.listdir(child)):
                raise ValueError("scratch mountpoint changed or is nonempty")
            mountpoint = str(root / name)
            for source, escaped in (("\\", "\\134"), (" ", "\\040"),
                                    ("\t", "\\011"), ("\n", "\\012")):
                mountpoint = mountpoint.replace(source, escaped)
            for line in Path("/proc/self/mountinfo").read_text().splitlines():
                if line.split(" - ", 1)[0].split()[4] == mountpoint:
                    raise ValueError("scratch mountpoint is mounted")
            current = os.stat(name, dir_fd=directory, follow_symlinks=False)
            if ((current.st_dev, current.st_ino, current.st_uid, current.st_mode) !=
                    (before.st_dev, before.st_ino, before.st_uid, before.st_mode)):
                raise ValueError("scratch mountpoint changed")
            quarantine_name = f".axiom-proof-quarantine-{secrets.token_hex(12)}"
            os.mkdir(quarantine_name, 0o700, dir_fd=directory)
            quarantine = os.open(quarantine_name,
                                 os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                                 dir_fd=directory)
            try:
                os.rename(name, "candidate", src_dir_fd=directory,
                          dst_dir_fd=quarantine)
                moved = os.stat("candidate", dir_fd=quarantine, follow_symlinks=False)
                if ((moved.st_dev, moved.st_ino, moved.st_uid, moved.st_mode) !=
                        (before.st_dev, before.st_ino, before.st_uid, before.st_mode) or
                        os.listdir(child)):
                    raise ValueError("scratch mountpoint changed during quarantine")
                os.rmdir("candidate", dir_fd=quarantine)
                os.fsync(quarantine)
            finally:
                os.close(quarantine)
            os.rmdir(quarantine_name, dir_fd=directory)
            os.fsync(directory)
        finally:
            os.close(child)
    finally:
        os.close(directory)


@dataclass(frozen=True)
class Limits:
    physical_cores: tuple[int, ...] = (0, 1, 2, 3)
    wall_seconds: int = 1200
    cpu_seconds: int = 4800
    memory_bytes: int = 30_000_000_000
    output_ceiling_bytes: int = 4 * 1024**3
    tree_bytes: int = 5 * 1024**3
    total_seconds: int = 2500

    def validate(self):
        if (not 1 <= len(self.physical_cores) <= 4 or
                len(set(self.physical_cores)) != len(self.physical_cores) or
                any(type(core) is not int or core < 0 for core in self.physical_cores)):
            raise ValueError("physical cores must be one to four distinct nonnegative IDs")
        for name in ("wall_seconds", "cpu_seconds", "memory_bytes", "output_ceiling_bytes",
                     "tree_bytes", "total_seconds"):
            if type(getattr(self, name)) is not int or getattr(self, name) <= 0:
                raise ValueError(f"invalid {name}")
            ceiling = 3100 if name == "total_seconds" else getattr(Limits(), name)
            if getattr(self, name) > ceiling:
                raise ValueError(f"{name} exceeds approved ceiling")
        if self.tree_bytes < PROOF_STAGE_BASE_BYTES + os.sysconf("SC_PAGE_SIZE"):
            raise ValueError("tree cap cannot contain proof-stage reservations")
        if self.total_seconds <= self.wall_seconds + CLEANUP_SECONDS:
            raise ValueError("total deadline lacks cleanup room")


def preflight(job_root, limits=Limits()):
    limits.validate()
    root = Path(job_root)
    if (not root.is_absolute() or ".." in root.parts or root.name in ("", ".", "..") or
            os.path.lexists(root)):
        raise ValueError("job root must be an unused absolute path")
    parent = existing_owned_directory(root.parent)
    if shutil.disk_usage(parent).free < limits.tree_bytes:
        raise RuntimeError("insufficient disk headroom for retained tree")
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        raise RuntimeError("pidfd group cleanup unavailable")
    kernel = tuple(int(part) for part in os.uname().release.split(".")[:2])
    if kernel < (6, 9):
        raise RuntimeError("pidfd process-group cleanup unavailable")
    runexec = shutil.which("runexec")
    taskset = shutil.which("taskset")
    if not runexec or not taskset:
        raise RuntimeError("BenchExec runexec or taskset unavailable")
    version = subprocess.run([runexec, "--version"], capture_output=True, text=True,
                             stdin=subprocess.DEVNULL, timeout=3, check=True).stdout.strip()
    import benchexec
    if version != f"runexec {BENCH_VERSION}" or benchexec.__version__ != BENCH_VERSION:
        raise RuntimeError("BenchExec 3.27 runtime required")
    sandbox = proof_scratch_limit.preflight()
    host_env = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR",
        "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
    host = run.cgroup_preflight(list(limits.physical_cores), host_env)
    cleanup_probe = _preflight_owned_scope(taskset, limits.physical_cores)
    return {"runexec": runexec, "taskset": taskset, "benchexec": version,
            "host": host, "free_bytes": shutil.disk_usage(parent).free,
            "limits": limits.__dict__, "affinity_enforcement": host["affinity"],
            "cleanup_probe": cleanup_probe, "sandbox": sandbox,
            "metadata_ceiling_bytes": METADATA_CEILING_BYTES}


def _preflight_owned_scope(taskset, cores):
    process = subprocess.Popen([taskset, "--cpu-list", ",".join(map(str, cores)),
                                sys.executable, str(Path(__file__).resolve()), "_probe"],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    pidfd = None
    scope = None
    try:
        pidfd = os.pidfd_open(process.pid)
        ready, _, _ = select.select([process.stdout], [], [], START_SECONDS)
        if not ready:
            raise RuntimeError("BenchExec owned-scope probe deadline")
        marker = json.loads(process.stdout.readline())
        live = _proc_identity(process.pid)
        membership = Path(f"/proc/{process.pid}/cgroup").read_text()
        scope = run.scope_from_membership(membership)
        if (live is None or marker["identity"] != live or marker["membership"] != membership or
                marker["scope"] != str(scope) or marker["affinity"] != list(cores) or
                not {"cpu", "memory"} <= set(marker["controllers"])):
            raise RuntimeError("BenchExec owned-scope probe mismatch")
        cleanup = _stop_owned(process, pidfd, scope)
        if cleanup["failed"]:
            raise RuntimeError(f"BenchExec owned-scope cleanup unavailable: {cleanup}")
        return {"scope": str(scope), "cleanup": cleanup,
                "controllers": marker["controllers"], "affinity": marker["affinity"]}
    finally:
        if process.poll() is None:
            if pidfd is not None:
                _stop_owned(process, pidfd, scope)
            else:
                process.stdin.close()
                try:
                    process.wait(timeout=CLEANUP_SECONDS)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=CLEANUP_SECONDS)
        if pidfd is not None:
            os.close(pidfd)
        if not process.stdin.closed:
            process.stdin.close()
        process.stdout.close()
        process.stderr.close()


@dataclass
class Reservation:
    identity: str
    job_root: Path
    ledger_dir: Path
    record_path: Path
    root_claim_path: Path
    record_fingerprint: dict
    root_claim_fingerprint: dict
    created_monotonic: float
    labels: set[str]
    stages: dict[str, str]
    local_original: Path | None = None
    proof_path: Path | None = None
    writable_proof: proof_scratch_limit.WritableProof | None = None


def reserve(identity, job_root, limits=Limits()):
    if not isinstance(identity, str) or not IDENTITY.fullmatch(identity):
        raise ValueError("unsafe attempt identity")
    root = child_path(Path(job_root).parent, Path(job_root).name)
    if os.path.lexists(root):
        raise RuntimeError("job root already exists")
    preflight(root, limits)
    ledger = child_path(ledger_root().parent, ledger_root().name)
    try:
        ledger.mkdir(mode=0o700)
        sync_dir(ledger.parent)
    except FileExistsError:
        existing_owned_directory(ledger)
    record = child_path(ledger, identity + ".json")
    root_claim = child_path(ledger, "root-" + hashlib.sha256(str(root).encode()).hexdigest() + ".json")
    created = time.monotonic()
    try:
        durable_json(record, {"identity": identity, "job_root": str(root),
                              "created_at": now_utc(), "created_monotonic": created,
                              "limits": limits.__dict__, "supervisor_sha256": digest(__file__),
                              "root_claim": str(root_claim)})
    except FileExistsError as exc:
        raise RuntimeError(f"spent attempt identity: {identity}") from exc
    try:
        durable_json(root_claim, {"identity": identity, "job_root": str(root),
                                  "reservation_sha256": digest(record)})
    except FileExistsError as exc:
        raise RuntimeError(f"spent job root: {root}") from exc
    return Reservation(identity, root, ledger, record, root_claim,
                       fingerprint(record), fingerprint(root_claim), created, set(), {})


def stage_original(reservation, source, destination, expected_bytes, expected_sha256):
    root = existing_owned_directory(reservation.job_root)
    if reservation.local_original is not None or reservation.labels:
        raise RuntimeError("local original already staged or tool already reserved")
    destination = Path(destination)
    _relative_file(root, destination)
    if destination.parent != root / "work" and destination != root / "original.smt2":
        raise ValueError("local original must be in owned work or root/original.smt2")
    existing_owned_directory(destination.parent)
    if (type(expected_bytes) is not int or not 0 <= expected_bytes <= MAX_LOCAL_ORIGINAL_BYTES or
            not re.fullmatch(r"[0-9a-f]{64}", expected_sha256)):
        raise ValueError("local original exceeds fixed metadata allowance")
    _closed_inventory(root, reservation.identity, {})
    source = Path(source)
    source_dir = os.open(source.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    destination_dir = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        source_fd = os.open(source.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=source_dir)
        try:
            before = os.fstat(source_fd)
            if (not stat.S_ISREG(before.st_mode) or before.st_size != expected_bytes or
                    before.st_uid != os.getuid()):
                raise ValueError("original source identity or size mismatch")
            dest_fd = os.open(destination.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                              0o600, dir_fd=destination_dir)
            written = 0
            sha = hashlib.sha256()
            try:
                while True:
                    block = os.read(source_fd, min(1024 * 1024, expected_bytes - written + 1))
                    if not block:
                        break
                    written += len(block)
                    if written > expected_bytes:
                        raise ValueError("original grew during staging")
                    sha.update(block)
                    view = memoryview(block)
                    while view:
                        count = os.write(dest_fd, view)
                        if count <= 0:
                            raise OSError("original staging short write")
                        view = view[count:]
                os.fsync(dest_fd)
            finally:
                os.close(dest_fd)
            after = os.fstat(source_fd)
            named = os.stat(source.name, dir_fd=source_dir, follow_symlinks=False)
            if (written != expected_bytes or sha.hexdigest() != expected_sha256 or
                    (before.st_dev, before.st_ino, before.st_mtime_ns, before.st_ctime_ns) !=
                    (after.st_dev, after.st_ino, after.st_mtime_ns, after.st_ctime_ns) or
                    (after.st_dev, after.st_ino) != (named.st_dev, named.st_ino)):
                raise ValueError("original changed or hash differs during staging")
        finally:
            os.close(source_fd)
        os.fsync(destination_dir)
    finally:
        os.close(source_dir)
        os.close(destination_dir)
    reservation.local_original = destination
    _closed_inventory(root, reservation.identity, {}, local_original=destination)
    return fingerprint(destination)


def declare_proof(reservation, path):
    root = existing_owned_directory(reservation.job_root)
    if reservation.proof_path is not None:
        raise RuntimeError("proof already declared")
    relative = _relative_file(root, path)
    if relative in {f"{label}.{suffix}" for label in reservation.labels
                    for suffix in METADATA_SUFFIXES | {"stdout", "stderr"}}:
        raise ValueError("proof path overlaps a stage artifact")
    room = proof_room(reservation, audit_current=False)
    evidence = fingerprint(path)
    if evidence["bytes"] > room:
        raise ValueError("proof exceeds remaining raw-plus-proof allowance")
    _closed_inventory(root, reservation.identity, reservation.stages,
                      local_original=reservation.local_original, proof_path=path)
    reservation.proof_path = Path(path)
    return evidence


def predeclare_writable_proof(reservation, limit):
    """Reserve one producer file before constructing the exact launcher argv."""
    root = existing_owned_directory(reservation.job_root)
    if reservation.proof_path is not None or reservation.labels:
        raise RuntimeError("proof already declared or tool already reserved")
    if type(limit) is not int or not 0 < limit <= PRODUCER_RAW_PROOF_BYTES:
        raise ValueError("invalid writable proof limit")
    _closed_inventory(root, reservation.identity, {},
                      local_original=reservation.local_original)
    path = root / "producer.proof"
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fd = os.open(path.name, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                     0o600, dir_fd=directory)
        try:
            info = os.fstat(fd)
            if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or
                    stat.S_IMODE(info.st_mode) != 0o600 or info.st_nlink != 1 or
                    info.st_size != 0):
                raise RuntimeError("unsafe reserved proof inode")
            os.fsync(fd)
        finally:
            os.close(fd)
        os.fsync(directory)
    finally:
        os.close(directory)
    binding = proof_scratch_limit.WritableProof(path,
        proof_scratch_limit.PROOF_DESTINATION, info.st_dev, info.st_ino, limit)
    reservation.proof_path = path
    reservation.writable_proof = binding
    _closed_inventory(root, reservation.identity, {},
                      local_original=reservation.local_original, proof_path=path)
    return binding


def _writable_proof_status(binding):
    if binding is None:
        return None
    path = binding.source
    info = path.lstat()
    if (not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or
            stat.S_IMODE(info.st_mode) != 0o600 or info.st_nlink != 1 or
            (info.st_dev, info.st_ino) != (binding.device, binding.inode) or
            info.st_size >= binding.limit):
        raise ValueError("writable proof inode or limit changed")
    return {"path": str(path), "destination": str(binding.destination),
            "device": info.st_dev, "inode": info.st_ino,
            "limit": binding.limit, "bytes": info.st_size}


def proof_room(reservation, *, audit_current=True):
    producers = [label for label, stage in reservation.stages.items() if stage == "producer"]
    if len(producers) != 1:
        raise ValueError("exactly one completed producer required before proof extraction")
    label = producers[0]
    root = existing_owned_directory(reservation.job_root)
    if audit_current and not audit(root / f"{label}.record", reservation.record_path)["valid"]:
        raise ValueError("producer audit failed before proof extraction")
    record = locations.resolve_paths(json.loads((root / f"{label}.record").read_text()))
    if (record.get("identity") != reservation.identity or
            record.get("proof_stage") != "producer" or
            record.get("failure_category") is not None or
            record.get("counted_output", {}).get("success") is not True):
        raise ValueError("producer failed or changed before proof extraction")
    output = _output_result(root, label, record["output_cap"])
    if output != record["counted_output"] or output["stderr"]["bytes"] != 0:
        raise ValueError("producer raw output is inconsistent or stderr is nonempty")
    raw = output["retained_bytes"]
    if raw > PRODUCER_RAW_PROOF_BYTES:
        raise ValueError("producer raw output exceeds proof allowance")
    return PRODUCER_RAW_PROOF_BYTES - raw


def _written_json(path):
    """A marker's value once its writer has finished it; None while it is absent or its bytes are incomplete."""
    try:
        return locations.resolve_paths(json.loads(path.read_text()))
    except (FileNotFoundError, ValueError):
        return None


def _proc_identity(pid):
    try:
        raw = Path(f"/proc/{pid}/stat").read_text()
        fields = raw[raw.rfind(") ") + 2:].split()
        return {"pid": pid, "parent": int(fields[1]), "pgid": int(fields[2]),
                "session": int(fields[3]), "start_ticks": int(fields[19])}
    except (OSError, ValueError, IndexError):
        return None


def _worker(config_path):
    from benchexec.runexecutor import RunExecutor
    config = locations.resolve_paths(json.loads(Path(config_path).read_text()))
    executor = RunExecutor(use_namespaces=False)
    membership = Path("/proc/self/cgroup").read_text()
    scope = run.scope_from_membership(membership)
    if scope is None or scope != executor.cgroups.path:
        raise RuntimeError("BenchExec worker scope could not be identified")
    identity = _proc_identity(os.getpid())
    durable_json(Path(config["scope_marker"]), {"identity": identity, "membership": membership,
                                                   "scope": str(scope)})
    if sys.stdin.buffer.readline() != b"GO\n":
        raise RuntimeError("launch handshake refused")
    tool_argv = [sys.executable, str(Path(__file__).resolve()), "_tool", config["tool_marker"],
                 config["stdout"], config["stderr"], config["output_result"],
                 str(config["output_cap"]), *config["argv"]]
    result = executor.execute_run(args=tool_argv, output_filename=os.devnull,
        error_filename=os.devnull, write_header=False,
        hardtimelimit=config["cpu_seconds"], walltimelimit=config["wall_seconds"],
        memlimit=config["memory_bytes"], cores=None, workingDir=config["cwd"],
        environments={"keepEnv": {}, "newEnv": config["env"]})
    code = result.get("exitcode")
    durable_json(Path(config["result"]), {"walltime": result.get("walltime"),
        "cputime": result.get("cputime"), "memory": result.get("memory"),
        "terminationreason": result.get("terminationreason"),
        "exit": {"raw": code.raw, "value": code.value, "signal": code.signal} if code is not None else None})


def _probe():
    from benchexec.runexecutor import RunExecutor
    executor = RunExecutor(use_namespaces=False)
    membership = Path("/proc/self/cgroup").read_text()
    scope = run.scope_from_membership(membership)
    if scope is None or scope != executor.cgroups.path:
        raise RuntimeError("BenchExec probe scope unidentified")
    print(json.dumps({"identity": _proc_identity(os.getpid()), "membership": membership,
                      "scope": str(scope), "affinity": sorted(os.sched_getaffinity(0)),
                      "controllers": sorted(executor.cgroups.subsystems)}), flush=True)
    sys.stdin.buffer.read()


def _tool(marker, stdout, stderr, result_path, cap_bytes, argv):
    identity = _proc_identity(os.getpid())
    durable_json(Path(marker), {"identity": identity,
                                "membership": Path("/proc/self/cgroup").read_text(),
                                "affinity": sorted(os.sched_getaffinity(0))})
    with open(os.devnull, "wb") as sink:
        os.dup2(sink.fileno(), sys.stdout.fileno())
        os.dup2(sink.fileno(), sys.stderr.fileno())
    result = proof_output_limit.run(argv, stdout, stderr, result_path, int(cap_bytes))
    return 0 if result["success"] else 2


def _stop_owned(process, pidfd, scope):
    until = time.monotonic() + CLEANUP_SECONDS
    errors = []
    if scope is not None:
        error = run.kill_owned_scope(scope)
        if error:
            errors.append(error)
    else:
        errors.append("owned scope unidentified")
    try:
        signal.pidfd_send_signal(pidfd, signal.SIGKILL, None, PIDFD_SIGNAL_PROCESS_GROUP)
    except ProcessLookupError:
        pass
    except OSError as exc:
        errors.append(f"owned group signal: {exc}")
    try:
        process.wait(timeout=max(0, until - time.monotonic()))
    except subprocess.TimeoutExpired:
        errors.append("worker did not reap")
    state = run.cgroup_state(scope)
    while (state["populated"] is not False or state["pids"]) and time.monotonic() < until:
        time.sleep(min(POLL_SECONDS, max(0, until - time.monotonic())))
        state = run.cgroup_state(scope)
    failed = process.poll() is None or state["populated"] is not False or bool(state["pids"]) or bool(errors)
    return {"state": state, "errors": errors, "failed": failed}


def _observe(scope, job_root, cores, output_paths, output_cap, tree_cap,
             scratch_claim, scratch_bytes, inode_limit):
    files = secure_tree(job_root, transient_scratch=(scratch_claim, scratch_bytes,
                                                     inode_limit),
                        transient_output_marker=True)
    tree = sum(files.values())
    output = sum(files.get(str(path.relative_to(job_root)), 0) for path in output_paths)
    if output > output_cap:
        return "output_cap", files, []
    if tree > tree_cap:
        return "tree_cap", files, []
    state = run.cgroup_state(scope)
    if state["populated"] is not True:
        return "scope_missing", files, []
    samples = []
    for path in scope.rglob("cgroup.threads"):
        try:
            tids = path.read_text().split()
        except OSError as error:
            # A child cgroup being removed reads as absent or as no device.
            if error.errno not in (errno.ENOENT, errno.ENODEV):
                raise
            continue
        for tid_raw in tids:
            tid = int(tid_raw)
            try:
                affinity = sorted(os.sched_getaffinity(tid))
            except ProcessLookupError:
                continue
            samples.append({"tid": tid, "affinity": affinity})
            if affinity != list(cores):
                return "affinity_drift", files, samples
    return None, files, samples


def _stage_request(argv, root):
    request = proof_scratch_limit.parse_stage_argv(argv)
    if (Path(request.job_root) != root or
            Path(request.setup_marker) != root / f"{request.stage}.setup.json" or
            request.metadata_ceiling != METADATA_CEILING_BYTES):
        raise ValueError("scratch dispatch metadata/root mismatch")
    if (request.scratch_bytes + (proof_scratch_limit.PROOF_MOUNT_BYTES
            if request.writable_proof is not None else 0) +
            PRODUCER_RAW_PROOF_BYTES + CHECKER_OUTPUT_BYTES +
            METADATA_CEILING_BYTES > Limits().tree_bytes):
        raise ValueError("scratch dispatch exceeds combined tree ceiling")
    return request


def _output_result(root, label, cap_bytes):
    path = root / f"{label}.output-result"
    marker = locations.resolve_paths(json.loads(path.read_text()))
    if (marker.get("schema") != "proof-output-limit/v1" or
            marker.get("cap_bytes") != cap_bytes or
            type(marker.get("retained_bytes")) is not int or
            marker["retained_bytes"] > cap_bytes or
            marker.get("streams_complete") is not True and marker.get("success") is True):
        raise ValueError("counted output marker contradiction")
    total = 0
    for name in ("stdout", "stderr"):
        actual = fingerprint(root / f"{label}.{name}")
        if marker.get(name) != {"bytes": actual["bytes"], "sha256": actual["sha256"]}:
            raise ValueError(f"counted {name} contradiction")
        total += actual["bytes"]
    if total != marker["retained_bytes"]:
        raise ValueError("counted output total contradiction")
    if marker.get("success") is True:
        if (marker.get("failure_category") is not None or marker.get("child_returncode") != 0 or
                marker.get("interrupt_signal") is not None or
                marker.get("observed_bytes") != total):
            raise ValueError("counted output false success")
    else:
        if not marker.get("failure_category"):
            raise ValueError("counted output missing failure category")
    return marker


def _setup_result(root, request, scope, cores):
    marker = locations.resolve_paths(json.loads((root / f"{request.stage}.setup.json").read_text()))
    if not isinstance(marker, dict):
        raise ValueError("scratch setup marker is not an object")
    if (marker.get("version") != 1 or marker.get("stage") != request.stage or
            marker.get("scratch") != {"bytes": request.scratch_bytes,
                                      "inodes": request.inode_limit} or
            marker.get("budget") != {
                "raw_and_proof_bytes": PRODUCER_RAW_PROOF_BYTES,
                "checker_output_bytes": CHECKER_OUTPUT_BYTES,
                "metadata_ceiling_bytes": METADATA_CEILING_BYTES,
                "method_tree_bytes": Limits().tree_bytes}):
        raise ValueError("scratch setup budget contradiction")
    _scratch_mountpoint_identity(root, request.stage, marker)
    claim = _read_scratch_claim(root, request.stage)
    if marker["host_mountpoint"] != claim["host_mountpoint"]:
        raise ValueError("scratch setup differs from reserved mountpoint")
    observed_scope = marker.get("scope", {})
    if (observed_scope.get("scope") != str(scope) or
            run.scope_from_membership(observed_scope.get("membership", "")) != scope or
            observed_scope.get("affinity") != list(cores) or
            type(observed_scope.get("pid")) is not int or observed_scope["pid"] <= 0 or
            type(observed_scope.get("start_ticks")) is not int or
            observed_scope["start_ticks"] <= 0):
        raise ValueError("scratch outer scope or affinity contradiction")
    attestation = marker.get("attestation", {})
    if (attestation.get("stage") != request.stage or
            attestation.get("landlock", {}).get("abi") != 6 or
            attestation.get("status") != {"CapEff": "0000000000000000",
                                          "NoNewPrivs": "1", "Seccomp": "2"} or
            attestation.get("scratch", {}).get("bytes") != request.scratch_bytes or
            attestation.get("scratch", {}).get("inodes") != request.inode_limit):
        raise ValueError("scratch guard attestation contradiction")
    mounted_proof = marker.get("writable_proof")
    if request.writable_proof is None:
        if (mounted_proof is not None or attestation.get("proof") is not None or
                attestation.get("landlock", {}).get("proof_rule") is not None):
            raise ValueError("unexpected writable proof bind")
    else:
        proof = request.writable_proof
        if (not isinstance(mounted_proof, dict) or
                mounted_proof != attestation.get("proof") or
                mounted_proof.get("path") != str(proof.destination) or
                mounted_proof.get("device") != proof.device or
                mounted_proof.get("inode") != proof.inode or
                mounted_proof.get("limit") != proof.limit or
                mounted_proof.get("parent_bytes") != proof_scratch_limit.PROOF_MOUNT_BYTES or
                not isinstance(mounted_proof.get("mountinfo"), str) or
                str(proof.destination) not in mounted_proof["mountinfo"] or
                not isinstance(mounted_proof.get("parent_mountinfo"), str) or
                attestation.get("landlock", {}).get("proof_rule") != str(proof.destination) or
                attestation.get("landlock", {}).get("proof_allowed_fs") !=
                    ((1 << 1) | (1 << 14))):
            raise ValueError("writable proof bind contradiction")
    namespace = marker.get("bwrap_info", {})
    namespace_keys = ("cgroup-namespace", "ipc-namespace", "mnt-namespace",
                      "net-namespace", "pid-namespace", "uts-namespace")
    if (type(marker.get("bwrap_host_child_pid")) is not int or
            marker["bwrap_host_child_pid"] <= 0 or
            namespace.get("child-pid") != marker["bwrap_host_child_pid"] or
            any(type(namespace.get(key)) is not int or namespace[key] <= 0
                for key in namespace_keys)):
        raise ValueError("scratch namespace identity contradiction")
    if (not isinstance(attestation.get("nonce"), str) or
            hashlib.sha256(attestation["nonce"].encode()).hexdigest() !=
            marker.get("nonce_sha256") or
            type(attestation.get("pid")) is not int or attestation["pid"] <= 0):
        raise ValueError("scratch startup nonce contradiction")
    bpf = marker.get("bpf", {})
    if (type(bpf.get("bytes")) is not int or bpf["bytes"] <= 0 or
            not isinstance(bpf.get("sha256"), str) or
            not re.fullmatch(r"[0-9a-f]{64}", bpf["sha256"]) or
            bpf.get("denied_syscalls") != list(proof_scratch_limit.DENIED_SYSCALLS)):
        raise ValueError("scratch syscall filter contradiction")
    if marker.get("dependencies") != proof_scratch_limit.preflight()["dependencies"]:
        raise ValueError("scratch helper dependency contradiction")
    inputs = marker.get("inputs")
    expected = [(str(item.source), str(item.destination), item.size, item.sha256)
                for item in request.inputs]
    if (not isinstance(inputs, list) or len(inputs) != len(expected) + 1 or
            [(item.get("source"), item.get("destination"), item.get("size"),
              item.get("sha256")) for item in inputs[:-1]] != expected or
            inputs[-1].get("destination") != "/tmp/.proof_scratch_limit.py" or
            inputs[-1].get("sha256") != digest(proof_scratch_limit.__file__)):
        raise ValueError("scratch read-only input contradiction")
    for item in inputs:
        actual = proof_scratch_limit.verify_pinned_input(
            proof_scratch_limit.ReadOnlyInput(Path(item["source"]),
                                              Path(item["destination"]),
                                              item["size"], item["sha256"]))
        if any(actual[key] != item.get(key) for key in
               ("size", "sha256", "device", "inode", "mtime_ns", "ctime_ns")):
            raise ValueError("scratch read-only source changed")
    return marker


class _WorkerDiagnostics:
    def __init__(self, process, stdout_path, stderr_path):
        self.process = process
        self.paths = {"stdout": stdout_path, "stderr": stderr_path}
        self.failure = None
        self.thread = threading.Thread(target=self._drain, daemon=True)
        self.thread.start()

    def _drain(self):
        destinations = {}
        try:
            for name, path in self.paths.items():
                destinations[name] = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                                             os.O_NOFOLLOW, 0o600)
            streams = {"stdout": self.process.stdout, "stderr": self.process.stderr}
            retained = {name: 0 for name in streams}
            while streams:
                ready, _, _ = select.select(list(streams.values()), [], [], POLL_SECONDS)
                for stream in ready:
                    name = next(name for name, current in streams.items() if current is stream)
                    data = os.read(stream.fileno(), 64 * 1024)
                    if not data:
                        stream.close()
                        del streams[name]
                        continue
                    available = max(0, WORKER_DIAGNOSTIC_BYTES - retained[name])
                    part = memoryview(data[:available])
                    while part:
                        part = part[os.write(destinations[name], part):]
                    retained[name] += min(len(data), available)
                    if len(data) > available:
                        self.failure = "worker_diagnostic_cap"
            for fd in destinations.values():
                os.fsync(fd)
            for path in self.paths.values():
                sync_dir(path.parent)
        except BaseException as exc:
            self.failure = f"worker_diagnostic_io:{type(exc).__name__}"
        finally:
            for fd in destinations.values():
                os.close(fd)
            for stream in (self.process.stdout, self.process.stderr):
                if not stream.closed:
                    stream.close()

    def finish(self):
        self.thread.join(timeout=CLEANUP_SECONDS)
        if self.thread.is_alive():
            return "worker_diagnostic_drain_timeout"
        return self.failure


def execute_tool(reservation, label, argv, env, cwd, limits=Limits(), *, output_cap,
                 deadline=None, tool_limits=None):
    if threading.current_thread() is not threading.main_thread():
        raise RuntimeError("execute_tool requires main-thread signal supervision")
    if not IDENTITY.fullmatch(label) or label in reservation.labels:
        raise ValueError("invalid or repeated tool label")
    if not isinstance(argv, list) or not argv or not Path(argv[0]).is_absolute() or any(
            not isinstance(item, str) or "\x00" in item for item in argv):
        raise ValueError("tool argv must contain absolute executable and strings")
    if env != PROOF_PACKET_ENV:
        raise ValueError("tool environment must match the frozen proof packet")
    if type(output_cap) is not int or output_cap <= 0:
        raise ValueError("invalid output cap")
    limits.validate()
    if tool_limits is not None:
        if proof_scratch_limit.parse_stage_argv(argv).stage != "gate":
            raise ValueError("stage-specific limits are reserved for the proof gate")
        if (type(tool_limits) is not dict or set(tool_limits) != {"wall_seconds", "cpu_seconds"} or
                type(tool_limits["wall_seconds"]) is not int or
                type(tool_limits["cpu_seconds"]) is not int or
                not 0 < tool_limits["wall_seconds"] <= limits.wall_seconds or
                not 0 < tool_limits["cpu_seconds"] <= limits.cpu_seconds):
            raise ValueError("invalid proof gate limits")
    stage_wall = tool_limits["wall_seconds"] if tool_limits else limits.wall_seconds
    stage_cpu = tool_limits["cpu_seconds"] if tool_limits else limits.cpu_seconds
    if output_cap > limits.output_ceiling_bytes:
        raise ValueError("output cap exceeds reserved ceiling")
    root = existing_owned_directory(reservation.job_root)
    request = _stage_request(argv, root)
    binding = reservation.writable_proof
    if request.stage == "producer":
        if request.writable_proof != binding:
            raise ValueError("producer writable proof reservation mismatch")
        if binding is not None and output_cap + binding.limit > PRODUCER_RAW_PROOF_BYTES:
            raise ValueError("raw plus proof limits exceed 4 GiB")
    elif request.writable_proof is not None:
        raise ValueError("checker cannot write proof")
    proof_status = _writable_proof_status(binding)
    if request.stage == "producer" and proof_status is not None and proof_status["bytes"] != 0:
        raise ValueError("producer proof file was written before launch")
    if request.stage in reservation.stages.values():
        raise ValueError("repeated proof stage")
    if output_cap > (PRODUCER_RAW_PROOF_BYTES if request.stage == "producer" else CHECKER_OUTPUT_BYTES):
        raise ValueError("stage output cap exceeds fixed allowance")
    if (request.scratch_bytes + PROOF_STAGE_BASE_BYTES +
            (proof_scratch_limit.PROOF_MOUNT_BYTES if request.writable_proof else 0)
            > limits.tree_bytes):
        raise ValueError("scratch quota exceeds configured tree cap")
    _closed_inventory(root, reservation.identity, reservation.stages,
                      local_original=reservation.local_original,
                      proof_path=reservation.proof_path)
    work = existing_owned_directory(cwd)
    if root not in work.parents and work != root:
        raise ValueError("tool cwd outside job tree")
    if not Path(argv[0]).is_file():
        raise ValueError("tool executable unavailable")
    reserved = locations.resolve_paths(json.loads(reservation.record_path.read_text()))
    root_claim = locations.resolve_paths(json.loads(reservation.root_claim_path.read_text()))
    if (reserved.get("identity") != reservation.identity or
            reserved.get("job_root") != str(root) or
            reserved.get("limits") != json.loads(json.dumps(limits.__dict__)) or
            reserved.get("root_claim") != str(reservation.ledger_dir /
                ("root-" + hashlib.sha256(str(root).encode()).hexdigest() + ".json")) or
            reserved.get("supervisor_sha256") != digest(__file__) or
            fingerprint(reservation.record_path) != reservation.record_fingerprint or
            fingerprint(reservation.root_claim_path) != reservation.root_claim_fingerprint or
            root_claim != {"identity": reservation.identity, "job_root": str(root),
                           "reservation_sha256": digest(reservation.record_path)}):
        raise RuntimeError("reservation changed")
    started = time.monotonic()
    deadline = deadline or reservation.created_monotonic + limits.total_seconds
    if deadline > reservation.created_monotonic + limits.total_seconds:
        raise ValueError("total deadline exceeds reserved envelope")
    if deadline - started <= stage_wall + CLEANUP_SECONDS:
        raise RuntimeError("total deadline lacks a complete tool envelope")
    stage = child_path(reservation.ledger_dir, reservation.identity + "." + label + ".json")
    stage_value = {"identity": reservation.identity, "label": label,
                   "argv": argv, "env": env, "cwd": str(work),
                   "proof_stage": request.stage, "started_at": now_utc()}
    paths = {name: root / f"{label}.{name}" for name in
             ("stdout", "stderr", "output-result",
              "worker-stdout", "worker-stderr", "scope", "tool", "worker-result",
              "record", "request")}
    config = {"argv": argv, "env": env, "cwd": str(work), "stdout": str(paths["stdout"]),
              "stderr": str(paths["stderr"]),
              "output_result": str(paths["output-result"]), "output_cap": output_cap,
              "scope_marker": str(paths["scope"]),
              "tool_marker": str(paths["tool"]), "result": str(paths["worker-result"]),
              "cpu_seconds": stage_cpu, "wall_seconds": stage_wall,
              "memory_bytes": limits.memory_bytes}
    # Both payloads must fit before the O_EXCL stage file spends the label.
    _metadata_json(stage, stage_value)
    _metadata_json(paths["request"], config)
    received_signal = None
    previous_handlers = {}

    def on_interrupt(signum, _frame):
        nonlocal received_signal
        received_signal = signal.Signals(signum).name

    for signum in HANDLED_SIGNALS:
        previous_handlers[signum] = signal.signal(signum, on_interrupt)
    try:
        durable_json(stage, stage_value)
    except BaseException as exc:
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)
        if isinstance(exc, FileExistsError):
            raise RuntimeError(f"spent tool label: {label}") from exc
        raise
    reservation.labels.add(label)
    reservation.stages[label] = request.stage
    scratch_claim = None
    process = None
    pidfd = None
    scope = None
    reason = None
    samples = []
    max_output = 0
    max_raw_proof = 0
    max_tree = 0
    cleanup = None
    worker_error = None
    diagnostics = None
    diagnostic_error = None
    go_sent = False
    try:
        if received_signal is not None:
            raise InterruptedError(received_signal)
        durable_json(paths["request"], config)
        _closed_inventory(root, reservation.identity, reservation.stages,
                          local_original=reservation.local_original,
                          proof_path=reservation.proof_path)
        scratch_claim = _reserve_scratch_mountpoint(root, reservation.identity, label,
                                                    request.stage, digest(stage))
        if received_signal is not None:
            raise InterruptedError(received_signal)
        taskset = shutil.which("taskset")
        process = subprocess.Popen([taskset, "--cpu-list", ",".join(map(str, limits.physical_cores)),
                                    sys.executable, str(Path(__file__).resolve()), "_worker",
                                    str(paths["request"])], stdin=subprocess.PIPE,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   start_new_session=True)
        diagnostics = _WorkerDiagnostics(process, paths["worker-stdout"],
                                         paths["worker-stderr"])
        pidfd = os.pidfd_open(process.pid)
        initial = _proc_identity(process.pid)
        while (marker := _written_json(paths["scope"])) is None:
            if received_signal is not None:
                raise InterruptedError(received_signal)
            if process.poll() is not None:
                raise RuntimeError("worker exited before scope handshake")
            if diagnostics.failure:
                raise RuntimeError(diagnostics.failure)
            if time.monotonic() - started > START_SECONDS:
                raise TimeoutError("worker scope handshake deadline")
            time.sleep(POLL_SECONDS)
        live = _proc_identity(process.pid)
        membership = Path(f"/proc/{process.pid}/cgroup").read_text()
        scope = run.scope_from_membership(membership)
        if (live is None or live != initial or marker["identity"] != live or
                marker["membership"] != membership or str(scope) != marker["scope"]):
            raise RuntimeError("worker owned scope identity mismatch")
        if received_signal is not None:
            raise InterruptedError(received_signal)
        go_sent = True
        process.stdin.write(b"GO\n")
        process.stdin.flush()
        process.stdin.close()
        while process.poll() is None:
            if received_signal is not None:
                reason = "outer_interruption"
                break
            if diagnostics.failure:
                reason = diagnostics.failure
                break
            if time.monotonic() >= deadline - CLEANUP_SECONDS:
                reason = "total_deadline"
                break
            observation, files, observed = _observe(scope, root, limits.physical_cores,
                [paths["stdout"], paths["stderr"]], output_cap, limits.tree_bytes,
                scratch_claim, request.scratch_bytes, request.inode_limit)
            max_output = max(max_output, files.get(paths["stdout"].name, 0) +
                             files.get(paths["stderr"].name, 0))
            if binding is not None and request.stage == "producer":
                try:
                    live_proof = _writable_proof_status(binding)
                    max_raw_proof = max(max_raw_proof, max_output + live_proof["bytes"])
                    if max_raw_proof > PRODUCER_RAW_PROOF_BYTES:
                        reason = "raw_plus_proof_cap"
                        break
                except (OSError, ValueError):
                    reason = "proof_inode_or_limit"
                    break
            max_tree = max(max_tree, sum(files.values()))
            if len(samples) < 64:
                samples.extend(observed[:64 - len(samples)])
            if observation:
                if observation == "scope_missing":
                    try:
                        process.wait(timeout=EXIT_GRACE_SECONDS)
                    except subprocess.TimeoutExpired:
                        pass
                    if process.poll() is not None:
                        break
                reason = observation
                break
            tool = _written_json(paths["tool"])
            if tool is not None:
                if (tool["affinity"] != list(limits.physical_cores) or
                        run.scope_from_membership(tool["membership"]) != scope):
                    reason = "scope_escape_or_affinity_drift"
                    break
                tool_pid = tool["identity"]["pid"]
                live_tool = _proc_identity(tool_pid)
                if live_tool is not None:
                    try:
                        tool_membership = Path(f"/proc/{tool_pid}/cgroup").read_text()
                    except (FileNotFoundError, ProcessLookupError):
                        # The tool exited after its identity was read; its exit is the worker's to report.
                        tool_membership = None
                    if (any(live_tool[key] != tool["identity"][key]
                            for key in ("pid", "pgid", "session", "start_ticks")) or
                            (tool_membership is not None and
                             run.scope_from_membership(tool_membership) != scope)):
                        reason = "scope_escape_or_identity_drift"
                        break
            time.sleep(POLL_SECONDS)
        if reason:
            cleanup = _stop_owned(process, pidfd, scope)
        else:
            process.wait(timeout=CLEANUP_SECONDS)
            state = run.cgroup_state(scope)
            if state["populated"] is not False or state["pids"]:
                reason = "surviving_scope_after_worker_exit"
                cleanup = _stop_owned(process, pidfd, scope)
            else:
                cleanup = {"state": state, "errors": [], "failed": False}
    except BaseException as exc:
        worker_error = f"{type(exc).__name__}: {exc}"
        if received_signal is not None:
            reason = reason or "outer_interruption"
        if process is not None and pidfd is None:
            current = _proc_identity(process.pid)
            if current is not None and current["parent"] == os.getpid() and current["session"] == process.pid:
                try:
                    pidfd = os.pidfd_open(process.pid)
                except ProcessLookupError:
                    pass
        if process is not None and pidfd is not None and cleanup is None:
            cleanup = _stop_owned(process, pidfd, scope)
    finally:
        if pidfd is not None:
            os.close(pidfd)
        if process is not None and process.stdin is not None and not process.stdin.closed:
            process.stdin.close()
        if diagnostics is not None:
            diagnostic_error = diagnostics.finish()
    try:
        if cleanup is None:
            cleanup = {"state": run.cgroup_state(scope), "errors": ["worker never started"], "failed": True}
        if diagnostic_error and reason is None:
            reason = diagnostic_error
        worker_result = None
        if paths["worker-result"].is_file():
            try:
                worker_result = locations.resolve_paths(json.loads(paths["worker-result"].read_text()))
                if not isinstance(worker_result, dict):
                    raise ValueError("worker result is not an object")
            except (OSError, ValueError) as exc:
                worker_error = f"invalid worker result: {type(exc).__name__}: {exc}"
        accounting = bool(worker_result and all(type(worker_result.get(key)) in (int, float) and
                                                 worker_result[key] >= 0 for key in ("walltime", "cputime", "memory")) and
                          worker_result.get("exit") is not None)
        output_result = None
        try:
            output_result = _output_result(root, label, output_cap)
            if not output_result["success"] and reason is None:
                reason = output_result["failure_category"]
        except (OSError, ValueError, KeyError, TypeError) as exc:
            worker_error = worker_error or f"invalid counted output: {type(exc).__name__}: {exc}"
            termination = worker_result.get("terminationreason") if worker_result else None
            reason = reason or (f"resource_or_executor_{termination}" if termination
                                else "counted_output_unverified")
        setup_result = None
        setup_marker = None
        if paths["tool"].is_file() and (root / f"{request.stage}.setup.json").is_file():
            try:
                setup_marker = _setup_result(root, request, scope, limits.physical_cores)
                setup_result = fingerprint(root / f"{request.stage}.setup.json")
            except (OSError, ValueError, KeyError, TypeError) as exc:
                worker_error = worker_error or f"invalid scratch setup: {type(exc).__name__}: {exc}"
                reason = reason or "scratch_setup_unverified"
        elif reason is None:
            reason = "scratch_setup_missing"
        observed_claim = None
        try:
            observed_claim = _read_scratch_claim(root, request.stage,
                reservation.identity, label, digest(stage))
            if observed_claim != scratch_claim:
                raise ValueError("scratch claim changed after reservation")
        except (OSError, ValueError, KeyError, TypeError) as exc:
            worker_error = worker_error or f"invalid scratch claim: {type(exc).__name__}: {exc}"
            reason = reason or "scratch_claim_unverified"
        tool_exit = worker_result.get("exit") if worker_result else None
        failed_attempt = (reason is not None or worker_error is not None or
                          process is None or process.poll() != 0 or not accounting or
                          output_result is None or output_result.get("success") is not True or
                          setup_marker is None or observed_claim is None or
                          worker_result.get("terminationreason") is not None or
                          not isinstance(tool_exit, dict) or tool_exit.get("signal") is not None or
                          tool_exit.get("value") != 0)
        scratch_error = None
        never_launched = not go_sent and (process is None or process.poll() is not None)
        scope_empty = (process is not None and process.poll() is not None and
                       not cleanup["failed"] and cleanup["state"]["populated"] is False and
                       not cleanup["state"]["pids"])
        if failed_attempt and observed_claim is not None and (never_launched or scope_empty):
            try:
                _remove_empty_scratch_mountpoint(root, request.stage, observed_claim)
            except (OSError, ValueError) as exc:
                scratch_error = f"scratch cleanup: {type(exc).__name__}: {exc}"
        tree_error = scratch_error
        inventory = None
        try:
            files = secure_tree(root, exclude=(paths["record"].name,))
            inventory = _closed_inventory(root, reservation.identity, reservation.stages,
                                          local_original=reservation.local_original,
                                          proof_path=reservation.proof_path,
                                          exclude=(paths["record"].name,))
        except (OSError, ValueError) as exc:
            try:
                files = secure_tree(root, exclude=(paths["record"].name,))
            except (OSError, ValueError):
                files = {}
            problem = f"{type(exc).__name__}: {exc}"
            tree_error = f"{tree_error}; {problem}" if tree_error else problem
        maximum = sum(files.values())
        raw_output = files.get(paths["stdout"].name, 0) + files.get(paths["stderr"].name, 0)
        final_proof = None
        if binding is not None:
            try:
                final_proof = _writable_proof_status(binding)
                if request.stage == "producer" and final_proof["bytes"] == 0:
                    reason = reason or "missing_proof"
                if raw_output + final_proof["bytes"] > PRODUCER_RAW_PROOF_BYTES:
                    reason = reason or "raw_plus_proof_cap"
                if request.stage == "producer":
                    max_raw_proof = max(max_raw_proof, raw_output + final_proof["bytes"])
            except (OSError, ValueError):
                reason = reason or "proof_inode_or_limit"
        if raw_output > output_cap and reason is None:
            reason = "output_cap"
        if maximum > limits.tree_bytes and reason is None:
            reason = "tree_cap"
        if not accounting and reason is None:
            reason = "missing_accounting"
        if worker_result and reason is None:
            termination = worker_result.get("terminationreason")
            if termination:
                reason = f"resource_or_executor_{termination}"
            elif worker_result.get("exit", {}).get("signal") is not None or worker_result.get("exit", {}).get("value") != 0:
                reason = "tool_exit"
        if process is not None and process.poll() != 0 and reason is None:
            reason = "worker_exit"
        if cleanup["failed"] and reason is None:
            reason = "cleanup_failed"
        if worker_error and reason is None:
            reason = "supervisor_error"
        if time.monotonic() > deadline and reason is None:
            reason = "total_deadline"
        if tree_error is None and paths["tool"].is_file():
            try:
                tool = locations.resolve_paths(json.loads(paths["tool"].read_text()))
                if not isinstance(tool, dict):
                    raise ValueError("tool identity is not an object")
                if tool["affinity"] != list(limits.physical_cores) or run.scope_from_membership(tool["membership"]) != scope:
                    reason = reason or "scope_escape_or_affinity_drift"
            except (OSError, ValueError, KeyError, TypeError) as exc:
                worker_error = f"invalid tool identity: {type(exc).__name__}: {exc}"
                reason = reason or "invalid_tool_identity"
        else:
            reason = reason or "missing_tool_identity"
        if tree_error and reason is None:
            reason = "retained_tree_invalid"
        try:
            hashes = {relative: fingerprint(root / relative) for relative in files}
        except (OSError, ValueError) as exc:
            hashes = {}
            tree_error = f"{type(exc).__name__}: {exc}"
            reason = reason or "retained_file_changed"
        record = {"identity": reservation.identity, "label": label, "argv": argv, "env": env,
                  "cwd": str(work), "root": str(root), "limits": limits.__dict__,
                  "proof_stage": request.stage, "stages": reservation.stages.copy(),
                  "local_original": str(reservation.local_original) if reservation.local_original else None,
                  "proof_path": str(reservation.proof_path) if reservation.proof_path else None,
                  "metadata_ceiling_bytes": METADATA_CEILING_BYTES,
                  "metadata_inventory": inventory,
                  "output_cap": output_cap, "deadline_monotonic": deadline,
                  "reservation_sha256": digest(reservation.record_path), "stage_sha256": digest(stage),
                  "reservation_fingerprint": reservation.record_fingerprint,
                  "root_claim_fingerprint": reservation.root_claim_fingerprint,
                  "stage_fingerprint": fingerprint(stage),
                  "scope": str(scope) if scope else None, "worker_pid": process.pid if process else None,
                  "worker_returncode": process.poll() if process else None, "tool": worker_result,
                  "counted_output": output_result,
                  "scratch_setup": setup_result,
                  "started_monotonic": started, "finished_monotonic": time.monotonic(),
                  "supervisor_sha256": digest(__file__),
                  "max_observed_output_bytes": max_output, "max_observed_tree_bytes": max_tree,
                  "max_observed_raw_proof_bytes": max_raw_proof,
                  "writable_proof": final_proof,
                  "final_output_bytes": raw_output, "final_tree_bytes": maximum,
                  "affinity_samples": samples, "cleanup": cleanup, "worker_error": worker_error,
                  "outer_signal": received_signal, "tree_error": tree_error,
                  "failure_category": reason, "files": hashes,
                  "finished_at": now_utc()}
        if tool_limits is not None:
            record["tool_limits"] = tool_limits
        prior_mask = signal.pthread_sigmask(signal.SIG_BLOCK, HANDLED_SIGNALS)
        try:
            while True:
                for signum in sorted(signal.sigpending() & set(HANDLED_SIGNALS)):
                    pending = signal.sigtimedwait({signum}, 0)
                    if pending is not None:
                        received_signal = signal.Signals(pending.si_signo).name
                if received_signal is not None:
                    record["outer_signal"] = received_signal
                    record["failure_category"] = record["failure_category"] or "outer_interruption"
                published, identity = _publish_stage_record(paths["record"], record,
                                                             paths["request"])
                pending_after_publish = False
                for signum in sorted(signal.sigpending() & set(HANDLED_SIGNALS)):
                    pending = signal.sigtimedwait({signum}, 0)
                    if pending is not None:
                        received_signal = signal.Signals(pending.si_signo).name
                        pending_after_publish = True
                if (published.get("outer_signal") is None and
                        (pending_after_publish or received_signal is not None)):
                    _remove_published_record(paths["record"], identity)
                    continue
                return published
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, prior_mask)

    finally:
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)

def _audit_negative_record(record, record_path, reservation_path):
    root = existing_owned_directory(record["root"])
    identity = record["identity"]
    label = record["label"]
    failures = ["run failed: record_metadata_ceiling"]
    if (record_path != root / f"{label}.record" or
            reservation_path != ledger_root() / f"{identity}.json" or
            digest(reservation_path) != record["reservation_sha256"] or
            digest(reservation_path.parent / f"{identity}.{label}.json") !=
            record["stage_sha256"]):
        failures.append("negative reservation identity contradiction")
    request_path = root / f"{label}.request"
    expected_request = record["request_sha256"]
    if ((expected_request is None and request_path.exists()) or
            (expected_request is not None and digest(request_path) != expected_request)):
        failures.append("negative request contradiction")
    files = secure_tree(root, exclude=(record_path.name,))
    hashes = {relative: fingerprint(root / relative) for relative in files}
    inventory = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    if (hashlib.sha256(inventory).hexdigest() != record["inventory_sha256"] or
            len(hashes) != record["inventory_entries"] or
            sum(files.values()) != record["final_tree_bytes"]):
        failures.append("negative retained inventory changed")
    return {"valid": False, "failures": failures,
            "identity": identity, "label": label}


def _audit(record_path, reservation_path):
    record_path = Path(os.path.abspath(record_path))
    reservation_path = Path(os.path.abspath(reservation_path))
    record = locations.resolve_paths(json.loads(record_path.read_text()))
    if record.get("schema") == "proof-supervision-negative/v1":
        return _audit_negative_record(record, record_path, reservation_path)
    reservation = locations.resolve_paths(json.loads(reservation_path.read_text()))
    failures = []
    root = existing_owned_directory(record["root"])
    expected_record = root / f'{record["label"]}.record'
    expected_reservation = ledger_root() / f'{record["identity"]}.json'
    if record_path != expected_record or reservation_path != expected_reservation:
        return {"valid": False, "failures": ["audit path contradiction"],
                "identity": record["identity"], "label": record["label"]}
    if (record["identity"] != reservation["identity"] or
            record["root"] != reservation["job_root"] or
            record["limits"] != reservation["limits"] or
            digest(reservation_path) != record["reservation_sha256"]):
        failures.append("reservation contradiction")
    tool_limits = record.get("tool_limits")
    if tool_limits is not None:
        if (record.get("proof_stage") != "gate" or type(tool_limits) is not dict or
                set(tool_limits) != {"wall_seconds", "cpu_seconds"} or
                any(type(tool_limits[name]) is not int or
                    not 0 < tool_limits[name] <= record["limits"][name]
                    for name in ("wall_seconds", "cpu_seconds"))):
            failures.append("stage-specific limits contradiction")
            tool_limits = None
    effective = tool_limits or record["limits"]
    root_claim = ledger_root() / ("root-" + hashlib.sha256(str(root).encode()).hexdigest() + ".json")
    if reservation.get("root_claim") != str(root_claim) or not root_claim.is_file():
        failures.append("root claim missing")
    else:
        claim_fingerprint = fingerprint(root_claim)
        claim = locations.resolve_paths(json.loads(root_claim.read_text()))
        if (claim != {"identity": record["identity"], "job_root": str(root),
                      "reservation_sha256": digest(reservation_path)} or
                claim_fingerprint != record["root_claim_fingerprint"]):
            failures.append("root claim contradiction")
    if fingerprint(reservation_path) != record["reservation_fingerprint"]:
        failures.append("reservation file replacement")
    stage = reservation_path.parent / f'{record["identity"]}.{record["label"]}.json'
    if (not stage.is_file() or digest(stage) != record["stage_sha256"] or
            fingerprint(stage) != record["stage_fingerprint"]):
        failures.append("stage reservation contradiction")
    launch = proof_scratch_limit.parse_stage_argv(record["argv"],
                                                   allow_existing_marker=True)
    if (launch.stage != record["proof_stage"] or
            Path(launch.job_root) != root or
            Path(launch.setup_marker) != root / f'{launch.stage}.setup.json' or
            launch.metadata_ceiling != METADATA_CEILING_BYTES or
            launch.scratch_bytes + (proof_scratch_limit.PROOF_MOUNT_BYTES
            if launch.writable_proof is not None else 0) +
            PRODUCER_RAW_PROOF_BYTES + CHECKER_OUTPUT_BYTES +
            METADATA_CEILING_BYTES > Limits().tree_bytes or
            launch.scratch_bytes + PROOF_STAGE_BASE_BYTES +
            (proof_scratch_limit.PROOF_MOUNT_BYTES if launch.writable_proof else 0)
            > record["limits"]["tree_bytes"] or
            record["metadata_ceiling_bytes"] != METADATA_CEILING_BYTES or
            record["stages"].get(record["label"]) != launch.stage):
        failures.append("scratch dispatch gate contradiction")
    try:
        _read_scratch_claim(root, launch.stage, record["identity"], record["label"],
                            record["stage_sha256"])
    except (OSError, ValueError, KeyError, TypeError) as exc:
        failures.append(f"scratch claim unverified: {type(exc).__name__}: {exc}")
    actual = secure_tree(root, exclude=(record_path.name,))
    records = list(root.glob("*.record"))
    latest = max(records, key=lambda path: locations.resolve_paths(json.loads(path.read_text()))["finished_monotonic"])
    if record_path == latest:
        if set(record["files"]) != set(actual):
            failures.append("retained file set contradiction")
        inventory = _closed_inventory(root, record["identity"], record["stages"],
                                      local_original=record["local_original"],
                                      proof_path=record["proof_path"])
        if (inventory["metadata_bytes"] !=
                record["metadata_inventory"]["metadata_bytes"] +
                fingerprint(record_path)["bytes"] or
                inventory["raw_proof_bytes"] !=
                record["metadata_inventory"]["raw_proof_bytes"] or
                inventory["checker_output_bytes"] !=
                record["metadata_inventory"]["checker_output_bytes"]):
            failures.append("metadata or output inventory contradiction")
    else:
        if not set(record["files"]) <= set(actual):
            failures.append("retained file set contradiction")
        later_audit = _audit(latest, reservation_path)
        if not later_audit["valid"]:
            failures.append("later retained artifact trail invalid")
    for relative, expected in record["files"].items():
        if Path(relative).is_absolute() or ".." in Path(relative).parts:
            failures.append(f"unsafe retained path: {relative}")
            continue
        path = root / relative
        if not path.is_file() or fingerprint(path) != expected:
            failures.append(f"retained file drift: {relative}")
    prior_inventory = record["metadata_inventory"]
    if (prior_inventory is None or
            prior_inventory["files"] !=
            {name: item["bytes"] for name, item in record["files"].items()} or
            prior_inventory["metadata_bytes"] > METADATA_CEILING_BYTES or
            prior_inventory["projected_metadata_bytes"] > METADATA_CEILING_BYTES or
            prior_inventory["raw_proof_bytes"] > PRODUCER_RAW_PROOF_BYTES or
            prior_inventory["checker_output_bytes"] > CHECKER_OUTPUT_BYTES):
        failures.append("recorded closed inventory contradiction")
    if record["final_tree_bytes"] != sum(item["bytes"] for item in record["files"].values()):
        failures.append("tree accounting contradiction")
    stdout = f'{record["label"]}.stdout'
    stderr = f'{record["label"]}.stderr'
    if record["final_output_bytes"] != record["files"].get(stdout, {}).get("bytes", 0) + record["files"].get(stderr, {}).get("bytes", 0):
        failures.append("output accounting contradiction")
    if launch.writable_proof is not None:
        binding = launch.writable_proof
        evidence = record.get("writable_proof")
        if (record.get("proof_path") != str(binding.source) or
                binding.source != root / "producer.proof" or
                record["output_cap"] + binding.limit > PRODUCER_RAW_PROOF_BYTES or
                not isinstance(evidence, dict) or
                evidence.get("path") != str(binding.source) or
                evidence.get("destination") != str(binding.destination) or
                evidence.get("device") != binding.device or
                evidence.get("inode") != binding.inode or
                evidence.get("limit") != binding.limit or
                type(evidence.get("bytes")) is not int or evidence["bytes"] <= 0 or
                evidence["bytes"] >= binding.limit or
                record["files"].get("producer.proof", {}).get("bytes") != evidence["bytes"] or
                record["files"].get("producer.proof", {}).get("device") != binding.device or
                record["files"].get("producer.proof", {}).get("inode") != binding.inode or
                record["final_output_bytes"] + evidence["bytes"] > PRODUCER_RAW_PROOF_BYTES or
                record.get("max_observed_raw_proof_bytes", 0) <
                    record["final_output_bytes"] + evidence["bytes"] or
                record.get("max_observed_raw_proof_bytes", 0) > PRODUCER_RAW_PROOF_BYTES):
            failures.append("writable proof accounting or identity contradiction")
        try:
            _writable_proof_status(binding)
        except (OSError, ValueError):
            failures.append("writable proof inode changed")
    elif launch.stage == "producer" and record.get("writable_proof") is not None:
        failures.append("unexpected producer proof binding")
    if (record["final_output_bytes"] > record["output_cap"] or
            record["max_observed_output_bytes"] > record["output_cap"] or
            record["final_tree_bytes"] > record["limits"]["tree_bytes"] or
            record["max_observed_tree_bytes"] > record["limits"]["tree_bytes"] or
            record["output_cap"] > record["limits"]["output_ceiling_bytes"]):
        failures.append("resource cap exceeded")
    if (record["cleanup"]["state"]["path"] != record["scope"] or
            record["cleanup"]["state"]["pids"]):
        failures.append("scope cleanup contradiction")
    if any(sample["affinity"] != record["limits"]["physical_cores"] for sample in record["affinity_samples"]):
        failures.append("affinity observation contradiction")
    if (record["started_monotonic"] < reservation["created_monotonic"] or
            record["finished_monotonic"] < record["started_monotonic"] or
            record["finished_monotonic"] > reservation["created_monotonic"] +
            reservation["limits"]["total_seconds"] or
            record["deadline_monotonic"] > reservation["created_monotonic"] +
            reservation["limits"]["total_seconds"]):
        failures.append("total deadline contradiction")
    if (record["supervisor_sha256"] != reservation.get("supervisor_sha256") or
            record["supervisor_sha256"] != digest(__file__)):
        failures.append("supervisor source drift")
    if record["cleanup"]["failed"] or record["cleanup"]["state"]["populated"] is not False:
        failures.append("cleanup unverified")
    if (record["worker_returncode"] != 0 or record.get("outer_signal") is not None or
            record.get("worker_error") is not None or record.get("tree_error") is not None):
        failures.append("supervisor outcome unverified")
    if record["tool"] is None or any(record["tool"].get(key) is None for key in ("walltime", "cputime", "memory", "exit")):
        failures.append("accounting unverified")
    else:
        if any(type(record["tool"][key]) not in (int, float) or record["tool"][key] < 0 or
                record["tool"][key] != record["tool"][key] for key in ("walltime", "cputime", "memory")):
            failures.append("invalid accounting values")
        result_path = root / f'{record["label"]}.worker-result'
        if locations.resolve_paths(json.loads(result_path.read_text())) != record["tool"]:
            failures.append("worker result contradiction")
        if (record["tool"]["terminationreason"] or record["tool"]["exit"]["signal"] is not None or
                record["tool"]["exit"]["value"] != 0):
            failures.append("tool did not finish cleanly")
        if (record["tool"]["walltime"] > effective["wall_seconds"] or
                record["tool"]["cputime"] > effective["cpu_seconds"] or
                record["tool"]["memory"] > record["limits"]["memory_bytes"]):
            failures.append("tool accounting exceeds limits")
    stage_content = locations.resolve_paths(json.loads(stage.read_text())) if stage.is_file() else {}
    if any(stage_content.get(key) != record[key] for key in ("identity", "label", "argv", "env", "cwd")):
        failures.append("stage and execution contradiction")
    if stage_content.get("proof_stage") != record["proof_stage"]:
        failures.append("stage proof mode contradiction")
    request = locations.resolve_paths(json.loads((root / f'{record["label"]}.request').read_text()))
    expected_request = {"argv": record["argv"], "env": record["env"], "cwd": record["cwd"],
        "stdout": str(root / f'{record["label"]}.stdout'),
        "stderr": str(root / f'{record["label"]}.stderr'),
        "output_result": str(root / f'{record["label"]}.output-result'),
        "output_cap": record["output_cap"],
        "scope_marker": str(root / f'{record["label"]}.scope'),
        "tool_marker": str(root / f'{record["label"]}.tool'),
        "result": str(root / f'{record["label"]}.worker-result'),
        "cpu_seconds": effective["cpu_seconds"],
        "wall_seconds": effective["wall_seconds"],
        "memory_bytes": record["limits"]["memory_bytes"]}
    if request != expected_request:
        failures.append("worker request contradiction")
    try:
        if _output_result(root, record["label"], record["output_cap"]) != record["counted_output"]:
            failures.append("counted output record contradiction")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        failures.append(f"counted output unverified: {type(exc).__name__}: {exc}")
    try:
        _setup_result(root, launch, Path(record["scope"]),
                      record["limits"]["physical_cores"])
        if fingerprint(root / f'{launch.stage}.setup.json') != record["scratch_setup"]:
            failures.append("scratch setup record contradiction")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        failures.append(f"scratch setup unverified: {type(exc).__name__}: {exc}")
    scope_marker = locations.resolve_paths(json.loads((root / f'{record["label"]}.scope').read_text()))
    if (scope_marker["identity"]["pid"] != record["worker_pid"] or
            scope_marker["scope"] != record["scope"] or
            str(run.scope_from_membership(scope_marker["membership"])) != record["scope"]):
        failures.append("worker scope contradiction")
    marker_path = root / f'{record["label"]}.tool'
    if marker_path.is_file():
        marker = locations.resolve_paths(json.loads(marker_path.read_text()))
        if (marker["affinity"] != record["limits"]["physical_cores"] or
                str(run.scope_from_membership(marker["membership"])) != record["scope"]):
            failures.append("tool scope or affinity contradiction")
    else:
        failures.append("tool identity missing")
    if record["failure_category"] is not None:
        failures.append(f'run failed: {record["failure_category"]}')
    return {"valid": not failures, "failures": failures, "identity": record["identity"],
            "label": record["label"]}


def audit(record_path, reservation_path):
    try:
        return _audit(record_path, reservation_path)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        return {"valid": False, "failures": [f"unreadable or contradictory evidence: {type(exc).__name__}: {exc}"],
                "identity": None, "label": None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("_worker", "_tool", "_probe"))
    parser.add_argument("arguments", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.mode == "_probe" and not args.arguments:
        _probe()
    elif args.mode == "_worker" and len(args.arguments) == 1:
        _worker(args.arguments[0])
    elif args.mode == "_tool" and len(args.arguments) >= 6:
        try:
            return _tool(*args.arguments[:5], args.arguments[5:])
        except BaseException:
            return 2
    else:
        parser.error("invalid worker invocation")


if __name__ == "__main__":
    raise SystemExit(main())
