#!/usr/bin/env python3
"""Capture one proof-tool child with a live aggregate stdout/stderr limit."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import selectors
import secrets
import signal
import stat
import subprocess
import sys
import threading


MAX_CAP_BYTES = 4 * 1024**3
READ_BYTES = 64 * 1024
SELECT_SECONDS = 0.1
REAP_SECONDS = 2
TEMP_NONCE_BYTES = 16
TEMP_PREFIX = ".proof-output-"
HANDLED_SIGNALS = frozenset((signal.SIGINT, signal.SIGTERM, signal.SIGQUIT))


def _parent_fd(path):
    raw = os.fspath(path)
    parts = raw.split("/")
    if not raw.startswith("/") or any(part in (".", "..") for part in parts):
        raise ValueError(f"unsafe output path: {raw}")
    if len(parts) < 3 or not parts[-1] or "\x00" in raw:
        raise ValueError(f"unsafe output path: {raw}")
    directory = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in parts[1:-1]:
            if not part:
                raise ValueError(f"unsafe output path: {raw}")
            next_fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                              dir_fd=directory)
            os.close(directory)
            directory = next_fd
        if os.fstat(directory).st_uid != os.getuid():
            raise ValueError(f"unowned output directory: {raw}")
        return directory, parts[-1]
    except BaseException:
        os.close(directory)
        raise


def _new_file(directory, name):
    fd = os.open(name, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                 0o600, dir_fd=directory)
    info = os.fstat(fd)
    if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid():
        os.close(fd)
        raise ValueError(f"unsafe output file: {name}")
    return fd


def _write(fd, data):
    while data:
        written = os.write(fd, data)
        if not written:
            raise OSError("short output write")
        data = data[written:]


def _measure(fd):
    size = os.fstat(fd).st_size
    digest = hashlib.sha256()
    os.lseek(fd, 0, os.SEEK_SET)
    remaining = size
    while remaining:
        block = os.read(fd, min(READ_BYTES, remaining))
        if not block:
            raise OSError("raw output shortened during measurement")
        digest.update(block)
        remaining -= len(block)
    return size, digest.hexdigest()


def _stop_group(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=REAP_SECONDS)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError("child did not reap after group stop") from exc


def _capture(process, files, cap_bytes, interrupted, observed):
    sizes = {name: 0 for name in files}
    failure = None
    with selectors.DefaultSelector() as selector:
        for name, stream in (("stdout", process.stdout), ("stderr", process.stderr)):
            os.set_blocking(stream.fileno(), False)
            selector.register(stream, selectors.EVENT_READ, name)
        while selector.get_map():
            if interrupted[0] is not None:
                failure = "interrupted"
                break
            for key, _ in selector.select(SELECT_SECONDS):
                if interrupted[0] is not None:
                    failure = "interrupted"
                    break
                try:
                    data = os.read(key.fd, READ_BYTES)
                except BlockingIOError:
                    continue
                if not data:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                observed[0] += len(data)
                available = max(0, cap_bytes - sum(sizes.values()))
                retained = data[:available]
                if retained:
                    _write(files[key.data], retained)
                    sizes[key.data] += len(retained)
                if len(data) > available:
                    failure = "output_cap"
                    break
            if failure is not None:
                break
    for stream in (process.stdout, process.stderr):
        stream.close()
    return failure


def _wait_child(process, interrupted):
    while process.returncode is None:
        if interrupted[0] is not None:
            _stop_group(process)
            return "interrupted"
        try:
            process.wait(timeout=SELECT_SECONDS)
        except subprocess.TimeoutExpired:
            continue
    return "interrupted" if interrupted[0] is not None else None


def _record_interrupt(result, interrupted):
    if result["interrupt_signal"] == interrupted[0]:
        return
    result["interrupt_signal"] = interrupted[0]
    if result["success"]:
        result["success"] = False
        result["failure_category"] = "interrupted"
        result["streams_complete"] = False


def _remove_own_marker(directory, name, identity):
    try:
        current = os.stat(name, dir_fd=directory, follow_symlinks=False)
    except FileNotFoundError:
        return
    if (current.st_dev, current.st_ino) != identity:
        return
    os.unlink(name, dir_fd=directory)
    os.fsync(directory)


def _take_pending_interrupt(interrupted):
    taken = False
    for signum in sorted(signal.sigpending() & HANDLED_SIGNALS):
        info = signal.sigtimedwait({signum}, 0)
        if info is not None:
            interrupted[0] = signal.Signals(info.si_signo).name
            taken = True
    return taken


def _publish_marker(directory, name, result, interrupted):
    while True:
        _record_interrupt(result, interrupted)
        temp_name = f"{TEMP_PREFIX}{secrets.token_hex(TEMP_NONCE_BYTES)}.tmp"
        marker = _new_file(directory, temp_name)
        identity = None
        try:
            payload = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
            _write(marker, payload)
            os.fsync(marker)
            info = os.fstat(marker)
            identity = (info.st_dev, info.st_ino)
            os.close(marker)
            marker = None

            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, HANDLED_SIGNALS)
            retry = False
            try:
                if _take_pending_interrupt(interrupted) or result["interrupt_signal"] != interrupted[0]:
                    retry = True
                else:
                    os.replace(temp_name, name, src_dir_fd=directory, dst_dir_fd=directory)
                    os.fsync(directory)
                    if _take_pending_interrupt(interrupted) or result["interrupt_signal"] != interrupted[0]:
                        _remove_own_marker(directory, name, identity)
                        retry = True
            except BaseException:
                _remove_own_marker(directory, name, identity)
                raise
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
            if not retry:
                return result
        finally:
            if marker is not None:
                os.close(marker)
            try:
                os.unlink(temp_name, dir_fd=directory)
            except FileNotFoundError:
                pass


def run(argv, stdout_path, stderr_path, result_path, cap_bytes):
    if threading.current_thread() is not threading.main_thread():
        raise RuntimeError("capture requires main-thread signal handling")
    if (not isinstance(argv, (list, tuple)) or not argv or
            not all(isinstance(item, str) and "\x00" not in item for item in argv) or
            not Path(argv[0]).is_absolute()):
        raise ValueError("child argv requires an absolute executable and strings")
    if type(cap_bytes) is not int or not 0 <= cap_bytes <= MAX_CAP_BYTES:
        raise ValueError("invalid aggregate output cap")
    paths = (stdout_path, stderr_path, result_path)
    if len({os.fspath(path) for path in paths}) != len(paths):
        raise ValueError("output and result paths must differ")
    parents = []
    raw_files = {}
    process = None
    interrupted = [None]
    previous_handlers = {}

    def on_interrupt(signum, _frame):
        interrupted[0] = signal.Signals(signum).name

    try:
        for path in paths:
            parents.append(_parent_fd(path))
        for directory, name in parents:
            try:
                os.stat(name, dir_fd=directory, follow_symlinks=False)
            except FileNotFoundError:
                continue
            raise FileExistsError(f"output path already exists: {name}")
        for label, (directory, name) in zip(("stdout", "stderr"), parents):
            raw_files[label] = _new_file(directory, name)
        for signum in HANDLED_SIGNALS:
            previous_handlers[signum] = signal.signal(signum, on_interrupt)
        failure = None
        observed = [0]
        try:
            process = subprocess.Popen(argv, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                       start_new_session=True)
            failure = _capture(process, raw_files, cap_bytes, interrupted, observed)
            if failure is not None:
                _stop_group(process)
            else:
                failure = _wait_child(process, interrupted)
        except OSError:
            if process is None:
                failure = "launch_error"
            else:
                failure = "io_error"
                _stop_group(process)
        for fd in raw_files.values():
            os.fsync(fd)
        for directory, _ in parents[:2]:
            os.fsync(directory)
        measured = {name: _measure(fd) for name, fd in raw_files.items()}
        sizes = {name: item[0] for name, item in measured.items()}
        if failure is None and interrupted[0] is not None:
            failure = "interrupted"
        returncode = None if process is None else process.returncode
        if failure is None and returncode != 0:
            failure = "child_signal" if returncode < 0 else "child_exit"
        result = {
            "schema": "proof-output-limit/v1",
            "success": failure is None,
            "failure_category": failure,
            "interrupt_signal": interrupted[0],
            "cap_bytes": cap_bytes,
            "observed_bytes": observed[0],
            "retained_bytes": sum(sizes.values()),
            "streams_complete": failure is None or failure in ("child_exit", "child_signal"),
            "child_pid": None if process is None else process.pid,
            "child_returncode": returncode,
            "child_signal": -returncode if returncode is not None and returncode < 0 else None,
            "stdout": {"bytes": sizes["stdout"], "sha256": measured["stdout"][1]},
            "stderr": {"bytes": sizes["stderr"], "sha256": measured["stderr"][1]},
        }
        return _publish_marker(*parents[2], result, interrupted)
    finally:
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)
        if process is not None and process.returncode is None:
            _stop_group(process)
        if process is not None:
            for stream in (process.stdout, process.stderr):
                if stream is not None:
                    stream.close()
        for fd in raw_files.values():
            os.close(fd)
        for directory, _ in parents:
            os.close(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stdout", required=True)
    parser.add_argument("--stderr", required=True)
    parser.add_argument("--result", required=True)
    parser.add_argument("--cap-bytes", type=int, required=True)
    parser.add_argument("argv", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    argv = args.argv[1:] if args.argv[:1] == ["--"] else args.argv
    try:
        result = run(argv, args.stdout, args.stderr, args.result, args.cap_bytes)
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"proof output capture failed: {exc}", file=sys.stderr)
        return 2
    return 0 if result["success"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
