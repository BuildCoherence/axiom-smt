import errno
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock


WRAPPER = Path(__file__).with_name("proof_output_limit.py")
SPEC = importlib.util.spec_from_file_location("proof_output_limit", WRAPPER)
LIMIT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(LIMIT)


class ProofOutputLimitTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="proof-output-limit-test-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.stdout = self.root / "stdout.raw"
        self.stderr = self.root / "stderr.raw"
        self.marker = self.root / "result.json"

    def command(self, child, cap=100_000):
        return [sys.executable, str(WRAPPER), "--stdout", str(self.stdout),
                "--stderr", str(self.stderr), "--result", str(self.marker),
                "--cap-bytes", str(cap), "--", *child]

    def run_child(self, code, cap=100_000):
        process = subprocess.run(self.command([sys.executable, "-c", code], cap),
                                 capture_output=True, timeout=10)
        return process, json.loads(self.marker.read_text())

    def assert_raw(self, result, stream, expected):
        self.assertEqual(getattr(self, stream).read_bytes(), expected)
        self.assertEqual(result[stream], {"bytes": len(expected),
                                          "sha256": hashlib.sha256(expected).hexdigest()})

    def test_fast_exit_preserves_both_streams_exactly(self):
        code = ("import os; os.write(1,b'\\x00out\\xff'); "
                "os.write(2,b'err\\x00\\xfe'); os.write(1,b'!')")
        process, result = self.run_child(code)
        self.assertEqual(process.returncode, 0)
        self.assertTrue(result["success"])
        self.assertIsNone(result["failure_category"])
        self.assertTrue(result["streams_complete"])
        self.assert_raw(result, "stdout", b"\x00out\xff!")
        self.assert_raw(result, "stderr", b"err\x00\xfe")
        self.assertEqual(result["retained_bytes"], 11)

    def test_aggregate_cap_detects_one_extra_byte(self):
        code = ("import os,time; os.write(1,b'abc'); time.sleep(.05); "
                "os.write(2,b'def')")
        process, result = self.run_child(code, cap=5)
        self.assertNotEqual(process.returncode, 0)
        self.assertFalse(result["success"])
        self.assertEqual(result["failure_category"], "output_cap")
        self.assertEqual(result["retained_bytes"], 5)
        self.assertEqual(result["observed_bytes"], 6)
        self.assertFalse(result["streams_complete"])
        self.assert_raw(result, "stdout", b"abc")
        self.assert_raw(result, "stderr", b"de")

    def test_drains_busy_stdout_while_stderr_is_idle(self):
        code = "import os; os.write(1,b'x'*1_000_000); os.write(2,b'err')"
        process, result = self.run_child(code, cap=1_000_003)
        self.assertEqual(process.returncode, 0)
        self.assertTrue(result["success"])
        self.assert_raw(result, "stdout", b"x" * 1_000_000)
        self.assert_raw(result, "stderr", b"err")

    def test_fast_oversized_output_stops_at_cap(self):
        code = "import os; os.write(1,b'x'*2_000_000)"
        process, result = self.run_child(code, cap=32_768)
        self.assertNotEqual(process.returncode, 0)
        self.assertEqual(result["failure_category"], "output_cap")
        self.assertFalse(result["success"])
        self.assertEqual(result["retained_bytes"], 32_768)
        self.assertGreater(result["observed_bytes"], 32_768)
        self.assert_raw(result, "stdout", b"x" * 32_768)
        self.assert_raw(result, "stderr", b"")

    def test_nonzero_exit_and_child_signal_are_failures(self):
        cases = (
            ("import os,sys; os.write(1,b'no'); sys.exit(7)", "child_exit", 7),
            ("import os,signal; os.write(2,b'bad'); "
             "os.kill(os.getpid(),signal.SIGTERM)", "child_signal", -signal.SIGTERM),
        )
        for code, category, returncode in cases:
            with self.subTest(category=category):
                process, result = self.run_child(code)
                self.assertNotEqual(process.returncode, 0)
                self.assertFalse(result["success"])
                self.assertEqual(result["failure_category"], category)
                self.assertEqual(result["child_returncode"], returncode)
                self.assertTrue(result["streams_complete"])
                self.stdout.unlink()
                self.stderr.unlink()
                self.marker.unlink()

    def test_external_stop_kills_owned_child_and_records_failure(self):
        code = ("import os,time; os.write(1,str(os.getpid()).encode()+b'\\n'); "
                "time.sleep(30)")
        wrapper = subprocess.Popen(self.command([sys.executable, "-c", code]),
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(lambda: wrapper.kill() if wrapper.poll() is None else None)
        until = time.monotonic() + 5
        while (not self.stdout.exists() or b"\n" not in self.stdout.read_bytes()) and time.monotonic() < until:
            time.sleep(.01)
        self.assertIn(b"\n", self.stdout.read_bytes())
        child_pid = int(self.stdout.read_bytes().strip())
        wrapper.send_signal(signal.SIGTERM)
        wrapper.communicate(timeout=5)
        result = json.loads(self.marker.read_text())
        self.assertNotEqual(wrapper.returncode, 0)
        self.assertEqual(result["failure_category"], "interrupted")
        self.assertEqual(result["interrupt_signal"], "SIGTERM")
        self.assertFalse(result["success"])
        with self.assertRaises(ProcessLookupError):
            os.kill(child_pid, 0)

    def test_external_stop_after_pipes_close_still_stops_child(self):
        code = ("import os,time; os.close(1); os.close(2); time.sleep(30)")
        wrapper = subprocess.Popen(self.command([sys.executable, "-c", code]),
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(lambda: wrapper.kill() if wrapper.poll() is None else None)
        until = time.monotonic() + 5
        while not self.stdout.exists() and time.monotonic() < until:
            time.sleep(.01)
        self.assertTrue(self.stdout.exists())
        time.sleep(.1)
        wrapper.send_signal(signal.SIGTERM)
        wrapper.communicate(timeout=5)
        result = json.loads(self.marker.read_text())
        self.assertNotEqual(wrapper.returncode, 0)
        self.assertEqual(result["failure_category"], "interrupted")
        self.assertFalse(result["success"])

    def test_rejects_unsafe_paths_before_child_launch(self):
        sentinel = self.root / "launched"
        linked = self.root / "link"
        linked.symlink_to(self.root, target_is_directory=True)
        command = self.command([sys.executable, "-c",
                                f"from pathlib import Path; Path({str(sentinel)!r}).touch()"])
        command[command.index(str(self.stdout))] = str(linked / "stdout.raw")
        process = subprocess.run(command, capture_output=True, timeout=5)
        self.assertNotEqual(process.returncode, 0)
        self.assertFalse(sentinel.exists())
        self.assertFalse(self.marker.exists())
        self.assertFalse(self.stdout.exists())

    def test_rejects_existing_output_symlink_before_child_launch(self):
        sentinel = self.root / "launched"
        self.stdout.symlink_to(self.root / "target")
        process = subprocess.run(self.command([sys.executable, "-c",
                            f"from pathlib import Path; Path({str(sentinel)!r}).touch()"]),
                                 capture_output=True, timeout=5)
        self.assertNotEqual(process.returncode, 0)
        self.assertFalse(sentinel.exists())
        self.assertFalse(self.marker.exists())
        self.assertFalse((self.root / "target").exists())

    def test_failed_exec_records_empty_files_and_no_success(self):
        process = subprocess.run(self.command([str(self.root / "missing-executable")]),
                                 capture_output=True, timeout=5)
        result = json.loads(self.marker.read_text())
        self.assertNotEqual(process.returncode, 0)
        self.assertEqual(result["failure_category"], "launch_error")
        self.assertFalse(result["success"])
        self.assert_raw(result, "stdout", b"")
        self.assert_raw(result, "stderr", b"")

    def test_partial_raw_write_error_reports_retained_bytes(self):
        original_write = os.write

        def partial_write(fd, data):
            if data == b"abcd":
                return original_write(fd, data[:2])
            if data == b"cd":
                raise OSError(errno.ENOSPC, "injected full filesystem")
            return original_write(fd, data)

        with mock.patch.object(LIMIT.os, "write", side_effect=partial_write):
            result = LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'abcd')"],
                               self.stdout, self.stderr, self.marker, 100_000)
        self.assertFalse(result["success"])
        self.assertEqual(result["failure_category"], "io_error")
        self.assertEqual(result["observed_bytes"], 4)
        self.assertEqual(result["retained_bytes"], 2)
        self.assert_raw(result, "stdout", b"ab")
        self.assert_raw(result, "stderr", b"")
        self.assertEqual(json.loads(self.marker.read_text()), result)

    def test_signal_during_marker_fsync_records_interruption(self):
        original_fsync = os.fsync
        previous_handler = signal.signal(signal.SIGTERM, lambda *_: None)
        injected = False

        def interrupt_publication(fd):
            nonlocal injected
            if (not injected and
                    os.readlink(f"/proc/self/fd/{fd}").startswith(str(self.root / LIMIT.TEMP_PREFIX))):
                injected = True
                os.kill(os.getpid(), signal.SIGTERM)
            return original_fsync(fd)

        try:
            with mock.patch.object(LIMIT.os, "fsync", side_effect=interrupt_publication):
                result = LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'data')"],
                                   self.stdout, self.stderr, self.marker, 100_000)
        finally:
            signal.signal(signal.SIGTERM, previous_handler)
        self.assertTrue(injected)
        self.assertFalse(result["success"])
        self.assertEqual(result["failure_category"], "interrupted")
        self.assertEqual(result["interrupt_signal"], "SIGTERM")
        self.assertFalse(result["streams_complete"])
        self.assert_raw(result, "stdout", b"data")
        self.assertEqual(json.loads(self.marker.read_text()), result)

    def test_marker_fsync_failure_leaves_no_result(self):
        original_fsync = os.fsync
        injected = False

        def fail_marker_sync(fd):
            nonlocal injected
            if os.readlink(f"/proc/self/fd/{fd}").startswith(str(self.root / LIMIT.TEMP_PREFIX)):
                injected = True
                raise OSError(errno.EIO, "injected marker sync failure")
            return original_fsync(fd)

        with mock.patch.object(LIMIT.os, "fsync", side_effect=fail_marker_sync):
            with self.assertRaises(OSError):
                LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'data')"],
                          self.stdout, self.stderr, self.marker, 100_000)
        self.assertTrue(injected)
        self.assertFalse(self.marker.exists())
        self.assertEqual(list(self.root.glob(f"{LIMIT.TEMP_PREFIX}*.tmp")), [])

    def test_parent_fsync_failure_removes_published_result(self):
        original_fsync = os.fsync
        injected = False

        def fail_parent_sync(fd):
            nonlocal injected
            if self.marker.exists() and not injected:
                injected = True
                raise OSError(errno.EIO, "injected parent sync failure")
            return original_fsync(fd)

        with mock.patch.object(LIMIT.os, "fsync", side_effect=fail_parent_sync):
            with self.assertRaises(OSError):
                LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'data')"],
                          self.stdout, self.stderr, self.marker, 100_000)
        self.assertTrue(injected)
        self.assertFalse(self.marker.exists())
        self.assertEqual(list(self.root.glob(f"{LIMIT.TEMP_PREFIX}*.tmp")), [])

    def test_stop_during_marker_close_records_interruption(self):
        original_close = os.close
        previous_handler = signal.signal(signal.SIGTERM, lambda *_: None)
        injected = False

        def interrupt_marker_close(fd):
            nonlocal injected
            marker = os.readlink(f"/proc/self/fd/{fd}")
            original_close(fd)
            if not injected and marker.startswith(str(self.root / LIMIT.TEMP_PREFIX)):
                injected = True
                os.kill(os.getpid(), signal.SIGTERM)

        try:
            with mock.patch.object(LIMIT.os, "close", side_effect=interrupt_marker_close):
                result = LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'data')"],
                                   self.stdout, self.stderr, self.marker, 100_000)
        finally:
            signal.signal(signal.SIGTERM, previous_handler)
        self.assertTrue(injected)
        self.assertFalse(result["success"])
        self.assertEqual(result["failure_category"], "interrupted")
        self.assertEqual(result["interrupt_signal"], "SIGTERM")
        self.assertEqual(json.loads(self.marker.read_text()), result)

    def test_stop_during_parent_sync_replaces_success_with_interruption(self):
        original_fsync = os.fsync
        previous_handler = signal.signal(signal.SIGTERM, lambda *_: None)
        injected = False

        def interrupt_parent_sync(fd):
            nonlocal injected
            if self.marker.exists() and not injected:
                injected = True
                os.kill(os.getpid(), signal.SIGTERM)
            return original_fsync(fd)

        try:
            with mock.patch.object(LIMIT.os, "fsync", side_effect=interrupt_parent_sync):
                result = LIMIT.run([sys.executable, "-c", "import os; os.write(1,b'data')"],
                                   self.stdout, self.stderr, self.marker, 100_000)
        finally:
            signal.signal(signal.SIGTERM, previous_handler)
        self.assertTrue(injected)
        self.assertFalse(result["success"])
        self.assertEqual(result["failure_category"], "interrupted")
        self.assertEqual(result["interrupt_signal"], "SIGTERM")
        self.assertEqual(json.loads(self.marker.read_text()), result)


if __name__ == "__main__":
    unittest.main()
