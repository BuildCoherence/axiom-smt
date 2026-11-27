import errno
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import alter


HERE = Path(__file__).resolve().parent
FAKE_CARGO = '''#!/usr/bin/env python3
import os
from pathlib import Path
import subprocess
import sys
import time
value = Path("src/case.rs").read_bytes()
if value.startswith(b"block"):
    child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(300)"])
    Path(os.environ["READY"]).write_text(str(child.pid))
    time.sleep(300)
if value.startswith(b"compile"):
    print("error[E0308]: mismatched types")
    print("error: could not compile fixture")
    sys.exit(101)
if value.startswith(b"abort"):
    sys.exit(9)
if value.startswith(b"zero"):
    print("test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 3 filtered out")
    sys.exit(0)
if value.startswith(b"red"):
    print("test tests::observes_property ... FAILED")
    print("test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out")
    sys.exit(101)
print("test tests::observes_property ... ok")
print("test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out")
'''


class AlterTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="gate-alter-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.tree = self.root / "tree"
        self.crate = self.tree / "crates/axiom-smt"
        (self.crate / "src").mkdir(parents=True)
        self.path = self.crate / "src/case.rs"
        self.original = b"original();\r\nsecond();\r\n"
        self.path.write_bytes(self.original)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        cargo = self.bin / "cargo"
        cargo.write_text(FAKE_CARGO)
        cargo.chmod(0o755)
        self.spec = self.root / "spec.json"
        self.out = self.root / "out"
        self.ready = self.root / "ready"
        self.env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ["PATH"],
                        READY=str(self.ready), PYTHONDONTWRITEBYTECODE="1")
        self.marker = self.crate / alter.MARKER

    def write_spec(self, replacement, **changes):
        spec = {"feature_args": "--no-default-features --lib", "mutants": [
            {"name": "one", "file": "src/case.rs", "line": 1,
             "expect": "original();", "replace": replacement, "filter": "observes_property"}]}
        spec.update(changes)
        self.spec.write_text(json.dumps(spec))
        return spec

    def command(self, *extra):
        return [sys.executable, "-B", str(HERE / "alter.py"), str(self.tree),
                str(self.spec), "--out", str(self.out), *extra]

    def run_alter(self, *extra):
        return subprocess.run(self.command(*extra), env=self.env, capture_output=True,
                              text=True, timeout=15)

    def assert_restored(self):
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(list(self.crate.glob(alter.MARKER + "*")), [])

    def rows(self):
        return json.loads((self.out / "summary.json").read_text())

    def test_restores_after_red_and_reports_failing_names(self):
        self.write_spec("red();")
        result = self.run_alter()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.rows()[0]["status"], "red")
        self.assertEqual(self.rows()[0]["names"], ["tests::observes_property"])
        self.assert_restored()

    def test_restores_after_survivor_and_exits_nonzero(self):
        self.write_spec("survivor();")
        result = self.run_alter()
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.rows()[0]["status"], "survives")
        self.assert_restored()

    def test_restores_after_compile_error_and_does_not_call_it_red(self):
        self.write_spec("compile();")
        result = self.run_alter()
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.rows()[0]["status"], "does-not-compile")
        self.assert_restored()

    def interrupt_run(self, signum):
        self.write_spec("block();")
        process = subprocess.Popen(self.command(), env=self.env, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=True)
        self.addCleanup(lambda: process.poll() is None and process.kill())
        deadline = time.monotonic() + 10
        while not self.ready.exists() and time.monotonic() < deadline and process.poll() is None:
            time.sleep(0.01)
        self.assertTrue(self.ready.exists(), "cargo did not reach the applied alteration")
        child_pid = int(self.ready.read_text())
        group = os.getpgid(child_pid)

        def stop_test_group():
            try:
                os.killpg(group, signal.SIGKILL)
            except ProcessLookupError:
                pass

        self.addCleanup(stop_test_group)
        self.assertEqual(self.path.read_bytes().splitlines()[0], b"block();")
        record = json.loads(self.marker.read_text())
        self.assertEqual((self.crate / record["backup"]).read_bytes(), self.original)
        process.send_signal(signum)
        stdout, stderr = process.communicate(timeout=10)
        self.assertEqual(process.returncode, 128 + signum, stdout + stderr)
        self.assert_restored()
        proc = Path("/proc") / str(child_pid) / "stat"
        deadline = time.monotonic() + 2
        while proc.exists() and proc.read_text().split()[2] != "Z" and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(not proc.exists() or proc.read_text().split()[2] == "Z",
                        "test descendant is still running after source restoration")

    def test_sigterm_mid_run_restores_bytes_and_stops_child(self):
        self.interrupt_run(signal.SIGTERM)

    def test_sigint_mid_run_restores_bytes_and_stops_child(self):
        self.interrupt_run(signal.SIGINT)

    def test_stale_marker_refuses_before_running_or_writing(self):
        self.write_spec("red();")
        self.marker.write_bytes(b"stale")
        result = self.run_alter()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("stale", result.stderr)
        self.assertFalse(self.out.exists())
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(self.marker.read_bytes(), b"stale")

    def test_restore_mode_restores_saved_bytes_and_removes_marker(self):
        self.write_spec("red();")
        backup = self.crate / (alter.MARKER + ".original")
        backup.write_bytes(self.original)
        self.path.write_bytes(b"left altered\n")
        self.marker.write_text(json.dumps({"file": "src/case.rs", "backup": backup.name,
                                           "sha256": alter.digest(backup)}))
        result = self.run_alter("--restore")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_restored()

    def test_missing_expected_text_preflights_every_row_before_writes(self):
        spec = self.write_spec("red();")
        bad = dict(spec["mutants"][0], name="missing", expect="absent")
        spec["mutants"].append(bad)
        self.spec.write_text(json.dumps(spec))
        result = self.run_alter()
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(self.rows()[0]["status"], "text-mismatch")
        self.assertFalse((self.out / "baseline.log").exists())
        self.assertFalse((self.out / "alter-1.log").exists())
        self.assert_restored()

    def test_each_alteration_is_applied_alone(self):
        spec = self.write_spec("red();")
        spec["mutants"].append(dict(spec["mutants"][0], name="two"))
        self.spec.write_text(json.dumps(spec))
        result = self.run_alter()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([row["status"] for row in self.rows()], ["red", "red"])
        self.assert_restored()

    def test_abnormal_or_empty_test_run_never_survives(self):
        for replacement in ("abort();", "zero();"):
            with self.subTest(replacement=replacement):
                self.write_spec(replacement)
                result = self.run_alter()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("did not produce a test verdict", result.stderr)
                self.assertNotIn("survives", result.stdout)
                self.assert_restored()

    def test_timeout_restores_before_reporting_missing_test_verdict(self):
        self.write_spec("block();")
        result = self.run_alter("--timeout", "2")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("rc=124", result.stderr)
        self.assertIn("timed out", (self.out / "alter-1.log").read_text())
        self.assert_restored()

    def test_backup_failure_leaves_source_unwritten_and_cleans_marker(self):
        spec = self.write_spec("red();")
        item = alter.prepare(self.crate, spec)[0][0]
        os.utime(self.path, (100, 100))
        before = self.path.stat().st_mtime_ns
        with patch.object(alter.os, "fsync", side_effect=OSError(errno.ENOSPC, "disk full")):
            with self.assertRaises(OSError):
                alter.apply_one(self.crate, item, lambda: (0, ""))
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(self.path.stat().st_mtime_ns, before)
        self.assertEqual(list(self.crate.glob(alter.MARKER + "*")), [])


if __name__ == "__main__":
    unittest.main()
