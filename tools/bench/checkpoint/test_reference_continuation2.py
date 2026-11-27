import errno
import json
import locations
import os
from pathlib import Path
import shlex
import sys
import tempfile
import unittest
from unittest import mock

import reference_continuation2 as driver
import run


class Continuation2Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(driver.selection.FROZEN.read_text()))
        cls.rows = cls.frozen["reference_job"]["requests"]

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="reference-continuation2-test-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scope = self.root / "scope"
        self.scope.mkdir()
        (self.scope / "cgroup.events").write_text("populated 1\n")
        (self.scope / "cgroup.threads").write_text("")
        self.row = self.rows[75]

    def child(self, name, threads=""):
        path = self.scope / name
        path.mkdir()
        (path / "cgroup.threads").write_text(threads)
        return path

    def test_child_scandir_loss_restarts_at_root_and_finds_migrated_parent_tid(self):
        child = self.child("benchmark_child", "123\n")
        original = os.scandir
        calls = []

        def scan(path):
            calls.append(Path(path))
            if Path(path) == child:
                (child / "cgroup.threads").unlink()
                child.rmdir()
                (self.scope / "cgroup.threads").write_text("123\n")
                raise OSError(errno.ENOENT, "vanished", str(child))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=scan):
            tids = driver.owned_threads(self.scope)
        self.assertEqual(tids, [123])
        self.assertEqual(calls.count(self.scope), 2)
        with mock.patch.object(driver.os, "sched_getaffinity", return_value=set(driver.CORES)) as affinity:
            self.assertEqual(driver.thread_affinity(tids[0], self.scope), driver.CORES)
            affinity.assert_called_once_with(123)

    def test_child_threads_loss_restarts_and_finds_tid_in_earlier_sibling(self):
        child = self.child("benchmark_child", "123\n")
        sibling = self.child("benchmark_earlier", "")
        original = Path.read_text
        original_scan = os.scandir
        reads = []

        class Entries(list):
            def __enter__(self):
                return self

            def __exit__(self, *_):
                return False

        def scan(path):
            entries = original_scan(path)
            if Path(path) == self.scope:
                with entries:
                    ordered = sorted(entries, key=lambda entry: 0 if entry.name == child.name else 1)
                return Entries(ordered)
            return entries

        def read(path, *args, **kwargs):
            reads.append(path)
            if path == child / "cgroup.threads":
                (child / "cgroup.threads").unlink()
                child.rmdir()
                (sibling / "cgroup.threads").write_text("123\n")
                raise OSError(errno.ENODEV, "vanished", str(path))
            return original(path, *args, **kwargs)

        with (mock.patch.object(Path, "read_text", autospec=True, side_effect=read),
              mock.patch.object(driver.os, "scandir", side_effect=scan)):
            tids = driver.owned_threads(self.scope)
        self.assertEqual(tids, [123])
        self.assertGreaterEqual(reads.count(sibling / "cgroup.threads"), 2)

    def test_extant_child_unrelated_path_and_other_errno_fail_closed(self):
        child = self.child("benchmark_child", "123\n")
        original = os.scandir
        for number, filename in ((errno.ENOENT, str(child)),
                                 (errno.ENODEV, str(self.root / "unrelated")),
                                 (errno.EACCES, str(child)), (errno.EIO, str(child))):
            with self.subTest(number=number, filename=filename):
                def scan(path):
                    if Path(path) == child:
                        raise OSError(number, "error", filename)
                    return original(path)

                with mock.patch.object(driver.os, "scandir", side_effect=scan):
                    with self.assertRaises(OSError) as raised:
                        driver.owned_threads(self.scope)
                self.assertEqual(raised.exception.errno, number)

    def test_root_error_and_unreadable_root_fail_closed(self):
        child = self.child("benchmark_child")
        original = os.scandir

        def root_failure(path):
            if Path(path) == self.scope:
                raise OSError(errno.ENOENT, "root failed", str(path))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=root_failure):
            with self.assertRaises(OSError):
                driver.owned_threads(self.scope)
        original_read = Path.read_text

        def unreadable(path, *args, **kwargs):
            if path == self.scope / "cgroup.events":
                raise OSError(errno.EACCES, "root unreadable", str(path))
            return original_read(path, *args, **kwargs)

        def child_failure(path):
            if Path(path) == child:
                (child / "cgroup.threads").unlink()
                child.rmdir()
                raise OSError(errno.ENOENT, "child gone", str(path))
            return original(path)

        with (mock.patch.object(driver.os, "scandir", side_effect=child_failure),
              mock.patch.object(Path, "read_text", autospec=True, side_effect=unreadable)):
            with self.assertRaises(OSError):
                driver.owned_threads(self.scope)

    def test_child_and_entire_root_disappear_during_scan(self):
        child = self.child("benchmark_child")
        original = os.scandir

        def scan(path):
            if Path(path) == child:
                (child / "cgroup.threads").unlink()
                child.rmdir()
                (self.scope / "cgroup.events").unlink()
                (self.scope / "cgroup.threads").unlink()
                self.scope.rmdir()
                raise OSError(errno.ENOENT, "child gone", str(child))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=scan):
            self.assertEqual(driver.owned_threads(self.scope), [])
        self.assertFalse(self.scope.exists())

    def test_child_absent_but_root_stat_error_while_populated_fails(self):
        child = self.child("benchmark_child")
        original_scan = os.scandir
        original_lstat = Path.lstat
        first_root_stat = True

        def scan(path):
            if Path(path) == child:
                (child / "cgroup.threads").unlink()
                child.rmdir()
                raise OSError(errno.ENOENT, "child gone", str(child))
            return original_scan(path)

        def stat_path(path, *args, **kwargs):
            nonlocal first_root_stat
            if path == self.scope:
                if first_root_stat:
                    first_root_stat = False
                else:
                    raise OSError(errno.ENODEV, "root stat failed", str(path))
            return original_lstat(path, *args, **kwargs)

        with (mock.patch.object(driver.os, "scandir", side_effect=scan),
              mock.patch.object(Path, "lstat", autospec=True, side_effect=stat_path)):
            with self.assertRaises(OSError) as raised:
                driver.owned_threads(self.scope)
        self.assertEqual(raised.exception.filename, str(self.scope))

    def test_repeated_child_churn_exhausts_finite_retry_bound(self):
        child = self.child("benchmark_child")
        original = os.scandir
        calls = 0

        def churn(path):
            nonlocal calls
            if Path(path) == self.scope:
                if not child.exists():
                    child.mkdir()
                    (child / "cgroup.threads").write_text("")
                calls += 1
            if Path(path) == child:
                (child / "cgroup.threads").unlink()
                child.rmdir()
                raise OSError(errno.ENOENT, "vanished", str(path))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=churn):
            with self.assertRaises(OSError) as raised:
                driver.owned_threads(self.scope)
        self.assertEqual(calls, driver.MAX_CHILD_SCAN_RETRIES + 1)
        self.assertEqual(raised.exception.filename, str(child))

    def test_malformed_threads_link_and_wrong_affinity_fail(self):
        child = self.child("benchmark_child", "bad\n")
        with self.assertRaisesRegex(ValueError, "malformed cgroup.threads"):
            driver.owned_threads(self.scope)
        (child / "cgroup.threads").write_text("123\n")
        (self.scope / "linked").symlink_to(child, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "linked cgroup entry"):
            driver.owned_threads(self.scope)
        (self.scope / "linked").unlink()
        with mock.patch.object(driver.os, "sched_getaffinity", return_value={0}):
            self.assertNotEqual(driver.thread_affinity(123, self.scope), driver.CORES)

    def test_direntry_metadata_error_is_not_treated_as_child_loss(self):
        class Entry:
            path = str(self.scope / "benchmark_unknown")
            name = "benchmark_unknown"

            def is_symlink(self):
                return False

            def is_dir(self, **_):
                raise OSError(errno.ENOENT, "metadata vanished", self.path)

        class Entries(list):
            def __enter__(self):
                return self

            def __exit__(self, *_):
                return False

        with mock.patch.object(driver.os, "scandir", return_value=Entries([Entry()])):
            with self.assertRaises(OSError):
                driver.owned_threads(self.scope)
        with mock.patch.object(Entry, "is_dir", return_value=False):
            with mock.patch.object(driver.os, "scandir", return_value=Entries([Entry()])):
                with self.assertRaisesRegex(RuntimeError, "unidentified benchmark cgroup entry"):
                    driver.owned_threads(self.scope)

    def test_child_loss_with_rebound_root_fails(self):
        child = self.child("benchmark_child")
        original = os.scandir

        def scan(path):
            if Path(path) == child:
                self.scope.rename(self.root / "old-scope")
                self.scope.mkdir()
                (self.scope / "cgroup.events").write_text("populated 1\n")
                (self.scope / "cgroup.threads").write_text("")
                raise OSError(errno.ENOENT, "child gone", str(child))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=scan):
            with self.assertRaisesRegex(RuntimeError, "owned scope identity changed"):
                driver.owned_threads(self.scope)

    def test_child_threads_error_while_extant_fails(self):
        child = self.child("benchmark_child", "123\n")
        original = Path.read_text

        def read(path, *args, **kwargs):
            if path == child / "cgroup.threads":
                raise OSError(errno.ENODEV, "unreadable", str(path))
            return original(path, *args, **kwargs)

        with mock.patch.object(Path, "read_text", autospec=True, side_effect=read):
            with self.assertRaises(OSError):
                driver.owned_threads(self.scope)

    def test_packet_and_live_archives_exact(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, frozen = driver.packet_and_selection(reconstruct=False)
        self.assertEqual(packet["request_ids"], [r["request"]["run_id"] for r in self.rows[75:]])
        self.assertEqual((len(packet["prior_result_files"]), len(packet["prior_result_dirs"])), (900, 71))
        report = driver.joint_audit(packet, frozen)
        self.assertEqual(tuple(len(report[key]) for key in (
            "v1_finished", "v1_reserved_unfinished", "prior_finished",
            "prior_reserved_unfinished", "continuation_finished",
            "continuation_reserved_unfinished", "unstarted")), (5, 1, 68, 1, 40, 1, 156))
        self.assertEqual(report["unstarted"][0], "checkpoint-059-r1-cvc5")

    def test_packet_prior_archive_and_source_drift_rejected(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet = locations.resolve_paths(json.loads(driver.PACKET.read_text()))
        first = next(iter(packet["prior_result_files"]))
        packet["prior_result_files"][first]["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "prior archive files drift"):
            driver.verify_prior_archive(packet, self.frozen)
        with mock.patch.object(driver.selection, "FROZEN", self.root / "missing.json"):
            with self.assertRaises(OSError):
                driver.packet_and_selection(reconstruct=False)

    def test_spent_id_and_reserved_before_launch(self):
        output = self.root / driver.RESULTS_NAME
        (output / "requests").mkdir(parents=True)
        (output / "adapter-stdout").mkdir()
        run_dir = self.root / "runs" / self.row["request"]["run_id"]
        run_dir.mkdir(parents=True)
        row = json.loads(json.dumps(self.row))
        row["request"]["cwd"] = str(run_dir)
        row["request"]["env"]["TMPDIR"] = str(run_dir)
        row["request"]["output_dir"] = str(self.root / "results")
        with mock.patch.object(driver.subprocess, "Popen", side_effect=KeyboardInterrupt) as launch:
            observation = driver.execute_one(row, self.root, driver.time.monotonic() + 100,
                                             self.frozen["reference_job"])
        launch.assert_called_once()
        self.assertFalse(observation["valid_envelope"])
        self.assertEqual(driver.ledger_rows(output / "attempts.jsonl")[0]["state"], "reserved")
        with mock.patch.object(driver.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(RuntimeError, "spent run ID"):
                driver.execute_one(row, self.root, driver.time.monotonic() + 100,
                                   self.frozen["reference_job"])
            launch.assert_not_called()
        old = json.loads(json.dumps(self.rows[74]))
        old["ordinal"] = 76
        prior_output = self.root / "results-continuation"
        prior_output.mkdir()
        driver.append_fsync(prior_output / "attempts.jsonl", {
            "state": "reserved", "run_id": old["request"]["run_id"], "ordinal": 75})
        with mock.patch.object(driver.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(RuntimeError, "spent run ID"):
                driver.execute_one(old, self.root, driver.time.monotonic() + 100,
                                   self.frozen["reference_job"])
            launch.assert_not_called()

    def test_occupied_output_rejected_before_launch(self):
        (self.root / driver.RESULTS_NAME).symlink_to(self.scope, target_is_directory=True)
        with (mock.patch.object(driver, "packet_and_selection", return_value=({}, self.frozen)),
              mock.patch.object(driver, "verify_static_pins"),
              mock.patch.object(driver, "verify_prepared_inputs", return_value=self.root),
              mock.patch.object(driver.subprocess, "Popen") as launch):
            with self.assertRaisesRegex(RuntimeError, "already exists"):
                driver.preflight()
            launch.assert_not_called()

    def test_linked_nested_output_rejected(self):
        output = self.root / driver.RESULTS_NAME
        (output / "held").mkdir(parents=True)
        (output / "requests").symlink_to(output / "held", target_is_directory=True)
        (output / "adapter-stdout").mkdir()
        cwd = self.root / "runs" / self.row["request"]["run_id"]
        cwd.mkdir(parents=True)
        req = dict(self.row["request"], cwd=str(cwd))
        with self.assertRaisesRegex(RuntimeError, "linked directory"):
            driver.verify_output_paths(req, self.root)

    def test_invalid_envelope_accounting_header_affinity_and_cleanup(self):
        req = self.row["request"]
        run_id = req["run_id"]
        job_dir = self.root / driver.RESULTS_NAME / run_id
        job_dir.mkdir(parents=True)
        (self.root / driver.RESULTS_NAME / "adapter-stdout").mkdir()
        effective = driver.effective_request(req, self.root, self.frozen["reference_job"])
        launch_argv = [sys.executable, str(driver.BENCH / "exec_solver.py"), str(job_dir / "request.json")]
        runner = b"cputime=0.2s\nwalltime=0.3s\nmemory=100B\nreturnvalue=0\n"
        output = shlex.join(launch_argv).encode() + run.OUTPUT_SEPARATOR + b"sat\n"
        for name, path in driver.artifact_paths(self.root, run_id).items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"fixture")
        (job_dir / "request.json").write_text(json.dumps(effective))
        (job_dir / "runner.stdout").write_bytes(runner)
        (job_dir / "tool.output").write_bytes(output)
        clean = {"path": str(self.scope), "populated": False, "pids": []}
        result = {"run_id": run_id, "adapter_revision_sha256": self.frozen["reference_job"]["adapter_sha256"],
                  "solver_argv": effective["argv"], "solver_env": effective["env"],
                  "outcome": run.parse_result(runner, 0, output, launch_argv),
                  "supervisor": {"owned_cgroup": str(self.scope), "cgroup_identity_source": "runexec",
                                 "runner_returncode": 0, "cgroup_after_cleanup": clean,
                                 "survivor_process_group": None, "cleanup_errors": []}}
        observation = {"run_id": run_id, "ordinal": self.row["ordinal"],
                       "original_request": req, "effective_request": effective,
                       "result_path": str(job_dir / "result.json"), "outer_interruption": None,
                       "adapter_returncode": 0, "owned_cgroup": str(self.scope),
                       "cleanup": {"cleanup_failed": False, "cleanup_errors": [],
                                   "cgroup_after_cleanup": clean,
                                   "runexec_group_after_cleanup": False,
                                   "adapter_group_after_cleanup": False},
                       "affinity_ok": True, "affinity_samples": [{"tid": 123, "affinity": driver.CORES}]}
        affinity = {"expected_affinity": driver.CORES, "observed_affinity": driver.CORES,
                    "comparator_argv": req["argv"], "cgroup": "fake"}

        def valid():
            return driver.envelope_valid(self.row, self.root, self.frozen["reference_job"],
                                         observation, result, affinity)

        with mock.patch.object(run, "scope_from_membership", return_value=self.scope):
            self.assertTrue(valid())
            for path, content in ((job_dir / "runner.stdout", b"walltime=0.3s\nreturnvalue=0\n"),
                                  (job_dir / "tool.output", b"wrong header\nsat\n")):
                original = path.read_bytes()
                path.write_bytes(content)
                self.assertFalse(valid())
                path.write_bytes(original)
            result["supervisor"]["survivor_process_group"] = 123
            self.assertFalse(valid())
            result["supervisor"]["survivor_process_group"] = None
            observation["cleanup"]["cleanup_failed"] = True
            self.assertFalse(valid())
            observation["cleanup"]["cleanup_failed"] = False
            observation["affinity_samples"][0]["affinity"] = [0]
            self.assertFalse(valid())

    def test_three_ledger_audit_rejects_overlap(self):
        ids = [row["request"]["run_id"] for row in self.rows]
        v1 = {"scheduled": ids, "finished": ids[:5], "reserved_unfinished": ids[5:6]}
        prior = {"finished": ids[6:74], "reserved_unfinished": ids[74:75]}
        continuation = {"finished": [], "reserved_unfinished": [], "unstarted": ids[75:]}
        with (mock.patch.object(driver, "verify_v1_archive", return_value=v1),
              mock.patch.object(driver, "verify_prior_archive", return_value=prior),
              mock.patch.object(driver, "audit", return_value=continuation)):
            report = driver.joint_audit({}, self.frozen)
            self.assertEqual(len(report["unstarted"]), 197)
            prior["reserved_unfinished"] = ids[73:74]
            with self.assertRaisesRegex(RuntimeError, "partition contradiction"):
                driver.joint_audit({}, self.frozen)

    def test_batch_cutoff_before_reservation(self):
        fresh = self.root / "fresh"
        fresh.mkdir()
        ready = {"frozen": self.frozen, "root": fresh, "packet": {}, "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        with (mock.patch.object(driver, "verify_v1_archive"),
              mock.patch.object(driver, "verify_prior_archive"),
              mock.patch.object(driver, "joint_audit"),
              mock.patch.object(driver.time, "monotonic", side_effect=[0, 7166, 7166]),
              mock.patch.object(driver, "execute_one") as launch):
            summary = driver.execute(ready)
        launch.assert_not_called()
        self.assertEqual((summary["reason"], len(summary["unstarted"])), ("batch_budget", 197))
        self.assertFalse((fresh / driver.RESULTS_NAME / "attempts.jsonl").exists())


if __name__ == "__main__":
    unittest.main()
