import errno
import json
import locations
import os
from pathlib import Path
import shlex
import sys
import tempfile
import time
import unittest
from unittest import mock

import reference_continuation3 as driver
import run


class Continuation3Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(driver.selection.FROZEN.read_text()))
        cls.rows = cls.frozen["reference_job"]["requests"]

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="reference-continuation3-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.scope = self.root / "scope"
        self.scope.mkdir()
        (self.scope / "cgroup.events").write_text("populated 1\n")
        (self.scope / "cgroup.threads").write_text("123\n")
        self.row = self.rows[116]

    def test_exact_proc_cgroup_esrch_uses_bound_marker(self):
        target = Path("/proc/321/cgroup")
        original = Path.read_text

        def read(path, *args, **kwargs):
            if path == target:
                raise OSError(errno.ESRCH, "exited")
            return original(path, *args, **kwargs)

        with (mock.patch.object(driver, "direct_children", return_value=[321]),
              mock.patch.object(Path, "read_text", autospec=True, side_effect=read),
              mock.patch.object(driver, "marker_scope", return_value=(self.scope, {"pid": 322})) as marker):
            candidate, evidence = driver.scope_for(123, self.root / "tool.cgroup", {"pgid": 321}, None)
        self.assertEqual(candidate, self.scope)
        self.assertEqual(evidence, {"pid": 322})
        marker.assert_called_once()

    def test_absent_child_errno_only_and_unrelated_errors_propagate(self):
        for number in (errno.ENOENT, errno.ENODEV):
            with self.subTest(number=number):
                with (mock.patch.object(Path, "read_text", side_effect=OSError(number, "exited")),
                      mock.patch.object(driver, "definitely_absent", return_value=True)):
                    self.assertIsNone(driver.proc_membership(321))
                with (mock.patch.object(Path, "read_text", side_effect=OSError(number, "extant")),
                      mock.patch.object(driver, "definitely_absent", return_value=False)):
                    with self.assertRaises(OSError):
                        driver.proc_membership(321)
        for number in (errno.EPERM, errno.EIO):
            with self.subTest(number=number):
                with mock.patch.object(Path, "read_text", side_effect=OSError(number, "bad")):
                    with self.assertRaises(OSError) as raised:
                        driver.proc_membership(321)
                self.assertEqual(raised.exception.errno, number)

    def test_marker_initial_binding_requires_live_runner_and_membership(self):
        marker = self.root / "tool.cgroup"
        membership = "0::/user.slice/user-1004.slice/benchexec_demo.scope/benchmark_1\n"
        marker.write_text(json.dumps({"pid": 322, "membership": membership}))
        runner = {"pid": 321, "parent_pid": 123, "pgid": 321,
                  "session_id": 321, "start_ticks": 100}
        live = {"pid": 322, "parent_pid": 321, "pgid": 322,
                "session_id": 321, "start_ticks": 101}
        with (mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "proc_identity",
                                side_effect=lambda pid, **_: runner if pid == 321 else live),
              mock.patch.object(driver, "proc_membership", return_value=membership)):
            self.assertEqual(driver.marker_scope(marker, runner, None),
                             (self.scope, {"pid": 322, "membership": membership}))
            self.assertEqual(driver.marker_scope(marker, None, None), (None, None))
        with (mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "proc_identity", return_value=None)):
            self.assertEqual(driver.marker_scope(marker, runner, None), (None, None))
        with (mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "proc_identity", return_value=live),
              mock.patch.object(driver, "proc_membership", return_value="wrong")):
            with self.assertRaisesRegex(RuntimeError, "captured runner PID identity changed"):
                driver.marker_scope(marker, runner, None)
        with (mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "proc_identity",
                                side_effect=lambda pid, **_: runner if pid == 321 else live),
              mock.patch.object(driver, "proc_membership",
                                side_effect=lambda pid: "wrong" if pid == 322 else membership)):
            with self.assertRaisesRegex(RuntimeError, "membership differs from live process"):
                driver.marker_scope(marker, runner, None)
        with (mock.patch.object(driver.run, "scope_from_membership",
                                side_effect=lambda text: self.root / "foreign"
                                if text == "runner" else self.scope),
              mock.patch.object(driver, "proc_identity",
                                side_effect=lambda pid, **_: runner if pid == 321 else live),
              mock.patch.object(driver, "proc_membership",
                                side_effect=lambda pid: "runner" if pid == 321 else membership)):
            with self.assertRaisesRegex(RuntimeError, "scope memberships differ"):
                driver.marker_scope(marker, runner, None)

    def test_foreign_malformed_and_linked_marker_cannot_establish_scope(self):
        marker = self.root / "tool.cgroup"
        runner = {"pid": 321, "parent_pid": 123, "pgid": 321,
                  "session_id": 321, "start_ticks": 100}
        self.assertEqual(driver.marker_scope(marker, runner, None), (None, None))
        for value in ("{", json.dumps({"pid": True, "membership": "x"}),
                      json.dumps({"pid": 322}), json.dumps({"pid": -1, "membership": "x"})):
            marker.write_text(value)
            self.assertEqual(driver.marker_scope(marker, runner, None), (None, None))
        marker.unlink()
        marker.symlink_to(self.root / "other")
        with self.assertRaisesRegex(RuntimeError, "nonregular scope marker"):
            driver.marker_scope(marker, runner, None)
        marker.unlink()
        membership = "member"
        marker.write_text(json.dumps({"pid": 322, "membership": membership}))
        live = {"pid": 322, "parent_pid": 999, "pgid": 999,
                "session_id": 999, "start_ticks": 101}
        with (mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "proc_identity", return_value=live)):
            with self.assertRaisesRegex(RuntimeError, "outside captured runner child"):
                driver.marker_scope(marker, runner, None)

    def test_retained_scope_samples_live_tid_each_poll_and_rejects_wrong_affinity(self):
        samples = []
        with (mock.patch.object(driver, "owned_threads", return_value=[123]) as threads,
              mock.patch.object(driver, "thread_affinity", return_value=driver.CORES) as affinity):
            scope, failure = driver.accept_scope_sample(self.scope, None, samples)
        self.assertEqual((scope, failure), (self.scope, None))
        self.assertEqual(samples, [{"tid": 123, "affinity": driver.CORES}])
        threads.assert_called_once_with(self.scope)
        affinity.assert_called_once_with(123, self.scope)
        with (mock.patch.object(driver, "owned_threads", return_value=[123]),
              mock.patch.object(driver, "thread_affinity", return_value=[0])):
            self.assertEqual(driver.accept_scope_sample(self.scope, None, samples),
                             (self.scope, "invalid_affinity"))
        with mock.patch.object(driver, "owned_threads") as threads:
            self.assertEqual(driver.accept_scope_sample(self.scope, self.root / "foreign", []),
                             (self.scope, "scope_changed"))
            threads.assert_not_called()

    def test_retained_scope_unreadable_does_not_pass(self):
        original = os.scandir

        def blocked(path):
            if Path(path) == self.scope:
                raise OSError(errno.EACCES, "unreadable", str(path))
            return original(path)

        with mock.patch.object(driver.os, "scandir", side_effect=blocked):
            with self.assertRaises(OSError) as raised:
                driver.accept_scope_sample(self.scope, None, [])
        self.assertEqual(raised.exception.errno, errno.EACCES)

    def test_newly_observed_other_scope_rejected(self):
        with (mock.patch.object(driver, "direct_children", return_value=[321]),
              mock.patch.object(driver, "proc_membership", return_value="child"),
              mock.patch.object(driver.run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(driver, "marker_scope", return_value=(self.root / "foreign", {"pid": 322}))):
            with self.assertRaisesRegex(RuntimeError, "runner and shim scopes differ"):
                driver.scope_for(123, self.root / "tool.cgroup", {}, self.scope)

    def test_runner_exit_reads_are_narrow_and_other_errors_fail(self):
        for function, target in ((driver.proc_identity, Path("/proc/321/stat")),
                                 (lambda pid: driver.matching_runexec_child(pid, self.root),
                                  Path("/proc/321/cmdline")),
                                 (driver.direct_children, Path("/proc/321/task/321/children"))):
            with self.subTest(function=function.__name__):
                original = Path.read_text
                original_bytes = Path.read_bytes

                def text_read(path, *args, **kwargs):
                    if path == target:
                        raise OSError(errno.ESRCH, "exited")
                    return original(path, *args, **kwargs)

                def bytes_read(path, *args, **kwargs):
                    if path == target:
                        raise OSError(errno.ESRCH, "exited")
                    return original_bytes(path, *args, **kwargs)

                with (mock.patch.object(Path, "read_text", autospec=True, side_effect=text_read),
                      mock.patch.object(Path, "read_bytes", autospec=True, side_effect=bytes_read)):
                    self.assertIn(function(321), (None, False, []))

    def test_zombie_proc_stat_is_not_live_marker_evidence(self):
        fields = ["Z", "321", "322", "321"] + ["0"] * 15 + ["100"]
        raw = "322 (shim) " + " ".join(fields)
        target = Path("/proc/322/stat")
        original = Path.read_text

        def read(path, *args, **kwargs):
            return raw if path == target else original(path, *args, **kwargs)

        with mock.patch.object(Path, "read_text", autospec=True, side_effect=read):
            self.assertEqual(driver.proc_identity(322)["pid"], 322)
            self.assertIsNone(driver.proc_identity(322, require_live=True))

    def test_primary_interruption_survives_secondary_discovery_error(self):
        marker = self.root / "tool.cgroup"
        process = mock.Mock(pid=123)
        with (mock.patch.object(driver, "scope_for", side_effect=OSError(errno.EIO, "scope")),
              mock.patch.object(driver, "capture_runexec",
                                side_effect=OSError(errno.EIO, "runner"))):
            candidate, evidence, secondary = driver.final_scope_candidate(
                123, marker, None, None, "invalid_affinity")
            self.assertEqual((candidate, evidence), (None, None))
            self.assertEqual((secondary["operation"], secondary["errno"]),
                             ("post_interruption_scope", errno.EIO))
            identity, secondary = driver.final_runexec_identity(
                process, self.root, None, "invalid_affinity")
            self.assertIsNone(identity)
            self.assertEqual((secondary["operation"], secondary["errno"]),
                             ("post_interruption_runner", errno.EIO))
            with self.assertRaises(OSError):
                driver.final_scope_candidate(123, marker, None, None, None)
            with self.assertRaises(OSError):
                driver.final_runexec_identity(process, self.root, None, None)

    def test_four_ledger_partition_and_exact_packet(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, frozen = driver.packet_and_selection(reconstruct=False)
        ids = [row["request"]["run_id"] for row in self.rows]
        self.assertEqual(packet["request_ids"], ids[116:])
        self.assertEqual((len(packet["second_result_files"]), len(packet["second_result_dirs"])),
                         (536, 43))
        fixed = {"scheduled": ids, "v1_finished": ids[:5],
                 "v1_reserved_unfinished": ids[5:6], "prior_finished": ids[6:74],
                 "prior_reserved_unfinished": ids[74:75], "second_finished": ids[75:115],
                 "second_reserved_unfinished": ids[115:116],
                 "continuation_reserved_unfinished": []}
        for finished, unstarted in (([], ids[116:]), (ids[116:], [])):
            with self.subTest(continuation_finished=len(finished)):
                continuation = {"scheduled": ids[116:], "finished": finished,
                                "reserved_unfinished": [], "unstarted": unstarted}
                with mock.patch.object(driver, "audit", return_value=continuation):
                    report = driver.joint_audit(packet, frozen)
                self.assertEqual(report, {**fixed, "continuation_finished": finished,
                                          "unstarted": unstarted})
                partition = [run_id for key in (
                    "v1_finished", "v1_reserved_unfinished", "prior_finished",
                    "prior_reserved_unfinished", "second_finished", "second_reserved_unfinished",
                    "continuation_finished", "continuation_reserved_unfinished", "unstarted")
                    for run_id in report[key]]
                self.assertEqual(partition, ids)
                self.assertEqual(len(set(partition)), len(ids))

    def test_second_archive_pin_and_four_ledger_overlap_rejected(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet = locations.resolve_paths(json.loads(driver.PACKET.read_text()))
        first = next(iter(packet["second_result_files"]))
        packet["second_result_files"][first]["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "second archive files drift"):
            driver.verify_second_archive(packet, self.frozen)
        ids = [row["request"]["run_id"] for row in self.rows]
        v1 = {"scheduled": ids, "finished": ids[:5], "reserved_unfinished": ids[5:6]}
        prior = {"finished": ids[6:74], "reserved_unfinished": ids[74:75]}
        second = {"finished": ids[75:115], "reserved_unfinished": ids[115:116]}
        continuation = {"scheduled": ids[116:], "finished": [],
                        "reserved_unfinished": [], "unstarted": ids[116:]}
        with (mock.patch.object(driver, "verify_v1_archive", return_value=v1),
              mock.patch.object(driver, "verify_prior_archive", return_value=prior),
              mock.patch.object(driver, "verify_second_archive", return_value=second),
              mock.patch.object(driver, "audit", return_value=continuation)):
            second["reserved_unfinished"] = ids[114:115]
            with self.assertRaisesRegex(RuntimeError, "partition contradiction"):
                driver.joint_audit({}, self.frozen)
            second["reserved_unfinished"] = ids[115:116]
            for invalid in (ids[117:], ids[116:-1] + ["invented"],
                            [ids[117], ids[116], *ids[118:]]):
                with self.subTest(invalid=invalid[:2]):
                    continuation["unstarted"] = invalid
                    with self.assertRaisesRegex(RuntimeError, "partition contradiction"):
                        driver.joint_audit({}, self.frozen)

    def test_final_marker_pid_header_accounting_affinity_and_cleanup(self):
        req = self.row["request"]
        run_id = req["run_id"]
        job_dir = self.root / driver.RESULTS_NAME / run_id
        job_dir.mkdir(parents=True)
        (self.root / driver.RESULTS_NAME / "adapter-stdout").mkdir()
        effective = driver.effective_request(req, self.root, self.frozen["reference_job"])
        launch_argv = [sys.executable, str(driver.BENCH / "exec_solver.py"),
                       str(job_dir / "request.json")]
        runner = b"cputime=0.2s\nwalltime=0.3s\nmemory=100B\nreturnvalue=0\n"
        output = shlex.join(launch_argv).encode() + run.OUTPUT_SEPARATOR + b"sat\n"
        for path in driver.artifact_paths(self.root, run_id).values():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"fixture")
        (job_dir / "request.json").write_text(json.dumps(effective))
        (job_dir / "tool.cgroup").write_text(json.dumps({"pid": 123, "membership": "member"}))
        (job_dir / "runner.stdout").write_bytes(runner)
        (job_dir / "tool.output").write_bytes(output)
        clean = {"path": str(self.scope), "populated": False, "pids": []}
        result = {"run_id": run_id,
                  "adapter_revision_sha256": self.frozen["reference_job"]["adapter_sha256"],
                  "solver_argv": effective["argv"], "solver_env": effective["env"],
                  "outcome": run.parse_result(runner, 0, output, launch_argv),
                  "supervisor": {"owned_cgroup": str(self.scope),
                                 "cgroup_identity_source": "runexec", "runner_returncode": 0,
                                 "cgroup_after_cleanup": clean, "survivor_process_group": None,
                                 "cleanup_errors": []}}
        observation = {"run_id": run_id, "ordinal": self.row["ordinal"],
                       "original_request": req, "effective_request": effective,
                       "result_path": str(job_dir / "result.json"), "outer_interruption": None,
                       "adapter_returncode": 0, "owned_cgroup": str(self.scope),
                       "scope_marker": {"pid": 123, "membership": "member"},
                       "cleanup": {"cleanup_failed": False, "cleanup_errors": [],
                                   "cgroup_after_cleanup": clean,
                                   "runexec_group_after_cleanup": False,
                                   "adapter_group_after_cleanup": False},
                       "affinity_ok": True,
                       "affinity_samples": [{"tid": 123, "affinity": driver.CORES}]}
        affinity = {"pid": 123, "cgroup": "member", "expected_affinity": driver.CORES,
                    "observed_affinity": driver.CORES, "comparator_argv": req["argv"]}

        def valid():
            return driver.envelope_valid(self.row, self.root, self.frozen["reference_job"],
                                         observation, result, affinity)

        with mock.patch.object(run, "scope_from_membership", return_value=self.scope):
            self.assertTrue(valid())
            affinity["pid"] = 124
            self.assertFalse(valid())
            affinity["pid"] = 123
            affinity["cgroup"] = "wrong"
            self.assertFalse(valid())
            affinity["cgroup"] = "member"
            affinity["comparator_argv"] = ["wrong"]
            self.assertFalse(valid())
            affinity["comparator_argv"] = req["argv"]
            (job_dir / "tool.cgroup").write_text(json.dumps({"pid": 124, "membership": "member"}))
            self.assertFalse(valid())
            (job_dir / "tool.cgroup").write_text(json.dumps({"pid": 123, "membership": "member"}))
            observation["affinity_samples"] = []
            self.assertFalse(valid())
            observation["affinity_samples"] = [{"tid": 123, "affinity": driver.CORES}]
            (job_dir / "runner.stdout").write_bytes(b"walltime=0.3s\nreturnvalue=0\n")
            self.assertFalse(valid())
            (job_dir / "runner.stdout").write_bytes(runner)
            (job_dir / "tool.output").write_bytes(b"wrong header\nsat\n")
            self.assertFalse(valid())
            (job_dir / "tool.output").write_bytes(output)
            observation["cleanup"]["cleanup_failed"] = True
            self.assertFalse(valid())
            observation["cleanup"]["cleanup_failed"] = False
            result["supervisor"]["survivor_process_group"] = 123
            self.assertFalse(valid())
            result["supervisor"]["survivor_process_group"] = None
            observation["cleanup"]["cgroup_after_cleanup"]["populated"] = True
            self.assertFalse(valid())

    def test_spent_output_and_reservation_before_launch(self):
        output = self.root / driver.RESULTS_NAME
        (output / "requests").mkdir(parents=True)
        (output / "adapter-stdout").mkdir()
        row = json.loads(json.dumps(self.row))
        run_id = row["request"]["run_id"]
        cwd = self.root / "runs" / run_id
        cwd.mkdir(parents=True)
        row["request"].update(cwd=str(cwd), output_dir=str(self.root / "results"))
        row["request"]["env"]["TMPDIR"] = str(cwd)
        with mock.patch.object(driver.subprocess, "Popen", side_effect=KeyboardInterrupt) as launch:
            observation = driver.execute_one(row, self.root, time.monotonic() + 100,
                                             self.frozen["reference_job"])
        launch.assert_called_once()
        self.assertFalse(observation["valid_envelope"])
        self.assertEqual(driver.ledger_rows(output / "attempts.jsonl")[0]["state"], "reserved")
        with mock.patch.object(driver.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(RuntimeError, "spent run ID"):
                driver.execute_one(row, self.root, time.monotonic() + 100,
                                   self.frozen["reference_job"])
            launch.assert_not_called()

    def test_occupied_output_and_batch_cutoff(self):
        (self.root / driver.RESULTS_NAME).symlink_to(self.scope, target_is_directory=True)
        with (mock.patch.object(driver, "packet_and_selection", return_value=({}, self.frozen)),
              mock.patch.object(driver, "verify_static_pins"),
              mock.patch.object(driver, "verify_prepared_inputs", return_value=self.root)):
            with self.assertRaisesRegex(RuntimeError, "already exists"):
                driver.preflight()
        (self.root / driver.RESULTS_NAME).unlink()
        ready = {"frozen": self.frozen, "root": self.root, "packet": {}, "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        with (mock.patch.object(driver, "verify_v1_archive"),
              mock.patch.object(driver, "verify_prior_archive"),
              mock.patch.object(driver, "verify_second_archive"),
              mock.patch.object(driver, "joint_audit"),
              mock.patch.object(driver.time, "monotonic", side_effect=[0, 7166, 7166]),
              mock.patch.object(driver, "execute_one") as launch):
            summary = driver.execute(ready)
        launch.assert_not_called()
        self.assertEqual((summary["reason"], len(summary["unstarted"])),
                         ("batch_budget", 156))
        self.assertFalse((self.root / driver.RESULTS_NAME / "attempts.jsonl").exists())

    def test_linked_nested_output_refused(self):
        output = self.root / driver.RESULTS_NAME
        (output / "held").mkdir(parents=True)
        (output / "requests").symlink_to(output / "held", target_is_directory=True)
        (output / "adapter-stdout").mkdir()
        cwd = self.root / "runs" / self.row["request"]["run_id"]
        cwd.mkdir(parents=True)
        req = dict(self.row["request"], cwd=str(cwd))
        with self.assertRaisesRegex(RuntimeError, "linked directory"):
            driver.verify_output_paths(req, self.root)


if __name__ == "__main__":
    unittest.main()
