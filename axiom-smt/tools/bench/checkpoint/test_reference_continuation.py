import errno
import json
import locations
import os
from pathlib import Path
import shlex
import tempfile
import unittest
from unittest import mock

import reference_continuation as driver
import run


class FakeProcess:
    pid = 424242

    def __init__(self, code):
        self.returncode = code

    def poll(self):
        return self.returncode

    def wait(self, timeout=None):
        return self.returncode


class ContinuationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(driver.selection.FROZEN.read_text()))

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="reference-continuation-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for name in (driver.RESULTS_NAME, f"{driver.RESULTS_NAME}/requests",
                     f"{driver.RESULTS_NAME}/adapter-stdout"):
            (self.root / name).mkdir()
        self.row = self.frozen["reference_job"]["requests"][6]
        self.scope = self.root / "owned-scope"
        self.scope.mkdir()

    def fake_launch(self, bad=None):
        req = self.row["request"]
        run_id = req["run_id"]
        job_dir = self.root / driver.RESULTS_NAME / run_id
        effective = driver.effective_request(req, self.root, self.frozen["reference_job"])
        runner = b"cputime=0.2s\nwalltime=0.3s\nmemory=100B\nreturnvalue=0\n"
        argv = [driver.sys.executable, str(driver.BENCH / "exec_solver.py"),
                str(job_dir / "request.json")]
        output = shlex.join(argv).encode() + run.OUTPUT_SEPARATOR + b"sat\n"
        if bad == "header":
            output = b"wrong header\nsat\n"
        if bad == "accounting":
            runner = b"walltime=0.3s\nreturnvalue=0\n"
        outcome = run.parse_result(runner, 0, output, argv)
        result = {"run_id": run_id,
                  "adapter_revision_sha256": self.frozen["reference_job"]["adapter_sha256"],
                  "solver_argv": effective["argv"], "solver_env": effective["env"],
                  "outcome": outcome,
                  "supervisor": {"owned_cgroup": str(self.scope),
                                 "cgroup_identity_source": "solver shim", "runner_returncode": 0,
                                 "cgroup_after_cleanup": {"path": str(self.scope), "populated": False, "pids": []},
                                 "cleanup_failed": False, "supervisor_deadline_hit": False,
                                 "interrupted": None, "cleanup_intervened": False,
                                 "supervisor_error": None}}
        if bad == "survivor":
            result["supervisor"]["survivor_process_group"] = 123
        if bad == "invalid_result_schema":
            result["supervisor"] = None
        affinity = {"expected_affinity": driver.CORES, "observed_affinity": driver.CORES,
                    "comparator_argv": req["argv"], "cgroup": "fake membership"}
        if bad == "affinity":
            affinity["observed_affinity"] = [0]
        if bad == "invalid_affinity_schema":
            affinity["cgroup"] = None

        def scope_from(text):
            if not isinstance(text, str):
                raise AttributeError("cgroup membership must be text")
            return self.scope

        class FinishingProcess(FakeProcess):
            polls = 0

            def poll(self):
                self.polls += 1
                return None if self.polls == 1 else self.returncode

        scan_threads = driver.owned_threads

        def driver_owned_threads(scope):
            thread = scope / "cgroup.threads"
            thread.write_text("123\n")
            original_read = Path.read_text

            def removed(path, *args, **kwargs):
                if path == thread:
                    thread.unlink()
                    scope.rmdir()
                    raise OSError(errno.ENODEV, "removed cgroup", str(path))
                return original_read(path, *args, **kwargs)

            with mock.patch.object(Path, "read_text", autospec=True, side_effect=removed):
                return scan_threads(scope)

        def launch(*args, **kwargs):
            job_dir.mkdir()
            (job_dir / "request.json").write_text(json.dumps(effective))
            (job_dir / "runner.stdout").write_bytes(runner)
            (job_dir / "runner.stderr").write_bytes(b"")
            (job_dir / "runner.identity").write_text(json.dumps({"pid": 999997,
                                                                  "launched_monotonic": 1.0}))
            (job_dir / "tool.cgroup").write_text("synthetic owned scope\n")
            (job_dir / "tool.output").write_bytes(output)
            (job_dir / "result.json").write_text("{" if bad == "malformed_result" else json.dumps(result))
            (job_dir / "comparator-affinity.json").write_text(
                "{" if bad == "malformed_affinity" else json.dumps(affinity))
            code = 0 if outcome["valid_completed_run"] else 1
            return FinishingProcess(code) if bad == "scope_race" else FakeProcess(code)

        state = {"path": str(self.scope), "present": bad != "scope_race",
                 "populated": bad == "populated", "pids": []}
        with (mock.patch.object(driver.subprocess, "Popen", side_effect=launch),
              mock.patch.object(driver, "scope_for", return_value=self.scope),
              mock.patch.object(driver, "owned_threads", side_effect=(
                  lambda scope: driver_owned_threads(scope) if bad == "scope_race" else [])),
              mock.patch.object(run, "cgroup_state", return_value=state),
              mock.patch.object(run, "scope_from_membership", side_effect=scope_from),
              mock.patch.object(run, "kill_owned_scope", return_value=None)):
            return driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                      self.frozen["reference_job"], adapter_path=self.root / "fake.py")

    def test_valid_and_invalid_envelopes(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        for bad in (None, "header", "accounting", "affinity", "populated", "survivor",
                    "malformed_result", "malformed_affinity", "invalid_result_schema",
                    "invalid_affinity_schema"):
            with self.subTest(bad=bad), tempfile.TemporaryDirectory() as tmp:
                self.root = Path(tmp)
                for name in (driver.RESULTS_NAME, f"{driver.RESULTS_NAME}/requests",
                             f"{driver.RESULTS_NAME}/adapter-stdout"):
                    (self.root / name).mkdir()
                self.scope = self.root / "owned-scope"
                self.scope.mkdir()
                observation = self.fake_launch(bad)
                self.assertEqual(observation["valid_envelope"], bad is None)
                states = [entry["state"] for entry in driver.ledger_rows(
                    self.root / driver.RESULTS_NAME / "attempts.jsonl")]
                self.assertEqual(states, ["reserved", "finished"] if bad is None else ["reserved"])
                if bad in ("malformed_result", "malformed_affinity", "invalid_result_schema",
                           "invalid_affinity_schema"):
                    self.assertEqual(observation["outer_interruption"], "adapter_artifact_error")
                    self.assertEqual(len(observation["artifact_errors"]), 1)
                    saved = locations.resolve_paths(json.loads((self.root / driver.RESULTS_NAME /
                                        self.row["request"]["run_id"] /
                                        "batch-observation.json").read_text()))
                    self.assertEqual(saved["artifact_errors"], observation["artifact_errors"])

    def test_scope_disappears_but_completed_adapter_is_accepted(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        observation = self.fake_launch("scope_race")
        self.assertTrue(observation["valid_envelope"])
        self.assertIsNone(observation["driver_failure"])
        self.assertEqual([entry["state"] for entry in driver.ledger_rows(
            self.root / driver.RESULTS_NAME / "attempts.jsonl")], ["reserved", "finished"])

    def test_effective_request_changes_only_output_and_affinity_marker(self):
        original = self.row["request"]
        effective = driver.effective_request(original, self.root, self.frozen["reference_job"])
        self.assertEqual(set(effective), set(original))
        self.assertEqual({key: value for key, value in effective.items() if key not in ("argv", "output_dir")},
                         {key: value for key, value in original.items() if key not in ("argv", "output_dir")})
        self.assertEqual(effective["output_dir"], str(self.root / driver.RESULTS_NAME))
        self.assertEqual(effective["argv"][4:], original["argv"])
        self.assertEqual(effective["argv"][2], str(self.root / driver.RESULTS_NAME /
                                                   original["run_id"] / "comparator-affinity.json"))

    def test_removed_scope_enodev_is_tolerated(self):
        thread = self.scope / "cgroup.threads"
        thread.write_text("123\n")
        original = Path.read_text

        def fail(path, *args, **kwargs):
            if path == thread:
                thread.unlink()
                self.scope.rmdir()
                raise OSError(errno.ENODEV, "removed cgroup", str(path))
            return original(path, *args, **kwargs)

        with mock.patch.object(Path, "read_text", autospec=True, side_effect=fail):
            self.assertEqual(driver.owned_threads(self.scope), [])
        self.assertFalse(self.scope.exists())

    def test_present_empty_scope_enodev_is_tolerated(self):
        thread = self.scope / "cgroup.threads"
        thread.write_text("\n")
        (self.scope / "cgroup.events").write_text("populated 0\n")
        original = Path.read_text

        def fail(path, *args, **kwargs):
            if path == thread:
                raise OSError(errno.ENODEV, "empty cgroup", str(path))
            return original(path, *args, **kwargs)

        with mock.patch.object(Path, "read_text", autospec=True, side_effect=fail):
            self.assertEqual(driver.owned_threads(self.scope), [])
        self.assertTrue(self.scope.exists())

    def test_still_present_unreadable_or_populated_scope_fails(self):
        thread = self.scope / "cgroup.threads"
        thread.write_text("123\n")
        original = Path.read_text

        def fail(path, *args, **kwargs):
            if path == thread:
                raise OSError(errno.ENODEV, "unreadable", str(path))
            return original(path, *args, **kwargs)

        for populated in (None, True):
            with self.subTest(populated=populated), mock.patch.object(Path, "read_text", autospec=True, side_effect=fail), mock.patch.object(
                    run, "cgroup_state", return_value={"present": True, "populated": populated}):
                with self.assertRaises(OSError):
                    driver.owned_threads(self.scope)

    def test_scandir_failure_on_populated_scope_is_not_suppressed(self):
        error = OSError(errno.ENODEV, "cgroup traversal failed", str(self.scope))
        with (mock.patch.object(os, "scandir", side_effect=error),
              mock.patch.object(run, "cgroup_state", return_value={"present": True, "populated": True})):
            with self.assertRaises(OSError):
                driver.owned_threads(self.scope)

    def test_scope_lookup_only_suppresses_disappeared_proc_file(self):
        child = 999997
        marker = self.root / "marker.json"
        proc_error = OSError(errno.ENODEV, "disappeared", f"/proc/{child}/cgroup")
        marker_error = OSError(errno.ENODEV, "unreadable marker", str(marker))
        with (mock.patch.object(driver, "direct_children", return_value=[child]),
              mock.patch.object(run, "owned_scope", side_effect=[proc_error, (self.scope, "solver shim")])):
            self.assertEqual(driver.scope_for(424242, marker), self.scope)
        with (mock.patch.object(driver, "direct_children", return_value=[child]),
              mock.patch.object(run, "owned_scope", side_effect=marker_error)):
            with self.assertRaises(OSError):
                driver.scope_for(424242, marker)

    def test_driver_records_failure_site(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        class Running(FakeProcess):
            def poll(self):
                return None

        clean = {"path": str(self.scope), "present": True, "populated": False, "pids": []}
        cleanup = {"cgroup_after_cleanup": clean, "cleanup_errors": [],
                   "runexec_group_after_cleanup": False, "adapter_group_after_cleanup": False,
                   "cleanup_elapsed_seconds": 0, "cleanup_failed": False}
        with (mock.patch.object(driver.subprocess, "Popen", return_value=Running(None)),
              mock.patch.object(driver, "scope_for", return_value=self.scope),
              mock.patch.object(driver, "owned_threads", side_effect=OSError(errno.ENODEV, "still present")),
              mock.patch.object(driver, "stop_owned", return_value=cleanup),
              mock.patch.object(run, "cgroup_state", return_value=clean)):
            observation = driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                             self.frozen["reference_job"], adapter_path=self.root / "fake.py")
        self.assertFalse(observation["valid_envelope"])
        self.assertEqual(observation["driver_failure"]["errno"], errno.ENODEV)
        self.assertTrue(observation["driver_failure"]["frames"])
        self.assertEqual(observation["outer_interruption"].split(":", 1)[0], "driver_error")

    def test_spent_v1_id_and_ordinal_reject_before_launch(self):
        (self.root / "results").mkdir()
        driver.append_fsync(self.root / "results" / "attempts.jsonl", {
            "state": "reserved", "run_id": self.row["request"]["run_id"], "ordinal": 6})
        with mock.patch.object(driver.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(RuntimeError, "spent run ID"):
                driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                   self.frozen["reference_job"])
            launch.assert_not_called()
        row = dict(self.row, ordinal=6)
        with self.assertRaisesRegex(RuntimeError, "spent run ID"):
            driver.execute_one(row, self.root, driver.time.monotonic() + 100,
                               self.frozen["reference_job"])

    def test_reservation_is_durable_before_adapter_launch(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with mock.patch.object(driver.subprocess, "Popen", side_effect=KeyboardInterrupt):
            observation = driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                             self.frozen["reference_job"])
        self.assertFalse(observation["valid_envelope"])
        self.assertEqual(driver.ledger_rows(self.root / driver.RESULTS_NAME / "attempts.jsonl")[0]["state"],
                         "reserved")

    def test_batch_budget_blocks_launch(self):
        root = self.root / "fresh"
        root.mkdir()
        ready = {"frozen": self.frozen, "root": root, "packet": {}, "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        with (mock.patch.object(driver, "verify_v1_archive"),
              mock.patch.object(driver, "joint_audit"),
              mock.patch.object(driver.time, "monotonic", side_effect=[0, 7166, 7166]),
              mock.patch.object(driver, "execute_one") as launch):
            summary = driver.execute(ready)
        launch.assert_not_called()
        self.assertEqual((summary["reason"], len(summary["unstarted"])), ("batch_budget", 266))
        self.assertEqual(summary["elapsed_seconds"], 7166)

    def test_cleanup_marker_stops_and_preserves_batch_summary(self):
        root = self.root / "fresh"
        root.mkdir()
        frozen = json.loads(json.dumps(self.frozen))
        frozen["reference_job"]["root"] = str(root)
        ids = [row["request"]["run_id"] for row in frozen["reference_job"]["requests"]]
        v1_report = {"scheduled": ids, "finished": ids[:5],
                     "reserved_unfinished": ids[5:6], "unstarted": ids[6:]}
        ready = {"frozen": frozen, "root": root,
                 "packet": locations.resolve_paths(json.loads(driver.PACKET.read_text())), "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}

        def failed_cleanup(row, root, deadline, job):
            req = row["request"]
            output = root / driver.RESULTS_NAME
            driver.durable_json(output / "requests" / f"{req['run_id']}.original.json", req)
            driver.durable_json(output / "requests" / f"{req['run_id']}.effective.json",
                                driver.effective_request(req, root, job))
            driver.append_fsync(output / "attempts.jsonl", {
                "state": "reserved", "ordinal": row["ordinal"], "run_id": req["run_id"]})
            (output / ".cleanup-failed").write_text(req["run_id"] + "\n")
            return {"valid_envelope": False, "outer_interruption": None}

        with (mock.patch.object(driver, "verify_v1_archive", return_value=v1_report),
              mock.patch.object(driver, "verify_launch_pins"),
              mock.patch.object(driver, "execute_one", side_effect=failed_cleanup)):
            summary = driver.execute(ready)
            joint = driver.joint_audit(ready["packet"], frozen)
        self.assertEqual(summary["reason"], "invalid_or_unfinished")
        self.assertEqual(summary["reserved_unfinished"], [ids[6]])
        self.assertEqual(joint["continuation_reserved_unfinished"], [ids[6]])
        self.assertTrue((root / driver.RESULTS_NAME / "batch-summary.json").is_file())
        (root / driver.RESULTS_NAME / ".cleanup-failed").write_text(ids[7] + "\n")
        with self.assertRaisesRegex(RuntimeError, "cleanup marker"):
            driver.audit(frozen, root)

    def test_finished_identity_markers_are_hashed_and_job_set_closed(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        result_root = self.root / driver.RESULTS_NAME
        driver.durable_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        observation = self.fake_launch()
        self.assertTrue(observation["valid_envelope"])
        job_dir = result_root / self.row["request"]["run_id"]
        identity = job_dir / "runner.identity"
        original = identity.read_bytes()
        with mock.patch.object(run, "scope_from_membership", return_value=self.scope):
            self.assertEqual(driver.audit(self.frozen, self.root)["finished"],
                             [self.row["request"]["run_id"]])
            identity.write_bytes(original + b"x")
            with self.assertRaisesRegex(RuntimeError, "contradicts observation"):
                driver.audit(self.frozen, self.root)
            identity.write_bytes(original)
            (job_dir / "untracked.out").write_text("extra")
            with self.assertRaisesRegex(RuntimeError, "artifact set drift"):
                driver.audit(self.frozen, self.root)

    def test_launch_rechecks_nested_output_path(self):
        root = self.root / "fresh"
        run_id = self.row["request"]["run_id"]
        cwd = root / "runs" / run_id
        cwd.mkdir(parents=True)
        result_root = root / driver.RESULTS_NAME
        (result_root / "requests").mkdir(parents=True)
        (result_root / "adapter-stdout").mkdir()
        row = json.loads(json.dumps(self.row))
        row["request"]["cwd"] = str(cwd)
        row["request"]["env"]["TMPDIR"] = str(cwd)
        row["request"]["output_dir"] = str(root / "results")
        frozen = json.loads(json.dumps(self.frozen))
        frozen["reference_job"]["root"] = str(root)
        packet = locations.resolve_paths(json.loads(driver.PACKET.read_text()))
        (result_root / "requests").rename(result_root / "held")
        (result_root / "requests").symlink_to(result_root / "held", target_is_directory=True)
        with mock.patch.object(driver, "verify_v1_archive"):
            with self.assertRaisesRegex(RuntimeError, "linked directory"):
                driver.verify_launch_pins(row, frozen, packet, driver.digest(driver.PACKET))

    def test_joint_partition_exact(self):
        v1_ids = [row["request"]["run_id"] for row in self.frozen["reference_job"]["requests"]]
        expected_v1 = {"scheduled": v1_ids, "finished": v1_ids[:5],
                       "reserved_unfinished": v1_ids[5:6], "unstarted": v1_ids[6:]}
        root = self.root / "fresh"
        root.mkdir()
        frozen = json.loads(json.dumps(self.frozen))
        frozen["reference_job"]["root"] = str(root)
        with mock.patch.object(driver, "verify_v1_archive", return_value=expected_v1):
            report = driver.joint_audit({}, frozen)
        self.assertEqual((len(report["v1_finished"]), len(report["v1_reserved_unfinished"]),
                          len(report["unstarted"])), (5, 1, 266))
        result_root = root / driver.RESULTS_NAME
        (result_root / "requests").mkdir(parents=True)
        (result_root / "adapter-stdout").mkdir()
        driver.durable_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        request = self.row["request"]
        run_id = request["run_id"]
        driver.durable_json(result_root / "requests" / f"{run_id}.original.json", request)
        driver.durable_json(result_root / "requests" / f"{run_id}.effective.json",
                            driver.effective_request(request, root, frozen["reference_job"]))
        driver.append_fsync(result_root / "attempts.jsonl", {
            "state": "reserved", "run_id": run_id, "ordinal": 7})
        with mock.patch.object(driver, "verify_v1_archive", return_value=expected_v1):
            report = driver.joint_audit({}, frozen)
        self.assertEqual(report["continuation_reserved_unfinished"], [run_id])
        self.assertEqual(len(report["unstarted"]), 265)
        with mock.patch.object(driver, "verify_v1_archive", return_value={**expected_v1,
                                "reserved_unfinished": v1_ids[6:7]}):
            with self.assertRaisesRegex(RuntimeError, "joint reference partition"):
                driver.joint_audit({}, frozen)

    def test_preflight_rejects_symlink_and_pin_drift(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        ready = (self.root / driver.RESULTS_NAME)
        ready.rename(self.root / "held")
        ready.symlink_to(self.root / "held", target_is_directory=True)
        packet = locations.resolve_paths(json.loads(driver.PACKET.read_text()))
        with (mock.patch.object(driver, "packet_and_selection", return_value=(packet, self.frozen)),
              mock.patch.object(driver, "verify_static_pins"),
              mock.patch.object(driver, "verify_prepared_inputs", return_value=self.root)):
            with self.assertRaisesRegex(RuntimeError, "already exists"):
                driver.preflight()
        bad_packet = json.loads(json.dumps(packet))
        first = next(iter(bad_packet["v1_result_files"]))
        bad_packet["v1_result_files"][first]["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "v1 archive files drift"):
            driver.verify_v1_archive(bad_packet, self.frozen)

    def test_prepared_inputs_reject_linked_payload(self):
        root = self.root / "prepared"
        (root / "payloads").mkdir(parents=True)
        (root / "runs").mkdir()
        (root / "payloads" / "linked.smt2").symlink_to(self.root / "elsewhere")
        frozen = {"reference_job": {"root": str(root), "requests": []}, "cases": []}
        with self.assertRaisesRegex(RuntimeError, "payload tree is linked"):
            driver.verify_prepared_inputs(frozen)

    def test_source_mismatch_and_unreserved_output_rejected(self):
        changed = json.loads(json.dumps(self.frozen))
        changed["cases"][0]["sha256"] = "0" * 64
        with self.assertRaisesRegex(RuntimeError, "selection differs"):
            driver.check_schedule(changed, self.frozen)
        result_root = self.root / driver.RESULTS_NAME
        driver.durable_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        (result_root / self.row["request"]["run_id"]).mkdir()
        with self.assertRaisesRegex(RuntimeError, "unexpected continuation output"):
            driver.audit(self.frozen, self.root)


if __name__ == "__main__":
    unittest.main()
