import json
import locations
import hashlib
import os
from pathlib import Path
import shlex
import signal
import sys
import tempfile
import unittest
from unittest import mock

import reference_job as driver
import run


class FakeProcess:
    def __init__(self, returncode):
        self.pid = 424242
        self.returncode = returncode

    def poll(self):
        return self.returncode

    def wait(self, timeout=None):
        return self.returncode


class ReferenceDriverTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(driver.selection.FROZEN.read_text()))

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="checkpoint-reference-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for name in ("results", "results/requests", "results/adapter-stdout"):
            (self.root / name).mkdir()
        self.row = self.frozen["reference_job"]["requests"][0]
        self.scope = self.root / "owned-scope"
        self.scope.mkdir()

    def fake_launch(self, kind, bad=None):
        req = self.row["request"]
        run_id = req["run_id"]
        job_dir = self.root / "results" / run_id
        shim = self.frozen["reference_job"]["affinity_shim"]["path"]
        effective = {**req, "argv": [driver.sys.executable, shim,
                                      str(job_dir / "comparator-affinity.json"), "0,1,2,3", *req["argv"]]}
        raw = {"answer": "sat", "unknown": "unknown", "error": '(error "bad")',
               "timeout": "", "memout": "", "crash": ""}[kind]
        fields = ["cputime=0.2s", "walltime=0.3s", "memory=100B"]
        fields.append("returnvalue=0" if kind in ("answer", "unknown") else "returnvalue=1")
        if kind == "timeout":
            fields.append("terminationreason=walltime")
        if kind == "memout":
            fields.append("terminationreason=memory")
        runner = ("\n".join(fields) + "\n").encode()
        launch_argv = [driver.sys.executable, str(driver.BENCH / "exec_solver.py"),
                       str(job_dir / "request.json")]
        output = (shlex.join(launch_argv).encode() + run.OUTPUT_SEPARATOR + raw.encode())
        if bad == "header":
            output = b"wrong header\n" + raw.encode()
        if bad == "accounting":
            runner = b"walltime=0.3s\nreturnvalue=0\n"
        outcome = run.parse_result(runner, 0, output, launch_argv)
        result = {"run_id": run_id, "adapter_revision_sha256": self.frozen["reference_job"]["adapter_sha256"],
                  "solver_argv": effective["argv"], "solver_env": effective["env"],
                  "outcome": outcome,
                  "supervisor": {"owned_cgroup": str(self.scope),
                                 "cgroup_identity_source": "solver shim",
                                 "runner_returncode": 0,
                                 "cgroup_after_cleanup": {"path": str(self.scope),
                                                          "populated": False, "pids": []},
                                 "cleanup_failed": False, "supervisor_deadline_hit": False,
                                 "interrupted": None, "cleanup_intervened": False,
                                 "supervisor_error": None}}
        marker = {"expected_affinity": driver.CORES, "observed_affinity": driver.CORES,
                  "comparator_argv": req["argv"], "cgroup": "fake membership"}
        if bad == "affinity":
            marker["observed_affinity"] = [0]

        def launch(*args, **kwargs):
            job_dir.mkdir(mode=0o700)
            (job_dir / "request.json").write_text(json.dumps(effective))
            (job_dir / "runner.stdout").write_bytes(runner)
            (job_dir / "runner.stderr").write_bytes(b"")
            (job_dir / "tool.output").write_bytes(output)
            (job_dir / "result.json").write_text(json.dumps(result))
            (job_dir / "comparator-affinity.json").write_text(json.dumps(marker))
            return FakeProcess(0 if outcome["valid_completed_run"] else 1)

        state = {"path": str(self.scope), "present": True, "populated": bad == "cleanup", "pids": []}
        with (mock.patch.object(driver.subprocess, "Popen", side_effect=launch),
              mock.patch.object(driver, "scope_for", return_value=self.scope),
              mock.patch.object(driver, "owned_threads", return_value=[]),
              mock.patch.object(run, "cgroup_state", return_value=state),
              mock.patch.object(run, "scope_from_membership", return_value=self.scope),
              mock.patch.object(run, "kill_owned_scope", return_value=None)):
            return driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                      self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")

    def test_accounted_statuses_continue_even_when_adapter_exits_one(self):
        for kind in ("answer", "unknown", "error", "timeout", "memout", "crash"):
            with self.subTest(kind=kind):
                with tempfile.TemporaryDirectory(prefix="reference-status-") as tmp:
                    self.root = Path(tmp)
                    for name in ("results", "results/requests", "results/adapter-stdout"):
                        (self.root / name).mkdir()
                    self.scope = self.root / "owned-scope"
                    self.scope.mkdir()
                    observed = self.fake_launch(kind)
                    self.assertTrue(observed["valid_envelope"])
                    states = [row["state"] for row in driver.ledger_rows(self.root / "results" / "attempts.jsonl")]
                    self.assertEqual(states, ["reserved", "finished"])

    def test_bad_envelopes_stop_after_reservation(self):
        for bad in ("header", "accounting", "affinity", "cleanup"):
            with self.subTest(bad=bad):
                with tempfile.TemporaryDirectory(prefix="reference-invalid-") as tmp:
                    self.root = Path(tmp)
                    for name in ("results", "results/requests", "results/adapter-stdout"):
                        (self.root / name).mkdir()
                    self.scope = self.root / "owned-scope"
                    self.scope.mkdir()
                    observed = self.fake_launch("answer", bad)
                    self.assertFalse(observed["valid_envelope"])
                    states = [row["state"] for row in driver.ledger_rows(self.root / "results" / "attempts.jsonl")]
                    self.assertEqual(states, ["reserved"])

    def test_interruption_reserves_identity(self):
        with mock.patch.object(driver.subprocess, "Popen", side_effect=KeyboardInterrupt):
            observed = driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                          self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")
        self.assertFalse(observed["valid_envelope"])
        self.assertEqual(driver.ledger_rows(self.root / "results" / "attempts.jsonl")[0]["state"], "reserved")

    def test_interrupted_cleanup_retains_owned_scope_state(self):
        class RunningProcess(FakeProcess):
            def poll(self):
                return None

        state = {"path": str(self.scope), "present": True, "populated": True, "pids": [999]}
        with (mock.patch.object(driver.subprocess, "Popen", return_value=RunningProcess(None)),
              mock.patch.object(driver, "STARTUP_SECONDS", 0),
              mock.patch.object(driver, "scope_for", return_value=self.scope),
              mock.patch.object(driver, "stop_owned", side_effect=KeyboardInterrupt),
              mock.patch.object(run, "cgroup_state", return_value=state)):
            observed = driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                          self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")
        self.assertFalse(observed["valid_envelope"])
        self.assertTrue(observed["cleanup"]["cleanup_failed"])
        self.assertEqual(observed["cleanup"]["cgroup_after_cleanup"]["pids"], [999])
        self.assertEqual(len(driver.ledger_rows(self.root / "results" / "attempts.jsonl")), 1)

    def test_outer_deadline_includes_delayed_popen(self):
        def launch(*args, **kwargs):
            driver.time.sleep(0.08)
            job_dir = self.root / "results" / self.row["request"]["run_id"]
            job_dir.mkdir()
            return FakeProcess(0)

        clean = {"path": str(self.scope), "present": False, "populated": False, "pids": []}
        cleanup = {"cgroup_after_cleanup": clean, "cleanup_errors": [],
                   "cleanup_elapsed_seconds": 0, "cleanup_failed": False}
        with (mock.patch.object(driver.subprocess, "Popen", side_effect=launch),
              mock.patch.object(driver, "OUTER_SECONDS", 0.05),
              mock.patch.object(driver, "scope_for", return_value=self.scope),
              mock.patch.object(driver, "owned_threads", return_value=[]),
              mock.patch.object(run, "cgroup_state", return_value=clean),
              mock.patch.object(driver, "stop_owned", return_value=cleanup)):
            observed = driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                          self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")
        self.assertEqual(observed["outer_interruption"], "outer_deadline")
        self.assertFalse(observed["valid_envelope"])

    def test_delayed_reservation_spends_identity_without_launch(self):
        result_root = self.root / "results"
        run.write_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        original_append = driver.append_fsync

        def delayed_append(path, entry):
            original_append(path, entry)
            if entry["state"] == "reserved":
                driver.time.sleep(0.3)

        deadline = driver.time.monotonic() + driver.MIN_START_SECONDS + 0.2
        with (mock.patch.object(driver, "append_fsync", side_effect=delayed_append),
              mock.patch.object(driver.subprocess, "Popen") as launch):
            observed = driver.execute_one(self.row, self.root, deadline,
                                          self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")
        launch.assert_not_called()
        self.assertEqual(observed["outer_interruption"], "batch_budget_before_launch")
        self.assertFalse(observed["valid_envelope"])
        self.assertEqual([entry["state"] for entry in driver.ledger_rows(result_root / "attempts.jsonl")],
                         ["reserved"])
        report = driver.audit(self.frozen, self.root)
        self.assertEqual(report["reserved_unfinished"], [self.row["request"]["run_id"]])
        self.assertEqual(len(report["unstarted"]), 271)

    def test_audit_partitions_all_272_and_refuses_mutation(self):
        rows = self.frozen["reference_job"]["requests"]
        result_root = self.root / "results"
        run.write_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        first = rows[0]
        run_id = first["request"]["run_id"]
        run.write_json(result_root / "requests" / f"{run_id}.original.json", first["request"])
        run.write_json(result_root / "requests" / f"{run_id}.effective.json",
                       driver.effective_request(first["request"], self.root, self.frozen["reference_job"]))
        driver.append_fsync(result_root / "attempts.jsonl", {"state": "reserved", "run_id": run_id, "ordinal": 1})
        report = driver.audit(self.frozen, self.root)
        self.assertEqual((len(report["finished"]), len(report["reserved_unfinished"]),
                          len(report["unstarted"])), (0, 1, 271))
        driver.append_fsync(result_root / "attempts.jsonl", {"state": "reserved", "run_id": run_id, "ordinal": 1})
        with self.assertRaises(RuntimeError):
            driver.audit(self.frozen, self.root)

    def test_finished_audit_recomputes_result_and_raw_evidence(self):
        observed = self.fake_launch("answer")
        self.assertTrue(observed["valid_envelope"])
        result_root = self.root / "results"
        run_id = self.row["request"]["run_id"]
        run.write_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        result_path = result_root / run_id / "result.json"
        runner_path = result_root / run_id / "runner.stdout"
        original_result = result_path.read_bytes()
        original_runner = runner_path.read_bytes()
        with mock.patch.object(run, "scope_from_membership", return_value=self.scope):
            self.assertEqual(driver.audit(self.frozen, self.root)["finished"], [run_id])
            for field, value in (("run_id", "another-run"),
                                 ("solver_argv", ["/wrong"]),
                                 ("outcome", {"accounting_valid": False})):
                with self.subTest(field=field):
                    altered = json.loads(original_result)
                    altered[field] = value
                    result_path.write_text(json.dumps(altered))
                    with self.assertRaises(RuntimeError):
                        driver.audit(self.frozen, self.root)
                    result_path.write_bytes(original_result)
            runner_path.write_bytes(original_runner + b"contradiction\n")
            with self.assertRaises(RuntimeError):
                driver.audit(self.frozen, self.root)

    def test_audit_rejects_overlapping_reservations(self):
        rows = self.frozen["reference_job"]["requests"][:2]
        result_root = self.root / "results"
        run.write_json(result_root / "batch-start.json", {
            "selection_sha256": driver.SELECTION_SHA256,
            "packet_sha256": driver.digest(driver.PACKET),
            "driver_sha256": driver.digest(driver.__file__)})
        for row in rows:
            run_id = row["request"]["run_id"]
            run.write_json(result_root / "requests" / f"{run_id}.original.json", row["request"])
            run.write_json(result_root / "requests" / f"{run_id}.effective.json",
                           driver.effective_request(row["request"], self.root, self.frozen["reference_job"]))
            driver.append_fsync(result_root / "attempts.jsonl", {
                "state": "reserved", "run_id": run_id, "ordinal": row["ordinal"]})
        driver.append_fsync(result_root / "attempts.jsonl", {
            "state": "finished", "run_id": rows[0]["request"]["run_id"], "ordinal": 1})
        with self.assertRaisesRegex(RuntimeError, "reservation order"):
            driver.audit(self.frozen, self.root)

    def test_envelope_rejects_survivor_errors_and_wrong_cgroup_path(self):
        observed = self.fake_launch("answer")
        run_id = self.row["request"]["run_id"]
        job_dir = self.root / "results" / run_id
        result = locations.resolve_paths(json.loads((job_dir / "result.json").read_text()))
        marker = locations.resolve_paths(json.loads((job_dir / "comparator-affinity.json").read_text()))
        with mock.patch.object(run, "scope_from_membership", return_value=self.scope):
            self.assertTrue(driver.envelope_valid(self.row, self.root,
                            self.frozen["reference_job"], observed, result, marker))
            for key, value in (("survivor_process_group", 999),
                               ("cleanup_errors", ["failed"]),
                               ("cgroup_after_cleanup", {"path": "/wrong", "populated": False, "pids": []})):
                with self.subTest(key=key):
                    altered = json.loads(json.dumps(result))
                    altered["supervisor"][key] = value
                    self.assertFalse(driver.envelope_valid(self.row, self.root,
                                     self.frozen["reference_job"], observed, altered, marker))
            changed = json.loads(json.dumps(observed))
            changed["cleanup"]["cgroup_after_cleanup"]["path"] = "/wrong"
            self.assertFalse(driver.envelope_valid(self.row, self.root,
                             self.frozen["reference_job"], changed, result, marker))

    def test_batch_budget_refuses_first_launch(self):
        ready = {"frozen": self.frozen, "root": self.root / "new-root",
                 "packet": locations.resolve_paths(json.loads(driver.PACKET.read_text())), "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        ready["root"].mkdir()
        with mock.patch.object(driver, "BATCH_SECONDS", 34), mock.patch.object(driver, "execute_one") as launch:
            result = driver.execute(ready)
        launch.assert_not_called()
        self.assertEqual((result["reason"], len(result["unstarted"])), ("batch_budget", 272))

    def test_existing_result_root_refuses_relaunch(self):
        ready = {"frozen": self.frozen, "root": self.root, "packet": {}, "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        with mock.patch.object(driver, "execute_one") as launch:
            with self.assertRaises(RuntimeError):
                driver.execute(ready)
        launch.assert_not_called()

    def test_spent_identity_refuses_second_invocation(self):
        self.fake_launch("answer")
        with mock.patch.object(driver.subprocess, "Popen") as launch:
            with self.assertRaisesRegex(RuntimeError, "spent run ID"):
                driver.execute_one(self.row, self.root, driver.time.monotonic() + 100,
                                   self.frozen["reference_job"], adapter_path=self.root / "fake-adapter.py")
        launch.assert_not_called()

    def test_preflight_rejects_allocation_failure(self):
        packet = locations.resolve_paths(json.loads(driver.PACKET.read_text()))
        frozen = json.loads(json.dumps(self.frozen))
        for name in ("selection", "score", "locations"):
            frozen["implementation"][name + "_py_sha256"] = driver.digest(driver.HERE / (name + ".py"))
        frozen["reference_job"]["adapter_sha256"] = hashlib.sha256(
            (driver.BENCH / "run.py").read_bytes() + (driver.BENCH / "exec_solver.py").read_bytes()).hexdigest()
        runner_env = {"PATH": "/fixture/bin", "LANG": "C",
                      "XDG_RUNTIME_DIR": "/fixture/runtime",
                      "DBUS_SESSION_BUS_ADDRESS": "unix:path=/fixture/runtime/bus"}
        with (mock.patch.dict(os.environ, runner_env, clear=True),
              mock.patch.object(driver, "packet_and_selection", return_value=(packet, frozen)),
              mock.patch.object(driver, "verify_pin"),
              mock.patch.object(driver, "verify_runtime_pins", autospec=True) as runtime_pins,
              mock.patch.object(driver, "materialize_and_check", return_value=self.root),
              mock.patch.object(driver.shutil, "which", return_value="/fixture/bin/runexec"),
              mock.patch.object(run, "cgroup_preflight", autospec=True,
                                side_effect=RuntimeError("no delegated memory")) as allocation):
            with self.assertRaisesRegex(RuntimeError, "^no delegated memory$"):
                driver.preflight()
        runtime_pins.assert_called_once_with(packet)
        allocation.assert_called_once_with(driver.CORES, runner_env)

    def test_full_preflight_real_host_without_solver_launch(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        source = self.frozen["source"]["m08"]["path"]
        with mock.patch.object(driver.selection, "M08", Path(source)):
            ready = driver.preflight()
        self.assertEqual(len(ready["frozen"]["reference_job"]["requests"]), 272)
        self.assertEqual(ready["runexec_version"], ready["packet"]["runtime_pins"]["runexec_version"])
        self.assertTrue(set(driver.CORES).issubset(ready["effective_affinity"]))

    def test_pidfd_capture_refuses_changed_child_identity(self):
        child_pid = 999997
        before = {"pid": child_pid, "parent_pid": 424242, "pgid": child_pid,
                  "session_id": child_pid, "start_ticks": 7}
        after = {**before, "start_ticks": 8}
        fd = os.open("/dev/null", os.O_RDONLY)
        with (mock.patch.object(driver, "direct_children", return_value=[child_pid]),
              mock.patch.object(driver, "matching_runexec_child", return_value=True),
              mock.patch.object(driver, "proc_identity", side_effect=[before, after]),
              mock.patch.object(driver.os, "pidfd_open", return_value=fd),
              mock.patch.object(driver.os, "close", wraps=os.close) as close):
            self.assertIsNone(driver.capture_runexec(FakeProcess(None), self.root, None))
            close.assert_called_once_with(fd)

    def test_pidfd_signal_refuses_exited_identity_without_numeric_fallback(self):
        child = driver.subprocess.Popen([sys.executable, "-c", "pass"], start_new_session=True)
        pidfd = os.pidfd_open(child.pid)
        child.wait(timeout=2)
        errors = []
        try:
            with mock.patch.object(driver.os, "killpg", side_effect=AssertionError("numeric fallback")):
                self.assertFalse(driver.owned_group_alive({"pidfd": pidfd}))
                driver.signal_owned_group({"pidfd": pidfd}, signal.SIGTERM, errors)
            self.assertEqual(errors, [])
        finally:
            os.close(pidfd)

    def test_changed_wrapper_after_preflight_blocks_before_reservation(self):
        root = self.root / "new-batch"
        root.mkdir()
        payload = root / "input.smt2"
        binary = root / "fake-binary"
        wrapper = root / "fake-wrapper"
        for path, content in ((payload, b"original"), (binary, b"binary"), (wrapper, b"wrapper")):
            path.write_bytes(content)
        pin = lambda path: {"path": str(path), "bytes": path.stat().st_size,
                            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        frozen = json.loads(json.dumps(self.frozen))
        frozen["cases"] = [frozen["cases"][0]]
        frozen["cases"][0].update({"bytes": payload.stat().st_size, "sha256": pin(payload)["sha256"]})
        frozen["reference_job"]["requests"] = [frozen["reference_job"]["requests"][0]]
        row = frozen["reference_job"]["requests"][0]
        row["request"]["argv"] = [str(binary), str(payload)]
        frozen["reference_job"]["comparator_pins"]["cvc5"].update({"binary": pin(binary),
                                                                       "wrapper": pin(wrapper)})
        ready = {"frozen": frozen, "root": root,
                 "packet": locations.resolve_paths(json.loads(driver.PACKET.read_text())), "host": {},
                 "host_load": (0, 0, 0), "effective_affinity": driver.CORES,
                 "runexec_version": "fake"}
        wrapper.write_bytes(b"changed")
        with mock.patch.object(driver, "execute_one") as launch:
            summary = driver.execute(ready)
        launch.assert_not_called()
        self.assertIn("pinned file drift", summary["reason"])
        self.assertEqual(summary["unstarted"], [row["request"]["run_id"]])
        self.assertFalse((root / "results" / "attempts.jsonl").exists())

    def test_missing_scope_stops_separate_owned_child_group(self):
        row = json.loads(json.dumps(self.row))
        row["request"]["output_dir"] = str(self.root / "results")
        row["request"]["argv"] = [sys.executable, str(driver.BENCH / "synthetic_solver.py"), "nominal"]
        script = self.root / "fake-adapter.py"
        script.write_text('''import json, pathlib, signal, subprocess, sys, time
request = json.load(open(sys.argv[1]))
job_dir = pathlib.Path(request["output_dir"]) / request["run_id"]
job_dir.mkdir()
child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(20)"], start_new_session=True)
def terminate(_signum, _frame):
    child.wait(timeout=1)
    sys.exit(0)
signal.signal(signal.SIGTERM, terminate)
(job_dir / "runner.identity").write_text(json.dumps({"pid": child.pid, "launched_monotonic": time.monotonic()}))
time.sleep(20)
''')
        run_id = self.row["request"]["run_id"]
        marker = self.root / "results" / run_id / "runner.identity"
        try:
            with (mock.patch.object(driver, "scope_for", return_value=None),
                  mock.patch.object(driver, "OUTER_SECONDS", 0.4)):
                observed = driver.execute_one(row, self.root, driver.time.monotonic() + 100,
                                              self.frozen["reference_job"], adapter_path=script)
            self.assertIsNotNone(observed["runexec_identity"])
            self.assertEqual(observed["runexec_identity"]["pid"], locations.resolve_paths(json.loads(marker.read_text()))["pid"])
            self.assertFalse(observed["cleanup"]["runexec_group_after_cleanup"])
            self.assertLessEqual(observed["cleanup"]["cleanup_elapsed_seconds"], 2)
            self.assertFalse(driver.run.group_alive(observed["runexec_identity"]["pgid"]))
            self.assertEqual(len(driver.ledger_rows(self.root / "results" / "attempts.jsonl")), 1)
        finally:
            if marker.exists():
                child_pid = locations.resolve_paths(json.loads(marker.read_text()))["pid"]
                if driver.run.group_alive(child_pid):
                    os.killpg(child_pid, signal.SIGKILL)

    def test_missing_scope_and_marker_stops_matching_direct_child(self):
        row = json.loads(json.dumps(self.row))
        row["request"]["output_dir"] = str(self.root / "results")
        row["request"]["argv"] = [sys.executable, str(driver.BENCH / "synthetic_solver.py"), "nominal"]
        script = self.root / "fake-adapter-no-marker.py"
        script.write_text('''import json, pathlib, signal, subprocess, sys, time
request = json.load(open(sys.argv[1]))
job_dir = pathlib.Path(request["output_dir"]) / request["run_id"]
job_dir.mkdir()
child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(20)",
                          "--no-container", "--output", str(job_dir / "tool.output")],
                         start_new_session=True)
def terminate(_signum, _frame):
    child.wait(timeout=1)
    sys.exit(0)
signal.signal(signal.SIGTERM, terminate)
(job_dir / "child.pid").write_text(str(child.pid))
time.sleep(20)
''')
        job_dir = self.root / "results" / row["request"]["run_id"]
        child_pid_file = job_dir / "child.pid"
        try:
            with (mock.patch.object(driver, "scope_for", return_value=None),
                  mock.patch.object(driver, "OUTER_SECONDS", 0.4)):
                observed = driver.execute_one(row, self.root, driver.time.monotonic() + 100,
                                              self.frozen["reference_job"], adapter_path=script)
            self.assertIsNotNone(observed["runexec_identity"])
            self.assertEqual(observed["runexec_identity"]["pid"], int(child_pid_file.read_text()))
            self.assertFalse(observed["cleanup"]["runexec_group_after_cleanup"])
            self.assertLessEqual(observed["cleanup"]["cleanup_elapsed_seconds"], 2)
            self.assertFalse(driver.run.group_alive(observed["runexec_identity"]["pgid"]))
        finally:
            if child_pid_file.exists():
                child_pid = int(child_pid_file.read_text())
                if driver.run.group_alive(child_pid):
                    os.killpg(child_pid, signal.SIGKILL)

    def test_mutated_schedule_and_packet_rejected(self):
        altered = json.loads(json.dumps(self.frozen))
        altered["reference_job"]["requests"][0]["request"]["wall_seconds"] = 5
        with self.assertRaises(RuntimeError):
            driver.check_schedule(altered, altered)
        with mock.patch.object(driver, "digest", return_value="wrong"):
            with self.assertRaises(RuntimeError):
                driver.packet_and_selection()


if __name__ == "__main__":
    unittest.main()
