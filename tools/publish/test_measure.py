from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import signal
import shutil
import stat
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import measure


class ResourceMeasurementTests(unittest.TestCase):
    def test_cgroup_peak_uses_the_current_nonroot_group(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            proc = root / "proc"
            proc.write_text("0::/job/subgroup\n")
            path = root / "cgroup/job/subgroup/memory.peak"
            path.parent.mkdir(parents=True)
            path.write_text("73400320\n")
            found = measure.cgroup_peak(proc, root / "cgroup")
            self.assertEqual(found, path)
            self.assertEqual(measure.peak(found), 73400320)
            path.unlink()
            with self.assertRaises(ValueError):
                measure.cgroup_peak(proc, root / "cgroup")

    def test_ram_parsing_and_invalid_peak(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "memory"
            path.write_text("MemTotal: 8000000 kB\n")
            self.assertEqual(measure.memory_total(path), 8192000000)
            path.write_text("-1\n")
            with self.assertRaises(ValueError):
                measure.peak(path)

    def test_disjoint_peaks_have_a_conservative_combined_bound(self):
        record = {"workload_tree_peak_bytes": 70, "runner_ram_bytes": 100,
                  "measurement_complete": True, "status": "success"}
        self.assertEqual(measure.combined(record, 20)["job_peak_upper_bound_bytes"], 90)
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            output = Path(temporary) / "resources.json"
            self.assertTrue(measure.save(record, output))
            self.assertFalse(measure.save(measure.combined(record, 30), output))
            self.assertFalse(measure.save(measure.combined(record, 40), output))
            measure.combined(record, None)
            self.assertFalse(measure.save(record, output))
        self.assertEqual(record["coverage"], "workload-only")
        self.assertIsNone(record["job_peak_upper_bound_bytes"])

    def test_incomplete_or_failed_records_never_pass_and_are_atomically_replaced(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            output = Path(temporary) / "resources.json"
            record = {"workload_tree_peak_bytes": None, "runner_ram_bytes": 100,
                      "measurement_complete": False, "status": "starting"}
            self.assertFalse(measure.save(measure.combined(record, 20), output))
            self.assertIsNone(json.loads(output.read_text())["workload_tree_peak_bytes"])
            record.update(workload_tree_peak_bytes=10, status="failed", measurement_complete=True)
            self.assertFalse(measure.save(measure.combined(record, 20), output))
            self.assertEqual(json.loads(output.read_text())["status"], "failed")
            self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o600)
            self.assertEqual([path.name for path in output.parent.iterdir()], ["resources.json"])

    def test_launch_failure_keeps_incomplete_evidence_without_command_or_environment(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()) as console:
            output = Path(temporary) / "resources.json"
            args = SimpleNamespace(out=output, system_scope=False, command=["sensitive-command-value"])
            with patch.object(measure, "cgroup_peak", side_effect=ValueError("sensitive-environment-value")):
                self.assertEqual(measure.observe(args), 1)
            record = json.loads(output.read_text())
            self.assertFalse(record["measurement_complete"])
            self.assertEqual(record["status"], "incomplete")
            self.assertEqual(record["measurement_error"], "ValueError")
            self.assertIsNone(record["exit_code"])
            self.assertNotIn("sensitive-", output.read_text() + console.getvalue())

    def test_finish_does_not_promote_an_interrupted_observer_to_success(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            output = Path(temporary) / "resources.json"
            record = {"workload_tree_peak_bytes": None, "runner_ram_bytes": 100,
                      "measurement_complete": False, "status": "running"}
            measure.save(measure.combined(record, 20), output)
            path = Path(temporary) / "memory.peak"
            path.write_text("30\n")
            with patch("sys.argv", ["measure.py", "--out", str(output), "--finish"]), \
                    patch.object(measure, "cgroup_peak", return_value=path):
                self.assertEqual(measure.main(), 1)
            self.assertFalse(json.loads(output.read_text())["measurement_complete"])

    def test_counters_are_reported_as_available_and_not_invented_after_teardown(self):
        with tempfile.TemporaryDirectory() as temporary:
            peak = Path(temporary) / "memory.peak"
            events = peak.with_name("memory.events")
            peak.write_text("64\n")
            events.write_text("max 4\noom 2\noom_kill 1\n")
            record = {}
            self.assertTrue(measure.sample(record, peak))
            self.assertEqual(record["memory_events"]["oom_kill"], 1)
            self.assertEqual(record["observed_workload_peak_bytes"], 64)
            events.unlink()
            self.assertFalse(measure.sample(record, peak))
            self.assertEqual(record["memory_events"]["oom_kill"], 1)

    def test_privileged_scope_preserves_build_environment_and_reference_rejection_hides_secrets(self):
        child = SimpleNamespace(stdin=io.StringIO(), stdout=io.StringIO(""), wait=lambda **kwargs: 1)
        reference = measure.SystemUnitReference()
        with patch.object(subprocess, "Popen", return_value=child) as launch, \
                patch.dict("os.environ", {"DENY_TERMS": "sensitive-environment-value"}):
            with self.assertRaises(ValueError):
                reference.retain("axiom-ci-test.scope")
            arguments = launch.call_args
            self.assertEqual(arguments.args[0][:2], ["sudo", "-n"])
            self.assertEqual(set(arguments.kwargs["env"]), {"PATH"})
            self.assertNotIn("sensitive-environment-value", str(arguments))
        reference.close()
        expected = {"CARGO_BUILD_JOBS": "1", "CARGO_PROFILE_TEST_DEBUG": "0",
                    "CARGO_PROFILE_TEST_LTO": "off", "CARGO_PROFILE_TEST_OPT_LEVEL": "1"}
        code, record, checkpoint, received, calls = self.hosted_observation(expected=expected)
        self.assertEqual(code, 0)
        self.assertEqual(received, expected)

    def hosted_observation(self, final_peak="73\n", final_events=None, expected=None, stop_code=0,
                           wrong_owner=False):
        events = "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\noom_group_kill 0\nsock_throttled 0\n"
        if final_events is None:
            final_events = events
        expected = expected or {}
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            root = Path(temporary)
            group = root / "cgroup"
            parent = group / "system.slice/axiomcitest.slice"
            child = parent / ("unrelated.scope" if wrong_owner else "axiom-ci-test.scope")
            child.mkdir(parents=True)
            child_peak = child / "memory.peak"
            child_peak.write_text("5\n")
            child_peak.with_name("memory.events").write_text(events)
            parent_peak = parent / "memory.peak"
            parent_peak.write_text("5\n")
            parent_peak.with_name("memory.events").write_text(events)
            setup_peak = group / "memory.peak"
            setup_peak.write_text("11\n")
            proc = root / "proc-cgroup"
            proc.write_text("0::/system.slice/axiomcitest.slice/" + child.name + "\n")
            self.assertEqual(measure.cgroup_peak(proc, group), child_peak)
            received = root / "received"
            payload = ("import json,os,sys; from pathlib import Path; "
                       "Path(sys.argv[1]).write_text(json.dumps({name:os.environ.get(name) for name in sys.argv[2:]}))")
            args = SimpleNamespace(out=root / "resources.json", system_scope=True,
                                   command=[sys.executable, "-c", payload, str(received), *expected])
            real_popen = subprocess.Popen
            calls = []
            checkpoint = {}

            def sudo_scope(command):
                self.assertEqual(command[:2], ["sudo", "-n"])
                self.assertIn("--slice=axiomcitest.slice", command)
                names = next(item.split("=", 1)[1] for item in command if item.startswith("--preserve-env="))
                scrubbed = {name: os.environ[name] for name in names.split(",") if name in os.environ}
                address = command[command.index("--socket") + 1]
                payload = command[command.index("--") + 1:]
                bridge = ("import os,socket,sys; s=socket.socket(socket.AF_UNIX); s.connect(sys.argv[1]); "
                          "s.sendall(os.fsencode(sys.argv[2])+b'\\n'); assert s.recv(1)==b'G'; s.close(); "
                          "os.execvpe(sys.argv[3],sys.argv[3:],os.environ)")
                return real_popen([sys.executable, "-c", bridge, address, str(child_peak), *payload], env=scrubbed,
                                  stderr=subprocess.DEVNULL)

            def control(args, *command):
                calls.append(command)
                if command[0] == "stop":
                    self.assertEqual(command[1:], ("axiomcitest.slice",))
                    if not stop_code:
                        shutil.rmtree(parent)
                    return subprocess.CompletedProcess(command, stop_code, "")
                if command[0] == "kill":
                    self.assertEqual(command[-1], "axiom-ci-test.scope")
                    return subprocess.CompletedProcess(command, 0, "")
                if command[-1:] == ("--property=ActiveState",) and len(command) == 3:
                    return subprocess.CompletedProcess(command, 0, "ActiveState=inactive\n")
                checkpoint.update(json.loads(args.out.read_text()))
                shutil.rmtree(child, ignore_errors=True)
                if final_peak is None:
                    parent_peak.unlink(missing_ok=True)
                else:
                    parent_peak.write_text(final_peak)
                if final_events is False:
                    parent_peak.with_name("memory.events").unlink(missing_ok=True)
                else:
                    parent_peak.with_name("memory.events").write_text(final_events)
                return subprocess.CompletedProcess(command, 0,
                                                   "MemoryPeak=[not set]\nResult=success\nActiveState=inactive\n")

            with patch.dict(os.environ, {"PATH": os.environ["PATH"], **expected}, clear=True), \
                    patch.object(measure.uuid, "uuid4", return_value=SimpleNamespace(hex="test")), \
                    patch.object(measure, "CGROUP", group), \
                    patch.object(measure, "memory_total", return_value=1000), \
                    patch.object(measure, "cgroup_peak", return_value=setup_peak), \
                    patch.object(measure, "SystemUnitReference"), \
                    patch.object(measure, "control", side_effect=control), \
                    patch.object(subprocess, "Popen", side_effect=sudo_scope):
                code = measure.observe(args)
            record = json.loads(args.out.read_text())
            if not stop_code:
                self.assertFalse(parent.exists())
            return code, record, checkpoint, json.loads(received.read_text()) if received.exists() else None, calls

    def test_hosted_teardown_uses_exact_parent_peak_and_ignores_unset_scope_peak(self):
        code, record, checkpoint, _, calls = self.hosted_observation()
        self.assertEqual(code, 0)
        self.assertEqual(checkpoint["observed_workload_peak_bytes"], 5)
        self.assertEqual(record["workload_tree_peak_bytes"], 73)
        self.assertEqual(record["job_peak_upper_bound_bytes"], 84)
        self.assertTrue(record["measurement_complete"])
        self.assertTrue(record["memory_events_final"])
        self.assertTrue(record["slice_cleanup_complete"])
        self.assertEqual(record["memory_events"]["sock_throttled"], 0)
        self.assertEqual(calls[-1], ("stop", "axiomcitest.slice"))

    def test_missing_or_invalid_final_parent_counters_remain_incomplete_with_diagnostics(self):
        for options, filename in (({"final_peak": None}, "memory.peak"),
                                  ({"final_peak": "-1\n"}, "memory.peak"),
                                  ({"final_peak": "max\n"}, "memory.peak"),
                                  ({"final_events": False}, "memory.events"),
                                  ({"final_events": "oom -1\noom_kill 0\n"}, "memory.events"),
                                  ({"final_events": "oom 0 extra\n"}, "memory.events")):
            with self.subTest(options=options):
                code, record, checkpoint, _, _ = self.hosted_observation(**options)
                self.assertEqual(code, 1)
                self.assertFalse(record["measurement_complete"])
                self.assertEqual(record["status"], "incomplete")
                self.assertIsNone(record["workload_tree_peak_bytes"])
                self.assertIsNone(record["job_peak_upper_bound_bytes"])
                self.assertEqual(record["observed_workload_peak_bytes"], 5)
                self.assertTrue(record["measurement_error_message"])
                self.assertTrue(record["measurement_error_path"].endswith("/axiomcitest.slice/" + filename))
                self.assertTrue(record["slice_cleanup_complete"])

    def test_owned_slice_cleanup_failure_and_wrong_scope_are_fatal(self):
        code, record, _, _, _ = self.hosted_observation(stop_code=1)
        self.assertEqual(code, 1)
        self.assertFalse(record["measurement_complete"])
        self.assertFalse(record["slice_cleanup_complete"])
        self.assertEqual(record["measurement_error_path"], "systemd:axiomcitest.slice:stop")
        code, record, _, received, _ = self.hosted_observation(wrong_owner=True)
        self.assertNotEqual(code, 0)
        self.assertFalse(record["measurement_complete"])
        self.assertEqual(record["measurement_error_path"], "observer:cgroup")
        self.assertIsNone(received)

    def test_system_scope_stop_uses_noninteractive_privilege(self):
        with patch.object(subprocess, "run", return_value=SimpleNamespace(returncode=0)) as run:
            measure.stop_slice(SimpleNamespace(system_scope=True), "axiomcitest.slice")
        self.assertEqual(run.call_args.args[0], ["sudo", "-n", "systemctl", "stop", "axiomcitest.slice"])

    def test_finish_records_missing_resource_path_and_message_and_stays_fatal(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            output = Path(temporary) / "resources.json"
            record = {"workload_tree_peak_bytes": 70, "runner_ram_bytes": 100,
                      "measurement_complete": True, "status": "success"}
            measure.save(measure.combined(record, 20), output)
            missing = Path(temporary) / "memory.peak"
            with patch("sys.argv", ["measure.py", "--out", str(output), "--finish"]), \
                    patch.object(measure, "cgroup_peak", return_value=missing):
                self.assertEqual(measure.main(), 1)
            record = json.loads(output.read_text())
            self.assertFalse(record["measurement_complete"])
            self.assertEqual(record["measurement_error"], "FileNotFoundError")
            self.assertEqual(record["measurement_error_path"], str(missing))
            self.assertIn("No such file", record["measurement_error_message"])


    def test_resource_parser_diagnostics_name_the_failing_file(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for filename, content, parse in (
                    ("meminfo", "MemTotal: broken kB\n", measure.memory_total),
                    ("cgroup", "0::/../unrelated\n", measure.cgroup_peak),
                    ("memory.peak", "[not set]\n", measure.peak)):
                with self.subTest(filename=filename):
                    path = root / filename
                    path.write_text(content)
                    with self.assertRaises(measure.ResourceError) as raised:
                        parse(path)
                    details = measure.error_details(raised.exception)
                    self.assertEqual(details["class"], "ValueError")
                    self.assertEqual(details["path"], str(path))
                    self.assertTrue(details["message"])

    def test_top_level_finish_error_reports_record_path(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "resources.json"
            path.write_text("broken JSON")
            result = subprocess.run([sys.executable, str(Path(measure.__file__)), "--out", str(path), "--finish"],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn(str(path), result.stderr)
            self.assertIn("invalid resource record JSON", result.stderr)
            self.assertIn("JSONDecodeError", result.stderr)

    def test_shutdown_kills_an_owned_tree_even_when_term_is_ignored_or_launcher_exited(self):
        def alive(pid):
            try:
                return Path(f"/proc/{pid}/stat").read_text().rsplit(") ", 1)[1].split()[0] != "Z"
            except (FileNotFoundError, ProcessLookupError):
                return False

        child = "import signal,time; signal.signal(signal.SIGTERM,signal.SIG_IGN); print('ready',flush=True); time.sleep(30)"
        for exit_parent in (False, True):
            with self.subTest(exit_parent=exit_parent):
                code = ("import subprocess,sys,signal,time; signal.signal(signal.SIGTERM,signal.SIG_IGN); "
                        f"p=subprocess.Popen([sys.executable,'-c',{child!r}],stdout=subprocess.PIPE,text=True); "
                        "p.stdout.readline(); print(p.pid,flush=True); " +
                        ("raise SystemExit(0)" if exit_parent else "time.sleep(30)"))
                process = subprocess.Popen([sys.executable, "-c", code], start_new_session=True,
                                           stdout=subprocess.PIPE, text=True)
                try:
                    pid = int(process.stdout.readline())
                    if exit_parent:
                        process.wait(timeout=measure.CLEANUP_SECONDS)
                    os.killpg(process.pid, signal.SIGTERM)
                    self.assertTrue(alive(pid))

                    def owned_control(args, *command):
                        if command[0] == "kill":
                            self.assertIn("--kill-whom=all", command)
                            if "--signal=KILL" in command:
                                os.killpg(process.pid, signal.SIGKILL)
                            return subprocess.CompletedProcess(command, 0, "")
                        state = "active" if alive(pid) else "inactive"
                        return subprocess.CompletedProcess(command, 0, "ActiveState=" + state + "\n")

                    with patch.object(measure, "control", side_effect=owned_control):
                        self.assertTrue(measure.shutdown(SimpleNamespace(), "owned-test.scope", process))
                    self.assertFalse(alive(pid))
                    self.assertIsNotNone(process.poll())
                finally:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=measure.CLEANUP_SECONDS)
                    process.stdout.close()


if __name__ == "__main__":
    unittest.main()
