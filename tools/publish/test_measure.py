from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import signal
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
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            root = Path(temporary)
            group = root / "cgroup"
            group.mkdir()
            peak = group / "memory.peak"
            peak.write_text("5\n")
            peak.with_name("memory.events").write_text("oom 0\noom_kill 0\n")
            received = root / "received"
            expected = {"CARGO_BUILD_JOBS": "1", "CARGO_PROFILE_TEST_DEBUG": "0",
                        "CARGO_PROFILE_TEST_LTO": "off", "CARGO_PROFILE_TEST_OPT_LEVEL": "1"}
            payload = ("import json,os,sys; from pathlib import Path; "
                       "Path(sys.argv[1]).write_text(json.dumps({name:os.environ.get(name) for name in sys.argv[2:]}))")
            args = SimpleNamespace(out=root / "resources.json", system_scope=True,
                                   command=[sys.executable, "-c", payload, str(received), *expected])
            real_popen = subprocess.Popen

            def sudo_scope(command):
                names = next(item.split("=", 1)[1] for item in command if item.startswith("--preserve-env="))
                scrubbed = {name: os.environ[name] for name in names.split(",") if name in os.environ}
                address = command[command.index("--socket") + 1]
                payload = command[command.index("--") + 1:]
                bridge = ("import os,socket,sys; s=socket.socket(socket.AF_UNIX); s.connect(sys.argv[1]); "
                          "s.sendall(os.fsencode(sys.argv[2])+b'\\n'); assert s.recv(1)==b'G'; s.close(); "
                          "os.execvpe(sys.argv[3],sys.argv[3:],os.environ)")
                return real_popen([sys.executable, "-c", bridge, address, str(peak), *payload], env=scrubbed)

            with patch.dict(os.environ, {"PATH": os.environ["PATH"], **expected}, clear=True), \
                    patch.object(measure, "CGROUP", group), \
                    patch.object(measure, "cgroup_peak", return_value=peak), \
                    patch.object(measure, "SystemUnitReference"), \
                    patch.object(measure, "unit_status", return_value=(7, "success", "inactive")), \
                    patch.object(subprocess, "Popen", side_effect=sudo_scope):
                self.assertEqual(measure.observe(args), 0)
            self.assertEqual(json.loads(received.read_text()), expected)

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
