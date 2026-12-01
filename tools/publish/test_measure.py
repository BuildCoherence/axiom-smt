from contextlib import contextmanager, redirect_stdout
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
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import measure


class ResourceMeasurementTests(unittest.TestCase):
    def test_memory_ceiling_reads_ancestors_and_refuses_missing_or_invalid_controls(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            child = root / "child"
            child.mkdir()
            for directory, memory, swap in ((root, "80", "0"), (child, "100", "max")):
                (directory / "memory.max").write_text(memory)
                (directory / "memory.swap.max").write_text(swap)
            location = measure.CgroupLocation(child, root, Path("/bounded"), "/child")
            with patch.object(measure, "cgroup_location", return_value=location):
                self.assertEqual(measure.memory_limits(), {"memory.max": 80, "memory.swap.max": 0})
                self.assertTrue(measure.memory_bounded(90, require=True))
                self.assertFalse(measure.memory_bounded(70))
                with self.assertRaises(measure.ResourceError):
                    measure.memory_bounded(70, require=True)
                for bad in (0, -1, None, True):
                    with self.subTest(bad=bad), self.assertRaises(ValueError):
                        measure.memory_bounded(bad)
                (root / "memory.swap.max").unlink()
                with self.assertRaises(measure.ResourceError):
                    measure.memory_bounded(90)
                (root / "memory.swap.max").write_text("invalid")
                with self.assertRaises(measure.ResourceError):
                    measure.memory_bounded(90)

    def test_bounded_scope_refuses_oom_counters_before_accepting_evidence(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "memory.max").write_text("100")
            (root / "memory.swap.max").write_text("0")
            (root / "memory.events").write_text("oom 1\noom_kill 0\n")
            with patch.object(measure, "cgroup_location", return_value=measure.CgroupLocation(root, root, Path("/bounded"), "/")):
                with self.assertRaisesRegex(measure.ResourceError, "OOM"):
                    measure.memory_bounded(100, require=True, check_oom=True)

    def test_bounded_scope_rejects_nonhierarchical_events_before_workload_launch(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()):
            root = Path(temporary)
            marker = root / "started"
            args = SimpleNamespace(out=root / "resources.json", system_scope=False, memory_max=128 * 1024 ** 2,
                command=[sys.executable, "-c", "from pathlib import Path; import sys; Path(sys.argv[1]).touch()", str(marker)])
            location = measure.CgroupLocation(root, root, Path("/bounded"), "/", True)
            with patch.object(measure, "cgroup_location", return_value=location), \
                    patch.object(subprocess, "Popen") as launch:
                self.assertEqual(measure.observe(args), 1)
                launch.assert_not_called()
                with self.assertRaisesRegex(measure.ResourceError, "memory_localevents"):
                    measure.memory_bounded(args.memory_max, require=True)
            self.assertFalse(marker.exists())
            record = json.loads(args.out.read_text())
            self.assertEqual(record["measurement_error_path"], "/proc/self/mountinfo")
            self.assertIn("memory_localevents", record["measurement_error_message"])
            self.assertFalse(record["measurement_complete"])
            self.assertEqual(record["status"], "incomplete")
        with patch.object(measure, "require_hierarchical_events", side_effect=AssertionError("uncapped scope changed")):
            self.assertEqual(self.hosted_observation()[0], 0)

    def test_memory_ceiling_rejects_incompatible_cli_backends_without_workload(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = str(Path(temporary) / "resources.json")
            for options in (("--memory-max", "0"), ("--memory-max", "-1"),
                            ("--memory-max", "100", "--job-cgroup"), ("--memory-max", "100", "--finish")):
                with self.subTest(options=options), patch("sys.argv", ["measure.py", "--out", output, *options, "--", "true"]), \
                        patch.object(measure, "observe") as observe, redirect_stdout(io.StringIO()):
                    with self.assertRaises(SystemExit):
                        measure.main()
                    observe.assert_not_called()

    def test_real_bounded_scope_normal_oom_descendants_and_sibling_movement(self):
        environment = dict(os.environ)
        runtime = Path(environment.get("XDG_RUNTIME_DIR", "/run/user/" + str(os.getuid())))
        if not (runtime / "bus").is_socket():
            self.skipTest("user systemd bus unavailable for bounded scope integration")
        environment.setdefault("XDG_RUNTIME_DIR", str(runtime))
        environment.setdefault("DBUS_SESSION_BUS_ADDRESS", "unix:path=" + str(runtime / "bus"))
        try:
            with patch.dict(os.environ, environment):
                reference = measure.UnitReference(False)
                reference.close()
        except (OSError, ValueError):
            self.skipTest("user systemd connection unavailable for bounded scope integration")
        with tempfile.TemporaryDirectory(prefix="bounded-scope-") as temporary:
            root = Path(temporary)
            ceiling = 128 * 1024 ** 2
            executable = str(Path(measure.__file__).resolve())
            paths = (str(Path(measure.__file__).resolve().parent), str(root))
            programs = {
                "normal": "import os; assert os.environ['BOUND_TEST']=='yes'; print('bounded')",
                "default": "import os; assert os.environ['BOUND_TEST']=='yes'; print('bounded default')",
                "oom": "allocation=bytearray(256*1024**2); print(len(allocation))",
                "descendant": "import subprocess,sys; subprocess.run([sys.executable,'-c','allocation=bytearray(256*1024**2)']); print('parent survived')",
                "sibling": ("import json,os,subprocess,sys; sys.path.insert(0,sys.argv[1]); import measure; "
                    "assert measure.memory_bounded(int(sys.argv[3]),require=True); "
                    "p=subprocess.run([sys.executable,sys.argv[4],'--out',sys.argv[2]+'/sibling.json','--',sys.executable,'-c',"
                    "\"import sys; sys.path.insert(0,sys.argv[1]); import measure; "
                    "assert not measure.memory_bounded(int(sys.argv[2])); print('escaped marker rejected')\","
                    "sys.argv[1],sys.argv[3]],capture_output=True,text=True); "
                    "assert p.returncode==0,(p.returncode,p.stdout,p.stderr); print(p.stdout)")
            }
            for name, program in programs.items():
                with self.subTest(name=name):
                    maximum = 16 * 1024 ** 3 if name == "default" else ceiling
                    output = root / (name + ".json")
                    command = [sys.executable, executable, "--memory-max", str(maximum), "--out", str(output), "--",
                               sys.executable, "-c", program, *paths, str(maximum), executable]
                    before = time.monotonic()
                    result = subprocess.run(command, env=dict(environment, BOUND_TEST="yes", _AXIOM_SMT_GATE_LEASE="1"),
                                            capture_output=True, text=True, timeout=30)
                    record = json.loads(output.read_text())
                    self.assertTrue(record["slice_cleanup_complete"], result.stderr)
                    self.assertTrue(record["workload_memory_limit_verified"])
                    self.assertLessEqual(record["workload_memory_max_bytes"], maximum)
                    self.assertEqual(record["workload_memory_swap_max_bytes"], 0)
                    if name in ("oom", "descendant"):
                        self.assertNotEqual(result.returncode, 0, result.stdout)
                        self.assertNotEqual(record["status"], "success")
                        self.assertGreater(record["memory_events"]["oom"], 0)
                    else:
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    print(json.dumps({"bounded_case": name, "seconds": time.monotonic()-before,
                                      "peak_bytes": record["workload_tree_peak_bytes"], "cap_bytes": maximum,
                                      "effective_cap_bytes": record["workload_memory_max_bytes"],
                                      "swap_bytes": record["workload_memory_swap_max_bytes"],
                                      "memory_events": record["memory_events"],
                                      "cleanup_complete": record["slice_cleanup_complete"], "status": record["status"]}))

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

    def test_system_scope_preserves_verification_and_matrix_context(self):
        expected = {"GH_TOKEN": "synthetic-read-token", "GITHUB_REPOSITORY": "owner/repo",
                    "GITHUB_SHA": "a" * 40, "GITHUB_REF_NAME": "relay/test",
                    "GITHUB_EVENT_NAME": "push", "GITHUB_EVENT_PATH": "/tmp/event.json",
                    "GITHUB_OUTPUT": "/tmp/job-output", "GITHUB_STEP_SUMMARY": "/tmp/job-summary",
                    "CI_MODE": "reuse", "CI_REUSED_SHA": "b" * 40, "CI_SHELL": "ci-tools",
                    "CI_FEATURE": "proofs-certify", "BV_PRODUCT_TEST": "test_bv_product.BvProductTests.test_proofs_certify_product_executes_checked_bv_path",
                    "AXIOM_BV_PRODUCT_OUT": "/tmp/bv-product",
                    "NEEDS_JSON": "{}", "NIX_REMOTE": "local", "TMPDIR": "/tmp"}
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


class CgroupLayoutTests(unittest.TestCase):
    def fixture(self, root, membership="/tenant/job", mount_root="/tenant", escaped=False):
        mount = root / ("cgroup space\\name" if escaped else "cgroup")
        current = mount / "job"
        current.mkdir(parents=True)
        (current / "cgroup.procs").write_text(str(os.getpid()) + "\n")
        (current / "memory.max").write_text("max\n")
        (mount / "memory.max").write_text("800\n")
        proc, mountinfo = root / "membership", root / "mountinfo"
        proc.write_text("0::" + membership + "\n")
        encode = lambda value: str(value).replace("\\", "\\134").replace(" ", "\\040")
        mountinfo.write_text("42 1 0:1 " + encode(mount_root) + " " + encode(mount) +
                             " rw,nosuid - cgroup2 cgroup2 rw\n")
        return proc, mountinfo, mount, current

    def test_mount_roots_namespace_paths_and_escaped_mounts_resolve_actual_membership(self):
        for membership, mount_root, escaped in (("/tenant/job", "/tenant", False),
                                                ("/job", "/tenant", False),
                                                ("/tenant space/job", "/tenant space", True)):
            with self.subTest(membership=membership), tempfile.TemporaryDirectory() as temporary:
                proc, info, mount, current = self.fixture(Path(temporary), membership, mount_root, escaped)
                location = measure.cgroup_location(proc, info)
                self.assertEqual(location.path, current)
                self.assertEqual(location.mount, mount)
                self.assertEqual(location.root, Path(mount_root))
                with patch.object(measure, "memory_total", return_value=1000):
                    self.assertEqual(measure.runner_memory(location), 800)
                (current / "memory.max").write_text("600\n")
                with patch.object(measure, "memory_total", return_value=1000):
                    self.assertEqual(measure.runner_memory(location), 600)

    def test_ambiguous_or_missing_membership_is_rejected_with_its_source(self):
        with tempfile.TemporaryDirectory() as temporary:
            proc, info, mount, current = self.fixture(Path(temporary))
            duplicate = mount / "tenant/job"
            duplicate.mkdir(parents=True)
            (duplicate / "cgroup.procs").write_text(str(os.getpid()))
            with self.assertRaises(measure.ResourceError) as error:
                measure.cgroup_location(proc, info)
            self.assertEqual(error.exception.path, str(info))
            proc.write_text("0::/../outside\n")
            with self.assertRaises(measure.ResourceError) as error:
                measure.cgroup_location(proc, info)
            self.assertEqual(error.exception.path, str(proc))
            proc.write_text("0::/job\n0::/other\n")
            with self.assertRaises(measure.ResourceError):
                measure.cgroup_location(proc, info)
            proc.write_text("0::/missing\n")
            with self.assertRaises(measure.ResourceError) as error:
                measure.cgroup_location(proc, info)
            self.assertTrue(error.exception.path.endswith("cgroup.procs"))

    def test_live_namespace_shadowed_outside_root_mount_is_ignored(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            mount = root / "cgroup"
            mount.mkdir()
            (mount / "cgroup.procs").write_text(str(os.getpid()))
            proc, info = root / "membership", root / "mountinfo"
            proc.write_text("0::/\n")
            info.write_text(
                f"2236 2234 0:22 /../../../../.. {mount} rw,nosuid,nodev,noexec,relatime "
                "- cgroup2 cgroup2 rw,nsdelegate,memory_localevents\n"
                f"2341 2236 0:22 / {mount} rw,relatime "
                "- cgroup2 none rw,nsdelegate,memory_recursiveprot,memory_hugetlb_accounting\n")
            location = measure.cgroup_location(proc, info)
            self.assertEqual(location.path, mount)
            self.assertEqual(location.root, Path("/"))
            self.assertFalse(location.local_events)
            info.write_text(f"2236 2234 0:22 /../../../../.. {mount} rw - cgroup2 cgroup2 rw\n")
            with self.assertRaises(measure.ResourceError) as error:
                measure.cgroup_location(proc, info)
            self.assertEqual(error.exception.path, str(info))

    def test_effective_ram_requires_every_visible_limit_except_true_hierarchy_root(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            proc, info, mount, current = self.fixture(root)
            location = measure.cgroup_location(proc, info)
            for value in ("-1", "bad", "0", ""):
                (current / "memory.max").write_text(value)
                with self.subTest(value=value), patch.object(measure, "memory_total", return_value=1000):
                    with self.assertRaises(measure.ResourceError) as error:
                        measure.runner_memory(location)
                    self.assertEqual(error.exception.path, str(current / "memory.max"))
            (current / "memory.max").write_text("max")
            (mount / "memory.max").unlink()
            with patch.object(measure, "memory_total", return_value=1000):
                with self.assertRaises(measure.ResourceError):
                    measure.runner_memory(location)
                hierarchy = measure.CgroupLocation(current, mount, Path("/"), "/job")
                self.assertEqual(measure.runner_memory(hierarchy), 1000)
                (mount / "memory.peak").write_text("30")
                with self.assertRaises(measure.ResourceError):
                    measure.runner_memory(hierarchy)


class JobCgroupMeasurementTests(unittest.TestCase):
    EVENTS = "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\n"

    @contextmanager
    def fixture(self):
        with tempfile.TemporaryDirectory() as temporary, redirect_stdout(io.StringIO()) as console:
            root = Path(temporary)
            mount = root / "cgroup"
            current = mount / "runner"
            current.mkdir(parents=True)
            for directory in (mount, current):
                (directory / "memory.max").write_text("800\n")
                (directory / "memory.peak").write_text("20\n")
                (directory / "memory.events").write_text(self.EVENTS)
            location = measure.CgroupLocation(current, mount, Path("/tenant"), "/runner")
            args = SimpleNamespace(out=root / "resources.json", command=[sys.executable, "-c", "pass"])
            with patch.object(measure, "cgroup_location", return_value=location), \
                    patch.object(measure, "memory_total", return_value=1000):
                yield args, root, location, console

    def test_success_inherits_environment_and_finish_extends_inclusive_peak_without_summing(self):
        with self.fixture() as (args, root, location, console):
            args.command = [sys.executable, "-c", "import os,sys; from pathlib import Path; "
                            "assert os.environ['MEASURE_TEST']=='sensitive-environment-value'; "
                            "Path(sys.argv[1]).write_text('45')", str(location.mount / "memory.peak")]
            with patch.dict(os.environ, {"MEASURE_TEST": "sensitive-environment-value"}):
                self.assertEqual(measure.observe_job(args), 0)
            record = json.loads(args.out.read_text())
            self.assertEqual(record["coverage"], "job-cgroup-inclusive")
            self.assertEqual(record["job_peak_upper_bound_bytes"], 45)
            self.assertIsNone(record["workload_tree_peak_bytes"])
            self.assertIsNone(record["setup_cgroup_peak_bytes"])
            (location.mount / "memory.peak").write_text("70")
            with patch("sys.argv", ["measure.py", "--out", str(args.out), "--finish"]):
                self.assertEqual(measure.main(), 0)
            self.assertEqual(json.loads(args.out.read_text())["job_peak_upper_bound_bytes"], 70)
            self.assertNotIn("sensitive-environment-value", args.out.read_text() + console.getvalue())

    def test_child_failure_and_signal_remain_failures_at_finish(self):
        for payload, expected, status in (("raise SystemExit(7)", 7, "failed"),
                                          ("import os,signal; os.kill(os.getpid(),signal.SIGTERM)", 143, "signaled")):
            with self.subTest(status=status), self.fixture() as (args, root, location, console):
                args.command = [sys.executable, "-c", payload]
                self.assertEqual(measure.observe_job(args), expected)
                record = json.loads(args.out.read_text())
                self.assertEqual(record["status"], status)
                self.assertTrue(record["measurement_complete"])
                self.assertEqual(measure.finish_job(record, args.out), 1)

    def test_zero_exit_with_oom_increment_is_fatal(self):
        with self.fixture() as (args, root, location, console):
            args.command = [sys.executable, "-c", "from pathlib import Path; import sys; "
                            "Path(sys.argv[1]).write_text('low 0\\nhigh 0\\nmax 0\\noom 1\\noom_kill 1\\n')",
                            str(location.mount / "memory.events")]
            self.assertEqual(measure.observe_job(args), 1)
            record = json.loads(args.out.read_text())
            self.assertFalse(record["measurement_complete"])
            self.assertEqual(record["measurement_error_path"], str(location.mount / "memory.events"))
            self.assertIn("OOM", record["measurement_error_message"])
            self.assertTrue(record["cleanup_complete"])

    def test_nonhierarchical_oom_events_are_rejected(self):
        with self.fixture() as (args, root, location, console):
            local = measure.CgroupLocation(location.path, location.mount, location.root, location.membership, True)
            with patch.object(measure, "cgroup_location", return_value=local):
                self.assertEqual(measure.observe_job(args), 1)
            record = json.loads(args.out.read_text())
            self.assertEqual(record["measurement_error_path"], "/proc/self/mountinfo")
            self.assertIn("memory_localevents", record["measurement_error_message"])

    def test_mount_root_measurement_is_required_before_workload_launch(self):
        with self.fixture() as (args, root, location, console):
            (location.mount / "memory.peak").unlink()
            marker = root / "launched"
            args.command = [sys.executable, "-c", "from pathlib import Path; import sys; "
                            "Path(sys.argv[1]).touch()", str(marker)]
            self.assertEqual(measure.observe_job(args), 1)
            record = json.loads(args.out.read_text())
            self.assertFalse(marker.exists())
            self.assertEqual(record["measurement_error_path"], str(location.mount / "memory.peak"))

    def test_finish_rejects_oom_bad_peak_missing_events_and_changed_membership(self):
        for defect in ("oom", "peak", "missing", "membership", "replacement", "decreased", "budget"):
            with self.subTest(defect=defect), self.fixture() as (args, root, location, console):
                self.assertEqual(measure.observe_job(args), 0)
                record = json.loads(args.out.read_text())
                if defect == "oom":
                    (location.mount / "memory.events").write_text("oom 1\noom_kill 0\n")
                elif defect == "peak":
                    (location.mount / "memory.peak").write_text("max")
                elif defect == "missing":
                    (location.mount / "memory.events").unlink()
                elif defect == "membership":
                    location = measure.CgroupLocation(location.path, location.mount, location.root, "/other")
                elif defect == "replacement":
                    location.path.rename(location.mount / "old-runner")
                    location.path.mkdir()
                    (location.path / "memory.max").write_text("800")
                elif defect == "decreased":
                    (location.mount / "memory.peak").write_text("1")
                else:
                    (location.mount / "memory.max").write_text("10")
                with patch.object(measure, "cgroup_location", return_value=location):
                    self.assertEqual(measure.finish_job(record, args.out), 1)
                final = json.loads(args.out.read_text())
                self.assertFalse(final["measurement_complete"])
                self.assertTrue(final["measurement_error_path"])
                self.assertTrue(final["measurement_error_message"])
                self.assertIsNone(final["job_peak_upper_bound_bytes"])

    def test_orphans_are_reaped_while_launcher_is_alive(self):
        with self.fixture() as (args, root, location, console):
            marker, observed = root / "orphan-pid", root / "observed.json"
            leaf = ("import os,sys,time; from pathlib import Path; "
                    "Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(.1)")
            middle = ("import subprocess,sys,time; from pathlib import Path; "
                      "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],start_new_session=True); "
                      "p=Path(sys.argv[2]); exec('while not p.exists(): time.sleep(.01)')")
            launcher = ("import json,subprocess,sys,time; from pathlib import Path; "
                        "subprocess.run([sys.executable,'-c',sys.argv[1],sys.argv[2],sys.argv[3]],check=True); "
                        "pid=int(Path(sys.argv[3]).read_text()); path=Path(f'/proc/{pid}'); "
                        "deadline=time.monotonic()+2; "
                        "exec('while path.exists() and time.monotonic()<deadline: time.sleep(.01)'); "
                        "gone=not path.exists(); "
                        "Path(sys.argv[4]).write_text(json.dumps({'gone_while_launcher_alive':gone})); "
                        "raise SystemExit(0 if gone else 6)")
            args.command = [sys.executable, "-c", launcher, middle, leaf, str(marker), str(observed)]
            self.assertEqual(measure.observe_job(args), 0)
            self.assertTrue(json.loads(observed.read_text())["gone_while_launcher_alive"])
            record = json.loads(args.out.read_text())
            self.assertEqual(record["exit_code"], 0)
            self.assertEqual(record["descendant_exit_codes"], [0])
            self.assertTrue(record["measurement_complete"])

    def test_awaits_descendants_that_finish_after_launcher(self):
        with self.fixture() as (args, root, location, console):
            child = "import sys,time; from pathlib import Path; time.sleep(.15); Path(sys.argv[1]).write_text('60')"
            args.command = [sys.executable, "-c", "import subprocess,sys; "
                            "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],start_new_session=True)",
                            child, str(location.mount / "memory.peak")]
            self.assertEqual(measure.observe_job(args), 0)
            self.assertEqual(json.loads(args.out.read_text())["job_cgroup_peak_bytes"], 60)

    def test_lingering_sigterm_ignoring_descendant_is_killed_and_measurement_fails(self):
        with self.fixture() as (args, root, location, console):
            marker = root / "pid"
            child = ("import os,signal,sys,time; from pathlib import Path; "
                     "signal.signal(signal.SIGTERM,signal.SIG_IGN); "
                     "Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(30)")
            args.command = [sys.executable, "-c", "import subprocess,sys,time; from pathlib import Path; "
                            "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]]); "
                            "p=Path(sys.argv[2]); "
                            "exec('while not p.exists(): time.sleep(.01)')", child, str(marker)]
            with patch.object(measure, "CLEANUP_SECONDS", .3):
                self.assertEqual(measure.observe_job(args), 1)
            record = json.loads(args.out.read_text())
            self.assertFalse(record["measurement_complete"])
            self.assertTrue(record["cleanup_complete"])
            pid = int(marker.read_text())
            stat_file = Path(f"/proc/{pid}/stat")
            if stat_file.exists():
                self.assertEqual(stat_file.read_text().rsplit(") ", 1)[1].split()[0], "Z")

    def test_double_forked_detached_descendant_is_reaped_and_unrelated_child_survives_cleanup(self):
        unrelated = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(30)"])
        try:
            with self.fixture() as (args, root, location, console):
                marker = root / "detached-pid"
                leaf = ("import os,signal,sys,time; from pathlib import Path; "
                        "signal.signal(signal.SIGTERM,signal.SIG_IGN); "
                        "Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(30)")
                middle = ("import subprocess,sys,time; from pathlib import Path; "
                          "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],start_new_session=True); "
                          "p=Path(sys.argv[2]); exec('while not p.exists(): time.sleep(.01)')")
                args.command = [sys.executable, "-c", "import subprocess,sys; "
                                "subprocess.run([sys.executable,'-c',sys.argv[1],sys.argv[2],sys.argv[3]],check=True)",
                                middle, leaf, str(marker)]
                with patch.object(measure, "CLEANUP_SECONDS", .3):
                    self.assertEqual(measure.observe_job(args), 1)
                record = json.loads(args.out.read_text())
                self.assertFalse(record["measurement_complete"])
                self.assertTrue(record["cleanup_complete"])
                self.assertIn(-signal.SIGKILL, record["descendant_exit_codes"])
                self.assertFalse(Path(f"/proc/{int(marker.read_text())}").exists())
                self.assertIsNone(unrelated.poll())
        finally:
            unrelated.kill()
            unrelated.wait()

    def test_launcher_retains_responsibility_for_descendant_exit_statuses(self):
        with self.fixture() as (args, root, location, console):
            args.command = [sys.executable, "-c", "import subprocess,sys; "
                            "subprocess.Popen([sys.executable,'-c','import time; time.sleep(.1); raise SystemExit(8)'],"
                            "start_new_session=True)"]
            self.assertEqual(measure.observe_job(args), 0)
            record = json.loads(args.out.read_text())
            self.assertEqual(record["status"], "success")
            self.assertTrue(record["measurement_complete"])
            self.assertEqual(record["exit_code"], 0)
            self.assertEqual(record["descendant_exit_codes"], [8])

    def test_missing_subreaper_support_fails_before_launch(self):
        with self.fixture() as (args, root, location, console):
            with patch.object(measure, "DescendantSupervisor", side_effect=
                              measure.ResourceError("prctl:PR_SET_CHILD_SUBREAPER", "unsupported")):
                self.assertEqual(measure.observe_job(args), 1)
            record = json.loads(args.out.read_text())
            self.assertIsNone(record["exit_code"])
            self.assertEqual(record["measurement_error_path"], "prctl:PR_SET_CHILD_SUBREAPER")

    def test_interrupt_retains_late_cleanup_counters_without_accepting_incomplete_bound(self):
        for missing_events in (False, True):
            with self.subTest(missing_events=missing_events), self.fixture() as (args, root, location, console):
                args.command = [sys.executable, "-c", "import os,signal,time; "
                                "os.kill(os.getppid(),signal.SIGTERM); time.sleep(30)"]
                stop = measure.DescendantSupervisor.stop

                def late_cleanup(supervisor, process):
                    completed = stop(supervisor, process)
                    (location.mount / "memory.peak").write_text("75")
                    events = location.mount / "memory.events"
                    if missing_events:
                        events.unlink()
                    else:
                        events.write_text(self.EVENTS.replace("oom 0", "oom 1").replace("oom_kill 0", "oom_kill 1"))
                    return completed

                with patch.object(measure.DescendantSupervisor, "stop", late_cleanup):
                    self.assertEqual(measure.observe_job(args), 143)
                record = json.loads(args.out.read_text())
                self.assertFalse(record["measurement_complete"])
                self.assertEqual(record["status"], "incomplete")
                self.assertIsNone(record["job_peak_upper_bound_bytes"])
                self.assertEqual(record["job_cgroup_peak_bytes"], 75)
                self.assertEqual(record["measurement_error_path"], str(location.mount / "memory.events"))
                self.assertEqual(record["memory_events_final"], not missing_events)
                self.assertTrue(record["cleanup_complete"])
                if not missing_events:
                    self.assertEqual(record["memory_events_delta"]["oom_kill"], 1)
                    self.assertEqual(record["memory_events"]["oom_kill"], 1)
                    self.assertIn("OOM", record["measurement_error_message"])

    def test_observer_interrupt_kills_owned_session_without_signaling_observer_group(self):
        with self.fixture() as (args, root, location, console):
            marker = root / "detached-pid"
            leaf = ("import os,signal,sys,time; from pathlib import Path; "
                    "signal.signal(signal.SIGTERM,signal.SIG_IGN); "
                    "Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(30)")
            args.command = [sys.executable, "-c", "import os,signal,subprocess,sys,time; from pathlib import Path; "
                            "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],start_new_session=True); "
                            "p=Path(sys.argv[2]); exec('while not p.exists(): time.sleep(.01)'); "
                            "os.kill(os.getppid(),signal.SIGTERM); time.sleep(30)", leaf, str(marker)]
            self.assertEqual(measure.observe_job(args), 143)
            record = json.loads(args.out.read_text())
            self.assertEqual(record["observer_signal"], signal.SIGTERM)
            self.assertFalse(Path(f"/proc/{int(marker.read_text())}").exists())
            self.assertTrue(record["cleanup_complete"])
            self.assertFalse(record["measurement_complete"])


if __name__ == "__main__":
    unittest.main()
