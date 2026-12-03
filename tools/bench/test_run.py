import errno
import importlib.util
from pathlib import Path
import signal
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

import probe_driver


MODULE_PATH = Path(__file__).with_name("run.py")
spec = importlib.util.spec_from_file_location("bench_run", MODULE_PATH)
bench_run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bench_run)
shim_spec = importlib.util.spec_from_file_location("bench_exec_solver", MODULE_PATH.with_name("exec_solver.py"))
exec_solver = importlib.util.module_from_spec(shim_spec)
shim_spec.loader.exec_module(exec_solver)


def output(answer, argv=None):
    import shlex

    argv = argv or ["/bin/solver"]
    return shlex.join(argv).encode() + bench_run.OUTPUT_SEPARATOR + answer


def metrics(extra=""):
    return ("starttime=2026-09-25T00:00:00+00:00\nreturnvalue=0\n"
            "cputime=0.125s\nwalltime=0.25s\nmemory=4096B\n" + extra).encode()


class ParseResultTests(unittest.TestCase):
    def test_all_logical_answers(self):
        for answer in (b"sat\n", b"unsat\n", b"unknown\n"):
            with self.subTest(answer=answer):
                result = bench_run.parse_result(metrics(), 0, output(answer), ["/bin/solver"])
                self.assertEqual(result["execution_status"], "completed")
                self.assertEqual(result["logical_result"], answer.decode().strip())
                self.assertTrue(result["valid_completed_run"])
                self.assertEqual(result["metrics"]["peak_memory"]["value"], 4096)

    def test_termination_overrides_answer(self):
        for reason, expected in (("walltime", "timeout"), ("cputime", "timeout"),
                                 ("memory", "memout"), ("failed", "crash")):
            with self.subTest(reason=reason):
                result = bench_run.parse_result(metrics(f"terminationreason={reason}\n"),
                                                0, output(b"sat\n"), ["/bin/solver"])
                self.assertEqual(result["execution_status"], expected)
                self.assertEqual(result["logical_result"], "sat")
                self.assertFalse(result["valid_completed_run"])

    def test_nonzero_exit_or_signal_is_crash(self):
        cases = (metrics().replace(b"returnvalue=0", b"returnvalue=7"),
                 metrics().replace(b"returnvalue=0", b"exitsignal=9"))
        for raw in cases:
            with self.subTest(raw=raw):
                result = bench_run.parse_result(raw, 0, output(b"sat\n"), ["/bin/solver"])
                self.assertEqual(result["execution_status"], "crash")
                self.assertFalse(result["valid_completed_run"])

    def test_explicit_protocol_responses_preserve_identity_without_a_logical_answer(self):
        cases = ((b"unsupported\n", "unsupported"),
                 (b'(error "unsupported term")\n', "error"),
                 (b'(error "deep term")\nsat\n', "mixed"))
        for answer, kind in cases:
            with self.subTest(kind=kind):
                runner = metrics().replace(b"returnvalue=0", b"returnvalue=1")
                result = bench_run.parse_result(runner, 0, output(answer), ["/bin/solver"])
                self.assertEqual(result["execution_status"], "unsupported" if kind == "unsupported" else "protocol_error")
                self.assertEqual(result["solver_response_kind"], kind)
                self.assertIsNone(result["logical_result"])
                self.assertFalse(result["valid_completed_run"])
                self.assertTrue(result["accounting_valid"])
                self.assertTrue(result["tool_output_header_valid"])
                self.assertEqual(result["tool_returnvalue"], 1)

    def test_termination_and_runner_failure_override_protocol_response(self):
        cases = ((metrics("terminationreason=walltime\n"), 0, "timeout"),
                 (metrics("terminationreason=memory\n"), 0, "memout"),
                 (metrics(), 1, "crash"))
        for runner, returncode, expected in cases:
            with self.subTest(expected=expected):
                result = bench_run.parse_result(runner, returncode, output(b"unsupported\n"),
                                                ["/bin/solver"])
                self.assertEqual(result["execution_status"], expected)
                self.assertIsNone(result["logical_result"])
                self.assertFalse(result["valid_completed_run"])

    def test_missing_accounting_remains_distinct_from_protocol_response(self):
        runner = metrics().replace(b"memory=4096B\n", b"")
        result = bench_run.parse_result(runner, 0, output(b"unsupported\n"), ["/bin/solver"])
        self.assertFalse(result["accounting_valid"])
        self.assertEqual(result["solver_response_kind"], "unsupported")
        self.assertFalse(result["valid_completed_run"])

    def test_runner_failure_is_crash(self):
        result = bench_run.parse_result(metrics(), 1, output(b"sat\n"), ["/bin/solver"])
        self.assertEqual(result["execution_status"], "crash")

    def test_missing_invalid_or_duplicate_metrics(self):
        cases = (metrics().replace(b"memory=4096B\n", b""),
                 metrics().replace(b"memory=4096B", b"memory=4.5B"),
                 metrics().replace(b"cputime=0.125s", b"cputime=NaNs"),
                 metrics("memory=8192B\n"))
        for raw in cases:
            with self.subTest(raw=raw):
                result = bench_run.parse_result(raw, 0, output(b"sat\n"), ["/bin/solver"])
                self.assertEqual(result["execution_status"], "protocol_error")
                self.assertFalse(result["valid_completed_run"])

    def test_missing_exit_or_malformed_answer(self):
        for raw, answer in ((metrics().replace(b"returnvalue=0\n", b""), b"sat\n"),
                            (metrics(), b"sat\nunsat\n"), (metrics(), b"garbage\n")):
            with self.subTest(answer=answer):
                result = bench_run.parse_result(raw, 0, output(answer), ["/bin/solver"])
                self.assertEqual(result["execution_status"], "protocol_error")
                self.assertFalse(result["valid_completed_run"])

    def test_missing_output_header(self):
        result = bench_run.parse_result(metrics(), 0, b"sat\n", ["/bin/solver"])
        self.assertEqual(result["execution_status"], "protocol_error")


class IdentityTests(unittest.TestCase):
    def test_ambiguous_error_requires_native_unsupported_logic_evidence(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            binary = root / "solver"
            binary.write_text(f"#!{sys.executable}\nimport sys\ns=sys.stdin.read()\n"
                              "print('UnsupportedLogic' if 'BAD' in s else 'sat')\n"
                              "sys.exit(1 if 'BAD' in s else 0)\n")
            binary.chmod(0o755)
            source = root / "input.smt2"
            argv = [str(binary), str(source)]
            raw = metrics().replace(b"returnvalue=0", b"returnvalue=1")
            outcome = bench_run.parse_result(raw, 0, output(b'(error "command failed")\n', argv), argv)
            for logic, expected in (("BAD", "unsupported"), ("QF_UF", "protocol_error")):
                source.write_text(f"(set-option :print-success false)\n(set-logic {logic})(check-sat)")
                actual = bench_run.classify_refusal({"argv": argv}, outcome)
                self.assertEqual(actual["execution_status"], expected)
                self.assertIsNone(actual["logical_result"])
                self.assertEqual(actual["metrics"], outcome["metrics"])
                self.assertEqual(actual["unsupported_logic_probe"]["logic"], logic)

    def test_failed_preflight_reserves_identity(self):
        with tempfile.TemporaryDirectory() as temporary:
            request = {"run_id": "one", "argv": ["/bin/true"], "cwd": temporary,
                       "output_dir": temporary, "env": {}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000}
            with patch.object(bench_run, "cgroup_preflight", side_effect=RuntimeError("unavailable")):
                result = bench_run.run_job(request)
            self.assertEqual(result["outcome"]["execution_status"], "crash")
            self.assertTrue((Path(temporary) / "one" / "result.json").exists())
            with self.assertRaises(FileExistsError):
                bench_run.run_job(request)


class EnvironmentAndSupervisorTests(unittest.TestCase):
    def test_shim_replaces_inherited_environment(self):
        with tempfile.TemporaryDirectory() as temporary:
            request_file = Path(temporary) / "request.json"
            bench_run.write_json(request_file, {"argv": ["/bin/solver", "input.smt2"],
                                                "env": {"ONLY": "exact"}})
            with patch.object(exec_solver.os, "execve") as execve:
                exec_solver.exec_request(request_file)
            execve.assert_called_once_with("/bin/solver", ["/bin/solver", "input.smt2"],
                                            {"ONLY": "exact"})
            self.assertTrue((Path(temporary) / "tool.cgroup").exists())

    def test_runexec_uses_shim_without_solver_environment(self):
        with tempfile.TemporaryDirectory() as temporary:
            request = {"run_id": "exact-env", "argv": ["/bin/solver"], "cwd": temporary,
                       "output_dir": temporary, "env": {"ONLY": "exact"}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000}

            def fake_supervise(command, runner_env, _deadline, _cleanup, job_dir):
                self.assertNotIn("ONLY", runner_env)
                launch_argv = command[command.index("--") + 1:]
                self.assertEqual(Path(launch_argv[1]).name, "exec_solver.py")
                (job_dir / "runner.stdout").write_bytes(metrics())
                (job_dir / "runner.stderr").write_bytes(b"")
                (job_dir / "tool.output").write_bytes(output(b"sat\n", launch_argv))
                return {"runner_returncode": 0, "supervisor_deadline_hit": False,
                        "interrupted": None, "cleanup_intervened": False, "cleanup_failed": False}

            with patch.object(bench_run, "cgroup_preflight", return_value={"affinity": "omitted"}), \
                 patch.object(bench_run.shutil, "which", return_value="/nix/runexec"), \
                 patch.object(bench_run.subprocess, "run", return_value=Mock(stdout="runexec 3.27")), \
                 patch.object(bench_run, "supervise", side_effect=fake_supervise):
                record = bench_run.run_job(request)
            self.assertEqual(record["outcome"]["execution_status"], "completed")
            self.assertEqual(record["solver_env"], {"ONLY": "exact"})

    def test_direct_launch_measures_the_solver_without_the_shim(self):
        with tempfile.TemporaryDirectory() as temporary:
            request = {"run_id": "direct", "argv": ["/bin/solver", "input.smt2"], "cwd": temporary,
                       "output_dir": temporary, "env": {"ONLY": "exact"}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000, "launch": "direct"}

            def fake_supervise(command, runner_env, _deadline, _cleanup, job_dir):
                launch_argv = command[command.index("--") + 1:]
                self.assertEqual(launch_argv, ["/bin/solver", "input.smt2"])
                self.assertEqual(runner_env, {"XDG_RUNTIME_DIR": "/run/user/1", "ONLY": "exact"})
                (job_dir / "runner.stdout").write_bytes(metrics())
                (job_dir / "runner.stderr").write_bytes(b"")
                (job_dir / "tool.output").write_bytes(output(b"unsat\n", launch_argv))
                return {"runner_returncode": 0, "supervisor_deadline_hit": False,
                        "interrupted": None, "cleanup_intervened": False, "cleanup_failed": False}

            with patch.dict(bench_run.os.environ, {"XDG_RUNTIME_DIR": "/run/user/1", "HOME": "/srv/x"}, clear=True), \
                 patch.object(bench_run, "cgroup_preflight", return_value={"affinity": "omitted"}), \
                 patch.object(bench_run.shutil, "which", return_value="/nix/runexec"), \
                 patch.object(bench_run.subprocess, "run", return_value=Mock(stdout="runexec 3.27")), \
                 patch.object(bench_run, "supervise", side_effect=fake_supervise):
                record = bench_run.run_job(request)
            self.assertEqual(record["launch"], "direct")
            self.assertEqual(record["outcome"]["execution_status"], "completed")
            self.assertEqual(record["outcome"]["logical_result"], "unsat")
            self.assertFalse((Path(temporary) / "direct" / "tool.cgroup").exists())

    def test_unknown_launch_is_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            request = {"run_id": "bad", "argv": ["/bin/solver"], "cwd": temporary, "output_dir": temporary,
                       "env": {}, "physical_cores": [0], "cpu_seconds": 1, "wall_seconds": 1,
                       "memory_bytes": 1000000, "launch": "wrapper"}
            with self.assertRaisesRegex(ValueError, "launch"):
                bench_run.validate_request(request)

    def test_keyboard_interrupt_cleans_owned_process_group(self):
        with tempfile.TemporaryDirectory() as temporary:
            process = Mock(pid=12345, returncode=-15)
            process.communicate.side_effect = [KeyboardInterrupt(), (b"partial", b"diagnostic")]
            process.poll.return_value = -15
            scope = Path(temporary) / "benchexec_test.scope"
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run.os, "killpg") as killpg, \
                 patch.object(bench_run, "group_alive", return_value=False), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "cgroup_state", return_value={"populated": False, "pids": []}), \
                 patch.object(bench_run, "kill_owned_scope", return_value=None) as kill_scope:
                result = bench_run.supervise(["/bin/solver"], {}, 3, 2, Path(temporary))
            killpg.assert_called_once_with(12345, signal.SIGTERM)
            kill_scope.assert_called_once_with(scope)
            self.assertEqual(result["interrupted"], "KeyboardInterrupt")
            self.assertFalse(result["cleanup_failed"])
            self.assertEqual((Path(temporary) / "runner.stdout").read_bytes(), b"partial")

    def test_supervisor_timeout_preserves_partial_streams(self):
        with tempfile.TemporaryDirectory() as temporary:
            process = Mock(pid=12345, returncode=-15)
            process.communicate.return_value = (b"partial-finished", b"warning-finished")
            process.poll.return_value = -15
            scope = Path(temporary) / "benchexec_test.scope"
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run.os, "killpg") as killpg, \
                 patch.object(bench_run, "group_alive", return_value=False), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "cgroup_state", return_value={"populated": False, "pids": []}), \
                 patch.object(bench_run, "kill_owned_scope", return_value=None) as kill_scope:
                result = bench_run.supervise(["/bin/solver"], {}, 0, 2, Path(temporary))
            killpg.assert_called_once_with(12345, signal.SIGTERM)
            kill_scope.assert_called_once_with(scope)
            self.assertTrue(result["supervisor_deadline_hit"])
            self.assertEqual((Path(temporary) / "runner.stdout").read_bytes(), b"partial-finished")
            self.assertEqual((Path(temporary) / "runner.stderr").read_bytes(), b"warning-finished")

    def test_internal_error_still_kills_owned_scope(self):
        with tempfile.TemporaryDirectory() as temporary:
            process = Mock(pid=12345, returncode=-9)
            process.communicate.side_effect = [RuntimeError("capture failed"), (b"", b"")]
            process.poll.return_value = -9
            scope = Path(temporary) / "benchexec_test.scope"
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run.os, "killpg"), \
                 patch.object(bench_run, "group_alive", return_value=False), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "cgroup_state", return_value={"populated": False, "pids": []}), \
                 patch.object(bench_run, "kill_owned_scope", return_value=None) as kill_scope:
                result = bench_run.supervise(["/bin/solver"], {}, 3, 2, Path(temporary))
            kill_scope.assert_called_once_with(scope)
            self.assertIn("capture failed", result["supervisor_error"])
            self.assertFalse(result["cleanup_failed"])

    def test_completed_run_requires_empty_or_absent_scope(self):
        with tempfile.TemporaryDirectory() as temporary:
            job_dir = Path(temporary)
            scope = job_dir / "benchexec_test.scope"
            scope.mkdir()
            events = scope / "cgroup.events"
            process = Mock(pid=12345, returncode=0)
            process.communicate.return_value = (metrics(), b"")
            process.poll.return_value = 0
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "group_alive", return_value=False), \
                 patch.object(bench_run, "kill_owned_scope", return_value=None), \
                 patch.object(bench_run.os, "killpg"):
                events.write_text("populated 0\n")
                with patch.object(Path, "rglob", side_effect=OSError(errno.ENODEV, "removed")) as walk:
                    empty = bench_run.supervise(["/bin/solver"], {}, 3, 0, job_dir)
                walk.assert_not_called()
                self.assertFalse(empty["cleanup_failed"])
                self.assertFalse(empty["cleanup_intervened"])
                self.assertEqual(empty["survivor_process_group"], None)

                events.write_text("populated 1\n")
                (scope / "cgroup.procs").write_text("321\n")
                populated = bench_run.supervise(["/bin/solver"], {}, 3, 0, job_dir)
                self.assertTrue(populated["cleanup_failed"])
                self.assertTrue(populated["cleanup_intervened"])
                self.assertEqual(populated["cgroup_after_cleanup"]["pids"], [321])
                self.assertIsNone(populated["survivor_process_group"])

                events.unlink()
                (scope / "cgroup.procs").unlink()
                scope.rmdir()
                absent = bench_run.supervise(["/bin/solver"], {}, 3, 0, job_dir)
                self.assertFalse(absent["cleanup_failed"])
                self.assertFalse(absent["cgroup_after_cleanup"]["present"])

    def test_cgroup_error_does_not_fabricate_process_group_survivor(self):
        with tempfile.TemporaryDirectory() as temporary:
            job_dir = Path(temporary)
            scope = job_dir / "benchexec_test.scope"
            scope.mkdir()
            process = Mock(pid=12345, returncode=0)
            process.communicate.return_value = (metrics(), b"")
            process.poll.return_value = 0
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "group_alive", return_value=False):
                result = bench_run.supervise(["/bin/solver"], {}, 3, 0, job_dir)
            self.assertTrue(result["cleanup_failed"])
            self.assertIsNone(result["survivor_process_group"])
            self.assertIsNone(result["cgroup_after_cleanup"]["populated"])
            self.assertIn("error", result["cgroup_after_cleanup"])

    def test_scope_mid_removal_settles_within_the_cleanup_envelope(self):
        with tempfile.TemporaryDirectory() as temporary:
            job_dir = Path(temporary)
            scope = job_dir / "benchexec_test.scope"
            process = Mock(pid=12345, returncode=0)
            process.communicate.return_value = (metrics(), b"")
            process.poll.return_value = 0
            removing = {"path": str(scope), "present": True, "populated": None, "pids": [],
                        "error": "[Errno 19] No such device"}
            gone = {"path": str(scope), "present": False, "populated": False, "pids": []}
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "group_alive", return_value=False), \
                 patch.object(bench_run, "cgroup_state", side_effect=[gone, removing, removing, gone]) as state:
                result = bench_run.supervise(["/bin/solver"], {}, 3, 2, job_dir)
            self.assertFalse(result["cleanup_failed"])
            self.assertFalse(result["cleanup_intervened"])
            self.assertFalse(result["cgroup_after_cleanup"]["present"])
            self.assertEqual(state.call_count, 4)

    def test_live_process_group_is_reported_independently(self):
        with tempfile.TemporaryDirectory() as temporary:
            job_dir = Path(temporary)
            scope = job_dir / "benchexec_test.scope"
            scope.mkdir()
            (scope / "cgroup.events").write_text("populated 0\n")
            process = Mock(pid=12345, returncode=0)
            process.communicate.return_value = (metrics(), b"")
            process.poll.return_value = 0
            with patch.object(bench_run.subprocess, "Popen", return_value=process), \
                 patch.object(bench_run, "owned_scope", return_value=(scope, "runexec")), \
                 patch.object(bench_run, "group_alive", return_value=True), \
                 patch.object(bench_run, "kill_owned_scope", return_value=None), \
                 patch.object(bench_run.os, "killpg"):
                result = bench_run.supervise(["/bin/solver"], {}, 3, 0, job_dir)
            self.assertTrue(result["cleanup_failed"])
            self.assertEqual(result["survivor_process_group"], 12345)


class CgroupStateTests(unittest.TestCase):
    def test_empty_event_skips_descendant_walk_even_if_it_would_fail(self):
        with tempfile.TemporaryDirectory() as temporary:
            scope = Path(temporary) / "benchexec_test.scope"
            scope.mkdir()
            (scope / "cgroup.events").write_text("populated 0\n")
            with patch.object(Path, "rglob", side_effect=OSError(errno.ENODEV, "removed")) as walk:
                state = bench_run.cgroup_state(scope)
            self.assertFalse(state["populated"])
            self.assertEqual(state["pids"], [])
            walk.assert_not_called()

    def test_walk_error_is_clean_only_after_scope_disappears_or_empties(self):
        with tempfile.TemporaryDirectory() as temporary:
            scope = Path(temporary) / "benchexec_test.scope"
            scope.mkdir()
            events = scope / "cgroup.events"
            events.write_text("populated 1\n")
            error = OSError(errno.ENODEV, "removed")
            with patch.object(Path, "rglob", side_effect=error):
                still_populated = bench_run.cgroup_state(scope)
            self.assertIsNone(still_populated["populated"])
            self.assertTrue(still_populated["present"])

            def empty_during_walk(_scope, _pattern):
                events.write_text("populated 0\n")
                raise error

            with patch.object(Path, "rglob", autospec=True, side_effect=empty_during_walk):
                emptied = bench_run.cgroup_state(scope)
            self.assertFalse(emptied["populated"])

            events.write_text("populated 1\n")

            def remove_during_walk(_scope, _pattern):
                events.unlink()
                scope.rmdir()
                raise error

            with patch.object(Path, "rglob", autospec=True, side_effect=remove_during_walk):
                removed = bench_run.cgroup_state(scope)
            self.assertFalse(removed["present"])
            self.assertFalse(removed["populated"])

    def test_present_scope_with_invalid_or_unreadable_events_is_unknown(self):
        with tempfile.TemporaryDirectory() as temporary:
            scope = Path(temporary) / "benchexec_test.scope"
            scope.mkdir()
            events = scope / "cgroup.events"
            for content in (None, "", "frozen 0\n", "populated 2\n", "populated 0\npopulated 1\n", "bad line extra\n"):
                with self.subTest(content=content):
                    if content is None:
                        events.unlink(missing_ok=True)
                    else:
                        events.write_text(content)
                    state = bench_run.cgroup_state(scope)
                    self.assertTrue(state["present"])
                    self.assertIsNone(state["populated"])
                    self.assertIn("error", state)

            original = Path.read_text

            def unreadable(path, *args, **kwargs):
                if path == events:
                    raise OSError(errno.ENODEV, "unreadable")
                return original(path, *args, **kwargs)

            with patch.object(Path, "read_text", autospec=True, side_effect=unreadable):
                state = bench_run.cgroup_state(scope)
            self.assertTrue(state["present"])
            self.assertIsNone(state["populated"])
            self.assertIn("error", state)


class ContainmentPreflightTests(unittest.TestCase):
    def test_sibling_cores_rejected(self):
        with patch.object(Path, "read_text", return_value="0,32"):
            with self.assertRaisesRegex(RuntimeError, "siblings"):
                bench_run.check_physical_cores([0, 32], {0, 32})

    def test_cpu_outside_effective_affinity_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "outside effective affinity"):
            bench_run.check_physical_cores([1], {0})

    def test_scope_identity_never_uses_caller_cgroup(self):
        own = f"0::/user.slice/user-{bench_run.os.getuid()}.slice/user@1004.service/tmux.scope"
        self.assertIsNone(bench_run.scope_from_membership(own))
        tool = (f"0::/user.slice/user-{bench_run.os.getuid()}.slice/benchexec.slice/"
                "benchexec_owned.scope/benchmark_1")
        scope = bench_run.scope_from_membership(tool)
        self.assertEqual(scope.name, "benchexec_owned.scope")

    def test_existing_probe_ledgers_count_toward_twelve(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for number in range(12):
                job = root / f"previous-{number}"
                job.mkdir()
                (job / "probe-ledger.json").write_text("{}")
            request = {"run_id": "thirteenth", "argv": ["/bin/true"], "cwd": temporary,
                       "output_dir": temporary, "env": {}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000,
                       "supervisor_deadline_seconds": 3, "probe_label": "nominal"}
            with self.assertRaisesRegex(RuntimeError, "cap reached"):
                bench_run.run_job(request)

    def test_outer_driver_requires_shared_m02_ledger(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            request = {"run_id": "m03-first",
                       "argv": ["/bin/python", str(MODULE_PATH.with_name("synthetic_solver.py")), "nominal"],
                       "cwd": temporary,
                       "output_dir": temporary, "env": {}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000,
                       "supervisor_deadline_seconds": 3, "probe_label": "nominal"}
            request_file = root / "request.json"
            bench_run.write_json(request_file, request)
            with self.assertRaisesRegex(RuntimeError, "shared M02 probe ledger missing"):
                probe_driver.run_probe(request_file)

    def test_reservation_counts_once_and_spent_attempts_remain_spent(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for number in range(11):
                job = root / f"prior-{number}"
                job.mkdir()
                (job / "probe-ledger.json").write_text("{}")
            attempts = root / ".probe-attempts"
            attempts.mkdir()
            (attempts / "prior-0.json").write_text("{}")
            (attempts / "stalled.json").write_text("{}")
            self.assertEqual(len(bench_run.synthetic_attempts(root)), 12)
            request = {"run_id": "next", "argv": ["/bin/true"], "cwd": temporary,
                       "output_dir": temporary, "env": {}, "physical_cores": [0],
                       "cpu_seconds": 1, "wall_seconds": 1, "memory_bytes": 1000000,
                       "supervisor_deadline_seconds": 3, "probe_label": "nominal"}
            with self.assertRaisesRegex(RuntimeError, "cap reached"):
                bench_run.run_job(request)


if __name__ == "__main__":
    unittest.main()
