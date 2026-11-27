import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import gate
from landing import runtime, source_tree


HERE = Path(__file__).resolve().parent


class LandingTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="landing-test-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.data = self.root / "data"
        self.state = self.root / "state"
        self.environment = patch.dict(os.environ, AXIOM_SMT_DATA=str(self.data), AXIOM_SMT_STATE=str(self.state))
        self.environment.start()
        self.addCleanup(self.environment.stop)
        self.cpu = str(min(os.sched_getaffinity(0)))
        self.tree = self.root / "tree"
        self.crate = self.tree / "crates/axiom-smt"
        self.crate.mkdir(parents=True)
        for name in (*source_tree.WORKSPACE_SINGLE_FILES[:8],
                     "crates/axiom-smt/src/lib.rs", "crates/native-consumer/src/lib.rs"):
            path = self.tree / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("synthetic input\n")
        self.out = self.state / "gate"
        self.out.mkdir(parents=True)

    def binary(self, name, answer="sat"):
        binary = self.root / name
        binary.write_text(f"#!{sys.executable}\nimport sys\nprint({answer!r})\n"
                          "print('(:decisions 1)', file=sys.stderr)\n")
        binary.chmod(0o755)
        return binary

    def sample(self):
        root = self.data / "selection-2026/non-incremental"
        root.mkdir(parents=True)
        payload = root / "sample.smt2"
        payload.write_text("(set-logic QF_UF)(assert true)(check-sat)\n")
        landing = self.tree / "tools/gate/landing"
        (landing / "xlogic").mkdir(parents=True)
        for relative in ("runtime.py", "xlogic/check.py"):
            shutil.copy2(HERE / "landing" / relative, landing / relative)
        sample = landing / "xlogic/sample.json"
        sample.write_text(json.dumps({"files": [{"logic": "QF_UF", "path": payload.name,
            "status": "sat", "sha256": hashlib.sha256(payload.read_bytes()).hexdigest()}]}))
        return landing, payload

    def test_wrong_answer_fails_gate_and_writes_failing_relay_record(self):
        self.sample()
        binary = self.binary("wrong", "unsat")
        binary.write_text(binary.read_text() + "raise SystemExit(1)\n")
        shutil.copy2(binary, self.out / "axiom-certify")
        args = argparse.Namespace(tree=self.tree, out=self.out, timeout=10)
        helper = self.tree / "tools/bench/head_binary.py"
        helper.parent.mkdir(parents=True, exist_ok=True)
        helper.write_text("print('synthetic head cache publication')\n")
        runner = gate.Gate(args)
        with contextlib.redirect_stdout(io.StringIO()):
            runner.landing_checks()
            source = source_tree.from_directory(self.tree)
            with patch.object(source_tree, "from_commit", return_value=source), \
                    patch.object(runtime, "gate_memory_bounded", return_value=True), \
                    patch.object(source_tree.Git, "run", return_value=b"a" * 40):
                runner.write_landing_record()
        row = next(item for item in runner.rows if item["step"] == "cross-logic")
        self.assertFalse(row["ok"])
        self.assertIn("wrong 1", row["detail"])
        self.assertTrue(next(item for item in runner.rows if item["step"] == "head-binaries")["ok"])
        record = json.loads((self.state / "landing-gates" / (source.replace(":", "-") + ".json")).read_text())
        self.assertFalse(record["passed"])
        self.assertFalse(next(item for item in record["gates"] if item["name"] == "cross-logic")["passed"])

    def test_wrong_stdout_with_error_exit_is_never_retried_or_lost(self):
        landing, _ = self.sample()
        counter = self.root / "wrong-counter"
        binary = self.binary("wrong-then-unknown")
        binary.write_text(f"#!{sys.executable}\nimport sys\nfrom pathlib import Path\n"
                          f"counter = Path({str(counter)!r})\n"
                          "previous = counter.read_text() if counter.exists() else ''\n"
                          "counter.write_text(previous + 'x')\n"
                          "print('unknown' if previous else 'unsat')\n"
                          "raise SystemExit(1)\n")
        result = subprocess.run([sys.executable, str(landing / "xlogic/check.py"), str(binary), self.cpu],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("wrong 1 lost 0 (retried alone 0)", result.stdout)
        self.assertEqual(counter.read_text(), "x")
        record = json.loads((self.state / "landing-checks" / f"check-{binary.name}.json").read_text())
        self.assertEqual(len(record["wrong"]), 1)
        self.assertEqual(record["lost"], [])

    def test_missing_or_changed_sample_is_not_a_lost_answer(self):
        landing, payload = self.sample()
        payload.write_text("changed")
        result = subprocess.run([sys.executable, str(landing / "xlogic/check.py"),
                                 str(self.binary("correct")), self.cpu], capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SAMPLE BROKEN", result.stderr)
        self.assertNotIn("lost 1", result.stdout)

    def test_lost_answer_is_retried_once(self):
        landing, _ = self.sample()
        counter = self.root / "counter"
        binary = self.binary("unknown", "unknown")
        binary.write_text(binary.read_text() + f"\nfrom pathlib import Path\np=Path({str(counter)!r})\n"
                          "p.write_text(p.read_text()+'x' if p.exists() else 'x')\n")
        result = subprocess.run([sys.executable, str(landing / "xlogic/check.py"), str(binary), self.cpu],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("lost 1 (retried alone 1)", result.stdout)
        self.assertEqual(counter.read_text(), "xx")

    def test_loader_requires_both_absolute_variables_and_lease_is_untimed(self):
        for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
            with patch.dict(os.environ, {variable: ""}):
                with self.assertRaisesRegex(ValueError, variable):
                    runtime.load()
            with patch.dict(os.environ, {variable: "relative"}):
                with self.assertRaisesRegex(ValueError, "absolute"):
                    runtime.load()
        command = runtime.lease_command(self.tree, ["gate.py"], 4)
        self.assertIn("--untimed", command)
        self.assertIn(str(self.state / "core-leases"), command)
        self.assertNotIn("--timed", command)
        capped = runtime.lease_command(self.tree, ["gate.py"], 4, memory_max=runtime.GATE_MEMORY_MAX)
        self.assertEqual(capped[capped.index("--memory-max") + 1], "17179869184")

    def test_user_bus_discovery_is_private_and_preserves_supplied_values(self):
        directory = self.root / str(os.getuid())
        directory.mkdir(mode=0o700)
        with socket.socket(socket.AF_UNIX) as bus:
            bus.bind(str(directory / "bus"))
            environment = {"AXIOM_SMT_STATE": str(self.state)}
            with patch.object(runtime, "RUNTIME_ROOT", self.root):
                discovered = runtime.lease_environment(environment)
            self.assertNotIn("XDG_RUNTIME_DIR", environment)
            self.assertNotIn("DBUS_SESSION_BUS_ADDRESS", environment)
            self.assertEqual(discovered["XDG_RUNTIME_DIR"], str(directory))
            self.assertEqual(discovered["DBUS_SESSION_BUS_ADDRESS"], "unix:path=" + str(directory / "bus"))
            supplied = {"XDG_RUNTIME_DIR": str(directory),
                        "DBUS_SESSION_BUS_ADDRESS": "unix:path=" + str(directory / "bus") + ",guid=fixture"}
            self.assertEqual(runtime.lease_environment(supplied), supplied)
            for variable in ("XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"):
                partial = dict(supplied)
                partial.pop(variable)
                with patch.object(runtime, "RUNTIME_ROOT", self.root):
                    result = runtime.lease_environment(partial)
                self.assertEqual(result[variable], str(directory) if variable == "XDG_RUNTIME_DIR"
                                 else "unix:path=" + str(directory / "bus"))

    def test_user_bus_discovery_rejects_missing_socket_or_unsafe_runtime(self):
        directory = self.root / str(os.getuid())
        directory.mkdir(mode=0o700)
        with patch.object(runtime, "RUNTIME_ROOT", self.root):
            with self.assertRaisesRegex(ValueError, "user bus unavailable"):
                runtime.lease_environment({})
            (directory / "bus").write_text("not a socket")
            with self.assertRaisesRegex(ValueError, "socket"):
                runtime.lease_environment({})
            directory.chmod(0o755)
            with self.assertRaisesRegex(ValueError, "mode 0700"):
                runtime.lease_environment({})

    def test_instruction_tool_retains_diagnostic_answer_and_missing_count_policy(self):
        inputs = self.data / "extracted/scrambled-22731074/non-incremental/QF_UF"
        inputs.mkdir(parents=True)
        (inputs / "one.smt2").write_text("(check-sat)\n")
        selected = self.root / "set.txt"
        selected.write_text("one.smt2\n")
        tools = self.root / "bin"
        tools.mkdir()
        perf = tools / "perf"
        perf.write_text(f"#!{sys.executable}\nimport subprocess,sys\nfrom pathlib import Path\n"
                        "args=sys.argv[1:]\ncommand=args[args.index('--')+1:]\n"
                        "count='<not counted>' if command[-1].endswith('missing.smt2') else "
                        "('110' if command[0].endswith('higher') else '100')\n"
                        "Path(args[args.index('-o')+1]).write_text(count+';;instructions:u;\\n')\n"
                        "raise SystemExit(subprocess.call(command))\n")
        perf.chmod(0o755)
        env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ["PATH"])
        base = self.binary("base")
        command = [sys.executable, str(HERE / "landing/n26l-instr.py"), str(base), str(base),
                   "scr22731074", str(selected), self.cpu]
        good = subprocess.run(command, env=env, capture_output=True, text=True)
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertIn("instances 1 missing 0", good.stdout)
        self.assertIn("answers differ: 0", good.stdout)
        for before, after in (("sat", "unsat"), ("unknown", "sat"), ("unknown", "unknown")):
            with self.subTest(before=before, after=after):
                command[2] = str(self.binary("before", before))
                command[3] = str(self.binary("after", after))
                result = subprocess.run(command, env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("answers differ: 1", result.stdout)
        command[2] = str(base)
        command[3] = str(self.binary("higher"))
        higher = subprocess.run(command, env=env, capture_output=True, text=True)
        self.assertEqual(higher.returncode, 0, higher.stderr)
        self.assertIn("candidate instructions more than 0.2% higher: 1", higher.stdout)
        (inputs / "missing.smt2").write_text("(check-sat)\n")
        selected.write_text("one.smt2\nmissing.smt2\n")
        partial = subprocess.run(command, env=env, capture_output=True, text=True)
        self.assertEqual(partial.returncode, 0, partial.stderr)
        self.assertIn("instances 2 missing 1", partial.stdout)
        selected.write_text("missing.smt2\n")
        absent = subprocess.run(command, env=env, capture_output=True, text=True)
        self.assertNotEqual(absent.returncode, 0)
        self.assertIn("no usable user-instruction counts", absent.stderr)

    def test_source_tree_literal_vector_and_modes(self):
        root = self.root / "vector"
        (root / "axiom-smt/src").mkdir(parents=True)
        (root / "axiom-smt/src/main.rs").write_bytes(b"fn main() {}\n")
        (root / "axiom-smt/Cargo.toml").write_bytes(b"[package]\n")
        executable = root / "axiom-smt/build.rs"
        executable.write_bytes(b"fn main() {}\n")
        executable.chmod(0o755)
        expected = "st1:3d241a182de256689137b135f68440a612d9422fe164143cd212c559727ece6d"
        self.assertEqual(source_tree.from_directory(root), expected)
        (root / "readme").write_text("excluded")
        self.assertEqual(source_tree.from_directory(root), expected)
        executable.chmod(0o644)
        self.assertNotEqual(source_tree.from_directory(root), expected)


if __name__ == "__main__":
    unittest.main()
