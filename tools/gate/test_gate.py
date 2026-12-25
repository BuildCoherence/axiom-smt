import argparse
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "publish"))
from common import parse_tests
import gate
import relay
from test_sections import elf


class CargoOutputTests(unittest.TestCase):
    def test_counts_all_summaries_and_reports_only_failing_test_names(self):
        result = parse_tests(
            "thread 'expected_panic' panicked at fixture.rs:1\n"
            "test tests::expected_panic ... ok\n"
            "test tests::zeta ... FAILED\n"
            "\x1b[31mtest tests::alpha ... FAILED\x1b[0m\n"
            "test tests::zeta ... FAILED\n"
            "test result: FAILED. 12 passed; 2 failed; 3 ignored; 0 measured; 4 filtered out; finished in 0.1s\n"
            "test result: ok. 5 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.2s\n"
            "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0s\n")
        self.assertEqual((result.passed, result.failed, result.ignored, result.suites), (17, 2, 4, 3))
        self.assertEqual(result.names, ("tests::alpha", "tests::zeta"))
        self.assertTrue(result.ran_tests)
        self.assertFalse(parse_tests("error: could not compile").ran_tests)


class GateTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="gate-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.tree = self.root / "tree"
        self.crate = self.tree / "crates/axiom-smt"
        self.crate.mkdir(parents=True)
        (self.crate / "Cargo.toml").write_text("")
        self.source = self.crate / "source.rs"
        self.source.write_bytes(b"reviewed")
        example = self.tree / "tools/bench/bv_product.rs"
        example.parent.mkdir(parents=True)
        example.write_text("fn main() {}\n")
        pin = self.tree / gate.PIN_FILE
        pin.parent.mkdir(parents=True)
        pin.write_text(json.dumps({"crates/axiom-smt/source.rs": hashlib.sha256(b"reviewed").hexdigest()}))
        self.out = self.root / "out"
        self.environment = patch.dict(os.environ, AXIOM_SMT_DATA=str(self.root / "data"),
                                      AXIOM_SMT_STATE=str(self.root / "state"))
        self.environment.start()
        self.addCleanup(self.environment.stop)
        self.counts = {"passed": 3, "failed": 0, "ignored": 2, "pending": 0}
        self.args = argparse.Namespace(tree=self.tree, out=self.out, timeout=10,
                                       reference_default=None, reference_certify=None,
                                       reviewed_digests=None, feature_set=[], full_matrix=False)
        self.commands = []
        self.fail_step = None
        self.command_text = "fixture command\n"
        self.test_text = "test result: ok. 3 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out\n"

    def fake_run(self, command, cwd, log, env, timeout, *, stdout=None):
        self.commands.append((command, cwd, dict(env)))
        log.parent.mkdir(parents=True, exist_ok=True)
        if command[:2] == ["cargo", "build"]:
            target = Path(env["CARGO_TARGET_DIR"]) / "release/axiom-smt"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(elf(b"abc"))
        if stdout:
            data = {"target_directory": str(self.out / "target"), "workspace_root": str(self.crate)} if command[:2] == ["cargo", "metadata"] else {}
            if log.stem == "manifest-targets":
                data["packages"] = [{"name": "axiom-smt", "targets": [{"name": "bv_product", "kind": ["example"],
                    "src_path": str(self.tree / "tools/bench/bv_product.rs")}]}]
            stdout.write_text(json.dumps(data))
        if command[:3] == ["cargo", "nextest", "run"]:
            junit = self.out / "nextest/gate/junit.xml"
            junit.parent.mkdir(parents=True, exist_ok=True)
            junit.write_text("<testsuites/>")
        if "summary" in command and "--output" in command:
            Path(command[command.index("--output") + 1]).write_text(json.dumps({"counts": self.counts}))
        text = self.test_text if command[:2] == ["cargo", "test"] else self.command_text
        log.write_text(text)
        return (1 if log.stem == self.fail_step else 0), text

    def run_gate(self, changed=()):
        with patch.object(gate, "run_command", side_effect=self.fake_run), \
                patch.object(gate, "changed_paths", return_value=list(changed)), \
                patch.object(gate.Gate, "landing_checks"), \
                patch.object(gate.Gate, "write_landing_record"), \
                patch.object(gate.runtime, "gate_memory_bounded", return_value=True), \
                patch.object(gate.shutil, "which", return_value="fixture-tool"), \
                contextlib.redirect_stdout(io.StringIO()) as stdout:
            code = gate.Gate(self.args).run()
        return code, json.loads((self.out / "summary.json").read_text()), stdout.getvalue()

    def test_runs_every_required_step_extra_feature_and_isolates_target(self):
        self.args.feature_set = ["proofs,certify"]
        for relative in ("notes with spaces.md", "src/example_tests.rs"):
            path = self.tree / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("fixture")
        code, rows, output = self.run_gate(["notes with spaces.md", "src/example_tests.rs"])
        self.assertEqual(code, 0, output)
        self.assertTrue(all(row["ok"] for row in rows))
        self.assertFalse(any("document" in row["step"] for row in rows))
        self.assertTrue(any(command[:3] == ["cargo", "nextest", "run"]
                            for command, _, _ in self.commands))
        self.assertTrue(any(command[:2] == ["cargo", "test"] and "--doc" in command
                            for command, _, _ in self.commands))
        steps = [row["step"] for row in rows]
        self.assertEqual([step for step in steps if step.startswith("clippy-")], ["clippy-certify", "clippy-all"])
        self.assertEqual([step for step in steps if step.startswith("test-")],
                         ["test-certify", "test-proofs-certify", "test-extra-1"])
        self.assertIn("fault-injection", steps)
        for command, cwd, env in self.commands:
            self.assertEqual(env["CARGO_TARGET_DIR"], str(self.out / "target"))
            self.assertIn(cwd, (self.crate, self.tree))
        self.assertFalse((self.crate / "target/release").exists())
        self.assertEqual((self.out / "axiom-default").read_bytes(), elf(b"abc"))
        self.assertEqual((self.out / "axiom-certify").read_bytes(), elf(b"abc"))
        self.assertIn(["prettier", "--check", "notes with spaces.md"], [item[0] for item in self.commands])
        self.assertIn(["rustfmt", "--check", "--edition", "2021", "src/example_tests.rs"],
                      [item[0] for item in self.commands])

    def test_full_matrix_adds_the_rows_that_hosted_ci_normally_covers(self):
        self.args.full_matrix = True
        code, rows, output = self.run_gate()
        self.assertEqual(code, 0, output)
        steps = [row["step"] for row in rows]
        self.assertEqual([step for step in steps if step.startswith("clippy-")],
                         ["clippy-plain", "clippy-proofs", "clippy-certify", "clippy-proofs-certify", "clippy-all"])
        self.assertEqual([step for step in steps if step.startswith("test-")],
                         ["test-plain", "test-proofs", "test-certify", "test-proofs-certify"])

    def test_precheck_preserves_named_lines_and_success_marker(self):
        self.args.precheck_only = True
        code, rows, output = self.run_gate()
        self.assertEqual(code, 0, output)
        self.assertEqual(output.splitlines(), ["clippy [--no-default-features --features certify] OK",
                                               "clippy [--all-features] OK", "PRECHECK-OK"])
        self.assertEqual(len([command for command, _, _ in self.commands if command[:2] == ["cargo", "clippy"]]), 2)
        self.assertFalse(any(command[:2] in (["cargo", "build"], ["cargo", "test"], ["cargo", "nextest"])
                             for command, _, _ in self.commands))

    def test_precheck_stops_at_first_failed_feature(self):
        self.args.precheck_only = True
        self.fail_step = "clippy [--no-default-features --features certify]"
        code, rows, output = self.run_gate()
        self.assertEqual(code, 1)
        self.assertEqual(len([command for command, _, _ in self.commands if command[:2] in (["cargo", "fmt"], ["cargo", "clippy"])]), 2)
        self.assertEqual(rows[-1]["step"], self.fail_step)
        self.assertIn(self.fail_step + " FAILED", output)
        self.assertNotIn("PRECHECK-OK", output)

    def test_precheck_clippy_finds_late_diagnostics_and_bounds_context(self):
        self.args.precheck_only = True
        self.fail_step = "clippy [--no-default-features --features certify]"
        lines = [f"Compiling dependency {index}" for index in range(60)]
        expected = []
        for ordinal, kind in enumerate(("error", "warning", "error", "warning"), 1):
            diagnostic = [f"{kind}: diagnostic {ordinal}"] + [f"context {ordinal}.{index}" for index in range(8)]
            lines.extend(diagnostic + [f"build progress {ordinal}.{index}" for index in range(12)])
            if expected:
                expected.append("--")
            expected.extend(diagnostic)
        self.command_text = "\n".join(lines) + "\n"
        code, _, output = self.run_gate()
        self.assertEqual(code, 1)
        self.assertEqual(len([command for command, _, _ in self.commands if command[:2] in (["cargo", "fmt"], ["cargo", "clippy"])]), 2)
        self.assertEqual(output.splitlines(), [self.fail_step + " FAILED", *expected[:30]])

    def test_precheck_fmt_failure_never_runs_clippy(self):
        self.args.precheck_only = True
        self.fail_step = "fmt"
        code, _, output = self.run_gate()
        self.assertEqual(code, 1)
        self.assertEqual(len(self.commands), 1)
        self.assertIn("fmt FAILED", output)
        self.assertNotIn("clippy", output)
        self.assertNotIn("PRECHECK-OK", output)

    def test_failed_clippy_finishes_lints_and_never_starts_heavy_checks(self):
        self.fail_step = "clippy-certify"
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        self.assertFalse(next(row for row in rows if row["step"] == "clippy-certify")["ok"])
        self.assertEqual(rows[-1]["step"], "clippy-all")
        self.assertFalse(any(command[:2] in (["cargo", "build"], ["cargo", "test"], ["cargo", "nextest"])
                             for command, _, _ in self.commands))

    def test_failed_cheap_checks_start_no_compiler_or_heavy_work(self):
        for step in ("prettier", "rustfmt-tests", "manifest-targets", "fixture-array_reference_vectors"):
            with self.subTest(step=step):
                self.commands.clear()
                self.fail_step = step
                for relative in ("notes.md", "src/example_tests.rs"):
                    path = self.tree / relative
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text("fixture")
                code, rows, _ = self.run_gate(["notes.md", "src/example_tests.rs"])
                self.assertEqual(code, 1)
                self.assertTrue(any(not row["ok"] for row in rows))
                self.assertFalse(any(command[:2] in (["cargo", "clippy"], ["cargo", "build"], ["cargo", "test"], ["cargo", "nextest"])
                                     for command, _, _ in self.commands))

    def test_missing_example_and_stale_reviewed_pin_fail_before_heavy_work(self):
        (self.tree / "tools/bench/bv_product.rs").unlink()
        code, _, _ = self.run_gate()
        self.assertEqual(code, 1)
        self.assertFalse(any(command[:2] == ["cargo", "clippy"] for command, _, _ in self.commands))
        self.commands.clear()
        self.source.write_bytes(b"unreviewed")
        code, _, _ = self.run_gate()
        self.assertEqual(code, 1)
        self.assertFalse(any(command[:2] == ["cargo", "metadata"] for command, _, _ in self.commands))

    def test_inherited_lease_marker_does_not_bypass_the_real_memory_boundary(self):
        with patch.dict(os.environ, _AXIOM_SMT_GATE_LEASE="1"), \
                patch("sys.argv", [str(Path(gate.__file__)), str(self.tree), "--out", str(self.out)]), \
                patch.object(gate.runtime, "gate_memory_bounded", return_value=False), \
                patch.object(gate.runtime, "memory_command", return_value=["bounded-observer"]) as wrapper, \
                patch.object(os, "execvpe", side_effect=RuntimeError("bounded launch")), \
                patch.object(gate.runtime, "lease_environment", return_value=dict(os.environ)), \
                patch.object(gate.Gate, "run") as run:
            with self.assertRaisesRegex(RuntimeError, "bounded launch"):
                gate.main()
            run.assert_not_called()
            self.assertEqual(wrapper.call_args.args[-1], 17179869184)

    def test_unenforced_memory_and_pending_failure_never_publish_passing_evidence(self):
        runner = gate.Gate(self.args)
        with patch.object(gate.runtime, "gate_memory_bounded", side_effect=ValueError("missing cap")):
            with self.assertRaisesRegex(ValueError, "missing cap"):
                runner.run()
        self.assertEqual(self.commands, [])
        source = "st1:" + "0" * 64
        with patch.object(gate.runtime, "gate_memory_bounded", return_value=True), \
                patch.object(gate.source_tree, "from_directory", return_value=source), \
                patch.object(gate.source_tree, "from_commit", return_value=source), \
                patch.object(gate.source_tree.Git, "run", return_value=b"a" * 40), \
                patch.object(runner, "_run", return_value=1), contextlib.redirect_stdout(io.StringIO()):
            runner.write_landing_record(pending=True)
            path = self.root / "state/landing-gates" / (source.replace(":", "-") + ".json")
            self.assertFalse(json.loads(path.read_text())["passed"])
            self.assertEqual(runner.run(), 1)
            self.assertFalse(json.loads(path.read_text())["passed"])

    def test_full_gate_records_every_relay_gate_and_precheck_leaves_full_record_untouched(self):
        source = "st1:" + "0" * 64
        proof = "pi1:" + "1" * 64
        path = self.root / "state/landing-gates" / (source.replace(":", "-") + ".json")
        observed_pending = []

        def execute(command, *args, **kwargs):
            if command[:2] in (["cargo", "build"], ["cargo", "nextest"]):
                observed_pending.append(json.loads(path.read_text())["passed"])
            return self.fake_run(command, *args, **kwargs)

        def landing(runner):
            for name in ("head-binaries", "cross-logic", "instructions-default", "instructions-certify"):
                runner.record(name, True, "fixture")

        with patch.object(gate, "run_command", side_effect=execute), \
                patch.object(gate, "changed_paths", return_value=[]), \
                patch.object(gate.Gate, "landing_checks", landing), \
                patch.object(gate.runtime, "gate_memory_bounded", return_value=True), \
                patch.object(gate.runtime, "verification_inputs", return_value=proof), \
                patch.object(gate.source_tree, "from_directory", return_value=source), \
                patch.object(gate.source_tree, "from_commit", return_value=source), \
                patch.object(gate.source_tree.Git, "run", return_value=b"a" * 40), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(gate.Gate(self.args).run(), 0)
            record = json.loads(path.read_text())
            self.assertTrue(record["passed"])
            self.assertEqual(record["proof_inputs"], proof)
            self.assertEqual({row["name"] for row in record["gates"]}, relay.FULL_GATE_NAMES)
            self.assertTrue(observed_pending)
            self.assertEqual(set(observed_pending), {False})
            before = path.read_bytes()
            self.args.precheck_only = True
            self.assertEqual(gate.Gate(self.args).run(), 0)
            self.assertEqual(path.read_bytes(), before)

    def test_dirty_verification_inputs_refuse_before_work(self):
        with patch.object(gate.runtime, "gate_memory_bounded", return_value=True), \
                patch.object(gate.runtime, "verification_inputs", side_effect=("pi1:" + "1" * 64,
                                                                              "pi1:" + "2" * 64)), \
                self.assertRaisesRegex(ValueError, "verification inputs must match"):
            gate.Gate(self.args).run()
        self.assertEqual(self.commands, [])

    def test_verification_input_drift_cannot_publish_a_passing_gate(self):
        source = "st1:" + "0" * 64
        proof = "pi1:" + "1" * 64
        changed = False

        def identity(tree, *, directory=False):
            return "pi1:" + "2" * 64 if directory and changed else proof

        def execute(command, *args, **kwargs):
            nonlocal changed
            if command[:2] == ["cargo", "build"]:
                changed = True
            return self.fake_run(command, *args, **kwargs)

        with patch.object(gate, "run_command", side_effect=execute), \
                patch.object(gate, "changed_paths", return_value=[]), \
                patch.object(gate.Gate, "landing_checks"), \
                patch.object(gate.runtime, "gate_memory_bounded", return_value=True), \
                patch.object(gate.runtime, "verification_inputs", side_effect=identity), \
                patch.object(gate.source_tree, "from_directory", return_value=source), \
                patch.object(gate.source_tree, "from_commit", return_value=source), \
                patch.object(gate.source_tree.Git, "run", return_value=b"a" * 40), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(gate.Gate(self.args).run(), 1)
        path = self.root / "state/landing-gates" / (source.replace(":", "-") + ".json")
        record = json.loads(path.read_text())
        self.assertFalse(record["passed"])
        self.assertTrue(any(row["name"] == "proof-inputs" and not row["passed"] for row in record["gates"]))

    def test_suite_with_no_results_is_red_even_when_command_exits_zero(self):
        self.test_text = "cargo completed without running a suite\n"
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        suites = [row for row in rows if row["step"].startswith("test-")]
        self.assertEqual(len(suites), 2)
        self.assertTrue(all(not row["ok"] for row in suites))

    def test_unaccounted_nextest_case_is_red_even_when_commands_exit_zero(self):
        self.counts["pending"] = 1
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        suites = [row for row in rows if row["step"].startswith("test-")]
        self.assertTrue(all(not row["ok"] for row in suites))

    def test_release_mismatch_reports_section_and_matching_digest_passes(self):
        reference = self.root / "reference"
        reference.write_bytes(elf(b"aXc"))
        self.args.reference_default = str(reference)
        self.args.reference_certify = hashlib.sha256(elf(b"abc")).hexdigest()
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        default = next(row for row in rows if row["step"] == "release-default")
        certify = next(row for row in rows if row["step"] == "release-certify")
        self.assertFalse(default["ok"])
        self.assertTrue(certify["ok"])
        self.assertEqual(certify["sha256"], self.args.reference_certify)
        self.assertIn(".text", (self.out / "release-default-sections.log").read_text())
        self.assertIn("differing_bytes=1", (self.out / "release-default-sections.log").read_text())

    def test_reviewed_pins_require_matching_bytes_or_explicit_extra_digest(self):
        self.source.write_bytes(b"reviewed later")
        ok, detail = gate.reviewed_sources(self.tree, None)
        self.assertFalse(ok)
        self.assertIn("crates/axiom-smt/source.rs", detail)
        extra = self.root / "reviewed.json"
        extra.write_text(json.dumps({"crates/axiom-smt/source.rs": [gate.digest(self.source)]}))
        self.assertTrue(gate.reviewed_sources(self.tree, extra)[0])
        extra.write_text(json.dumps({"crates/axiom-smt/source.rs": ["0" * 64]}))
        self.assertFalse(gate.reviewed_sources(self.tree, extra)[0])

    def test_reference_is_frozen_before_the_build_can_overwrite_it(self):
        reference = self.out / "target/release/axiom-smt"
        reference.parent.mkdir(parents=True)
        original = elf(b"aXc")
        reference.write_bytes(original)
        self.args.reference_default = str(reference)
        self.args.reference_certify = str(reference)
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        for name in ("default", "certify"):
            row = next(row for row in rows if row["step"] == f"release-{name}")
            self.assertFalse(row["ok"])
            self.assertEqual(row["reference"], hashlib.sha256(original).hexdigest())
            self.assertIn("differing_bytes=1", (self.out / f"release-{name}-sections.log").read_text())

    def test_changed_paths_keep_spaces_and_rename_destinations_skip_deletions(self):
        data = (b" M notes with spaces.md\0R  new_tests.rs\0old_tests.rs\0"
                b" D deleted.md\0?? untracked.md\0")
        self.assertEqual(gate.parse_changed(data), ["notes with spaces.md", "new_tests.rs", "untracked.md"])


if __name__ == "__main__":
    unittest.main()
