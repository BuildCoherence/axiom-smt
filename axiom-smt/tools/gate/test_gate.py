import argparse
import contextlib
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from common import parse_tests
import gate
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
        self.crate = self.tree / "axiom-smt"
        self.crate.mkdir(parents=True)
        (self.crate / "Cargo.toml").write_text("")
        self.source = self.crate / "source.rs"
        self.source.write_bytes(b"reviewed")
        pin = self.tree / gate.PIN_FILE
        pin.parent.mkdir(parents=True)
        pin.write_text("REVIEWED_STATUS_SOURCES = " + repr({
            "axiom-smt/source.rs": hashlib.sha256(b"reviewed").hexdigest()}) + "\n")
        self.out = self.root / "out"
        self.args = argparse.Namespace(tree=self.tree, out=self.out, timeout=10,
                                       reference_default=None, reference_certify=None,
                                       reviewed_digests=None, feature_set=[])
        self.commands = []
        self.fail_step = None
        self.test_text = "test result: ok. 3 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out\n"

    def fake_run(self, command, cwd, log, env, timeout):
        self.commands.append((command, cwd, dict(env)))
        log.parent.mkdir(parents=True, exist_ok=True)
        if command[:2] == ["cargo", "build"]:
            target = Path(env["CARGO_TARGET_DIR"]) / "release/axiom-smt"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(elf(b"abc"))
        text = self.test_text if command[:2] == ["cargo", "test"] else "fixture command\n"
        log.write_text(text)
        return (1 if log.stem == self.fail_step else 0), text

    def run_gate(self, changed=()):
        with patch.object(gate, "run_command", side_effect=self.fake_run), \
                patch.object(gate, "changed_paths", return_value=list(changed)), \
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
        self.assertEqual([row["step"] for row in rows], [
            "fmt", "release-default", "release-certify", "test-1", "test-2", "test-3", "test-4",
            "test-extra-1", "clippy-1", "clippy-2", "clippy-3", "clippy-4", "clippy-5",
            "document-contract-check", "architecture-doc-check", "prettier", "rustfmt-tests", "reviewed-sources"])
        self.assertEqual(len(output.splitlines()), len(rows))
        cargo = [command for command, _, _ in self.commands if command[0] == "cargo"]
        self.assertEqual(cargo[0], ["cargo", "fmt", "--check"])
        self.assertEqual(cargo[1:3], [["cargo", "build", "--release", *features, "--bin", "axiom-smt"]
                                    for features in (gate.FEATURE_SETS[0], gate.FEATURE_SETS[2])])
        self.assertEqual(cargo[3:7], [["cargo", "test", *features, "--no-fail-fast"]
                                    for features in gate.FEATURE_SETS])
        self.assertEqual(cargo[7], ["cargo", "test", "--features", "proofs,certify", "--no-fail-fast"])
        self.assertEqual(cargo[8:], [["cargo", "clippy", *features, "--all-targets", "--", "-D", "warnings"]
                                    for features in (*gate.FEATURE_SETS, ("--all-features",))])
        for command, cwd, env in self.commands:
            self.assertEqual(env["CARGO_TARGET_DIR"], str(self.out / "target"))
            self.assertEqual(cwd, self.crate if command[0] == "cargo" else self.tree)
        self.assertFalse((self.crate / "target").exists())
        self.assertEqual((self.out / "axiom-default").read_bytes(), elf(b"abc"))
        self.assertEqual((self.out / "axiom-certify").read_bytes(), elf(b"abc"))
        self.assertEqual(self.commands[-2][0], ["prettier", "--check", "notes with spaces.md"])
        self.assertEqual(self.commands[-1][0], ["rustfmt", "--check", "--edition", "2021", "src/example_tests.rs"])

    def test_any_failed_command_makes_gate_red_without_skipping_later_steps(self):
        self.fail_step = "clippy-2"
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        self.assertFalse(next(row for row in rows if row["step"] == "clippy-2")["ok"])
        self.assertEqual(rows[-1]["step"], "reviewed-sources")

    def test_suite_with_no_results_is_red_even_when_command_exits_zero(self):
        self.test_text = "cargo completed without running a suite\n"
        code, rows, _ = self.run_gate()
        self.assertEqual(code, 1)
        suites = [row for row in rows if row["step"].startswith("test-")]
        self.assertEqual(len(suites), 4)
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
        self.assertIn("axiom-smt/source.rs", detail)
        extra = self.root / "reviewed.json"
        extra.write_text(json.dumps({"axiom-smt/source.rs": [gate.digest(self.source)]}))
        self.assertTrue(gate.reviewed_sources(self.tree, extra)[0])
        extra.write_text(json.dumps({"axiom-smt/source.rs": ["0" * 64]}))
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
