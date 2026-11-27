from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest

import examples


class ReadmeExamplesTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        (self.root / "README.md").write_text("# axiom-smt\n")

    def test_skeleton_executes_no_examples(self):
        self.assertEqual(examples.check(self.root, lambda *args, **kwargs: self.fail("unexpected command")), 0)

    def test_solver_example_executes_and_compares(self):
        (self.root / "README.md").write_text("```smt2\n(check-sat)\n```\n```text\nsat\n```\n")
        calls = []

        def run(command, **kwargs):
            calls.append(command)
            self.assertEqual(Path(command[-1]).read_text(), "(check-sat)\n")
            self.assertIn(str(self.root / "crates/axiom-smt/Cargo.toml"), command)
            return SimpleNamespace(returncode=0, stdout="sat\n")

        self.assertEqual(examples.check(self.root, run), 1)
        self.assertEqual(len(calls), 1)
        with self.assertRaises(ValueError):
            examples.check(self.root, lambda *args, **kwargs: SimpleNamespace(returncode=0, stdout="unsat\n"))

    def test_session_example_uses_checkout_dependency(self):
        (self.root / "README.md").write_text(
            '```rust\nuse axiom_smt::Session;\nfn main() { println!("sat"); }\n```\n```output\nsat\n```\n')

        def run(command, **kwargs):
            manifest = Path(command[-1])
            self.assertIn(str(self.root / "crates/axiom-smt"), manifest.read_text())
            self.assertIn("Session", (manifest.parent / "src/main.rs").read_text())
            return SimpleNamespace(returncode=0, stdout="sat\n")

        self.assertEqual(examples.check(self.root, run), 1)

    def test_example_missing_expected_output_is_rejected(self):
        with self.assertRaises(ValueError):
            examples.examples("```smt2\n(check-sat)\n```\n")
