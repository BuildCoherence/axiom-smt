"""The generator and parser fail closed without depending on the current directory."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("generated_problems", Path(__file__).with_name("generated_problems.py"))
TOOL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(TOOL)


class GeneratedProblemsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.problems = list(TOOL.generate(20261014))

    def test_seeded_count_groups_and_assertions(self):
        self.assertEqual(len(self.problems), 5000)
        self.assertEqual(len({p[0] for p in self.problems}), 5000)
        self.assertEqual({p[1] for p in self.problems}, set(TOOL.GROUPS))
        for group in TOOL.GROUPS:
            self.assertEqual(sum(p[1] == group for p in self.problems), 625)
        self.assertTrue(all(2 <= len(p[5]) <= 40 for p in self.problems))
        self.assertEqual(min(len(p[5]) for p in self.problems), 2)
        self.assertEqual(max(len(p[5]) for p in self.problems), 40)
        self.assertEqual([TOOL.encode(p) for p in self.problems], [TOOL.encode(p) for p in TOOL.generate(20261014)])

    def test_round_trip_every_problem(self):
        for problem in self.problems:
            self.assertEqual(TOOL.decode(TOOL.encode(problem)), problem)

    def test_fixture_is_complete_and_confirmed(self):
        fixture = Path(__file__).resolve().parents[2] / "crates/axiom-smt/tests" / "fixtures" / "lra" / "generated-problems.tsv"
        problems = TOOL.load(fixture)
        self.assertEqual(len(problems), 5000)
        for group in TOOL.GROUPS:
            self.assertEqual({p[-1] for p in problems if p[1] == group}, {"sat", "unsat"})

    def test_disagreement_is_kept_apart(self):
        def status(_path, kind, _script, _timeout):
            return "sat" if kind == "cvc5" else "unsat"
        with patch.object(TOOL, "solver_status", status):
            kept, apart = TOOL.confirm(self.problems[:1], "cvc5", "z3", 5, 1)
        self.assertEqual(kept, [])
        self.assertEqual(len(apart), 1)
        self.assertEqual(apart[0]["id"], self.problems[0][0])

    def test_unconfirmed_or_malformed_rows_are_refused(self):
        encoded = TOOL.encode(self.problems[0])
        with self.assertRaises(TOOL.ToolError):
            TOOL.decode(encoded.replace("a,0", "a,999999", 1))
        with self.assertRaises(TOOL.ToolError):
            TOOL.decode(encoded.replace("pending", "unknown"))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "problems.tsv"
            TOOL.write(path, self.problems[:1])
            path.write_text(path.read_text().replace("problems=1", "problems=2"))
            with self.assertRaises(TOOL.ToolError):
                TOOL.load(path)

    def test_scripts_preserve_original_constants_and_boolean_structure(self):
        groups = {p[1]: p for p in self.problems}
        script = TOOL.smt(groups["boolean"])
        self.assertIn("(set-logic QF_LRA)", script)
        self.assertIn("(check-sat)", script)
        self.assertIn("(define-fun", script)
        self.assertEqual(script.count("(assert "), len(groups["boolean"][5]))
        self.assertNotIn("ite", script)
        self.assertIn("distinct", TOOL.smt(groups["equalities"]))


if __name__ == "__main__":
    unittest.main()
