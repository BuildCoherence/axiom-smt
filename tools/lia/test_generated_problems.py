"""The generator and parser fail closed without depending on the current directory."""

import importlib.util
from fractions import Fraction
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("generated_problems", Path(__file__).with_name("generated_problems.py"))
TOOL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(TOOL)


class GeneratedProblemsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.problems = list(TOOL.generate(20261013))

    def test_seeded_count_groups_and_assertions(self):
        self.assertEqual(len(self.problems), 3600)
        self.assertEqual(len({p[0] for p in self.problems}), 3600)
        self.assertEqual({p[1] for p in self.problems}, set(TOOL.GROUPS))
        for group in TOOL.GROUPS:
            self.assertEqual(sum(p[1] == group for p in self.problems), 400)
        self.assertEqual(min(len(p[5]) for p in self.problems), 2)
        self.assertTrue(all(2 <= len(p[5]) <= 40 for p in self.problems))
        self.assertEqual(
            [TOOL.encode(p) for p in self.problems],
            [TOOL.encode(p) for p in TOOL.generate(20261013)],
        )

    def test_every_problem_stays_in_its_own_logic(self):
        for problem in self.problems:
            logic = TOOL.logic_for(problem[1], problem[3])
            for atom in problem[4]:
                for cell in list(atom[1]) + [atom[2]] + list(atom[3]) + [atom[4]]:
                    if Fraction(cell).denominator != 1:
                        self.assertEqual(logic, "QF_LIRA", (problem[0], atom))
        for problem in self.problems:
            if problem[1] == "difference":
                self.assertEqual(TOOL.logic_for(problem[1], problem[3]), "QF_IDL")
                for atom in problem[4]:
                    nonzeros = [c for c in atom[1] if c]
                    self.assertEqual(sorted(nonzeros), [-1, 1], problem[0])
                    self.assertEqual(atom[2], Fraction(0), problem[0])

    def test_gcd_group_rows_are_obstructed(self):
        for problem in self.problems:
            if problem[1] != "gcd":
                continue
            for atom in problem[4]:
                self.assertEqual(atom[0], "E", problem[0])
                row_gcd = TOOL.row_gcd([int(c) for c in atom[1]])
                self.assertGreater(row_gcd, 1, problem[0])
                self.assertNotEqual(int(atom[4]) % row_gcd, 0, problem[0])

    def test_parity_group_pins_are_obstructed(self):
        for problem in self.problems:
            if problem[1] != "parity":
                continue
            atoms = problem[4]
            pinned = 0
            for index, atom in enumerate(atoms):
                if atom[0] != "L":
                    continue
                if index + 1 >= len(atoms):
                    continue
                other = atoms[index + 1]
                if other[0] == "G" and other[1] == atom[1] and other[4] == atom[4]:
                    row_gcd = TOOL.row_gcd([int(c) for c in atom[1]])
                    self.assertGreater(row_gcd, 1, problem[0])
                    self.assertNotEqual(int(atom[4]) % row_gcd, 0, problem[0])
                    pinned += 1
            self.assertGreaterEqual(pinned, 2, problem[0])

    def test_round_trip_every_problem(self):
        for problem in self.problems:
            self.assertEqual(TOOL.decode(TOOL.encode(problem)), problem)

    def test_smt_lines_parse_as_smtlib_terms(self):
        for problem in self.problems:
            for line in TOOL.smt(problem).splitlines():
                if not line.startswith("(define-fun a"):
                    continue
                self.assertTrue(re.fullmatch(r"\(define-fun a\d+ \(\) Bool \(.+\)\)", line), line)

    def test_fixture_is_complete_and_confirmed(self):
        fixture = Path(__file__).resolve().parents[2] / "crates/axiom-smt/tests" / "fixtures" / "lia" / "generated-problems.tsv"
        problems = TOOL.load(fixture)
        self.assertEqual(len(problems), 3600)
        for group in TOOL.GROUPS:
            self.assertEqual(sum(p[1] == group for p in problems), 400)
        self.assertTrue(all(p[7] in ("sat", "unsat") for p in problems))
        for problem in problems:
            if problem[7] == "unsat":
                self.assertEqual(problem[8], ())

    def test_disagreement_is_kept_apart(self):
        def answer(_path, kind, _script, _timeout):
            return ("unsat", None) if kind == "cvc5" else ("sat", None)

        with patch.object(TOOL, "solver_answer", answer):
            kept, apart, _, _ = TOOL.confirm(self.problems[:1], __file__, __file__, 5, 1)
        self.assertEqual(len(apart), 1)
        self.assertEqual(apart[0]["id"], self.problems[0][0])
        self.assertEqual(apart[0]["reason"], "disagreement")

    def test_model_that_does_not_check_is_dropped(self):
        def answer(_path, kind, _script, _timeout):
            if kind == "cvc5":
                return "sat", {i: Fraction(1) for i in range(len(self.problems[0][3]))}
            return "sat", None

        with patch.object(TOOL, "solver_answer", answer):
            kept, apart, _, _ = TOOL.confirm(self.problems[:1], __file__, __file__, 5, 1)
        self.assertEqual(kept, [])
        self.assertEqual(len(apart), 1)
        self.assertIn("model-did-not-check", apart[0]["detail"])

    def test_unconfirmed_or_malformed_rows_are_refused(self):
        encoded = TOOL.encode(self.problems[0])
        with self.assertRaises(TOOL.ToolError):
            TOOL.decode(encoded.replace("pending", "unknown", 1))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "problems.tsv"
            TOOL.write(path, self.problems[:1], 20261013, "0" * 64, "0" * 64)
            path.write_text(path.read_text().replace("problems=1", "problems=2", 1))
            with self.assertRaises(TOOL.ToolError):
                TOOL.load(path)


if __name__ == "__main__":
    unittest.main()
