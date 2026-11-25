#!/usr/bin/env python3
"""Portable checks for the file evidence driver."""

import tempfile
import unittest
from pathlib import Path
from unittest import mock

import bv_lower_evidence as tool
import bv_lower_problems as problems
import bv_text_evidence as text


class EvidenceTests(unittest.TestCase):
    def test_problem_mode_is_seeded_and_covers_the_admitted_signature(self):
        rows = text.generate(3000, mode="problems")
        self.assertEqual(rows, text.generate(3000, mode="problems"))
        self.assertEqual({row["width"] for row in rows}, {1, 2, 3, 4})
        self.assertEqual({row["assertions"] for row in rows}, set(range(1, 13)))
        self.assertEqual({op for row in rows for op in row["operators"]}, set(problems.OPERATORS))
        self.assertTrue(any("define-fun" in row["script"] for row in rows))
        self.assertTrue(any("let" in row["script"] for row in rows))

    def test_reference_rejects_an_answer_after_an_ignored_assertion(self):
        with tempfile.TemporaryDirectory() as directory:
            stem = Path(directory) / "solver"
            def run(_argv, **kwargs):
                kwargs["stdout"].write('(error "unknown constant")\nsat\n')
                return mock.Mock(returncode=1)
            with mock.patch.object(tool.subprocess, "run", side_effect=run):
                result = tool.reference("solver", "z3", "(check-sat)", stem)
            self.assertIsNone(result["answer"])
            self.assertTrue(result["error"])
            self.assertEqual(result["answers"], ["sat"])

    def test_reference_accepts_one_clean_answer(self):
        with tempfile.TemporaryDirectory() as directory:
            def run(_argv, **kwargs):
                kwargs["stdout"].write("sat\n")
                return mock.Mock(returncode=0)
            with mock.patch.object(tool.subprocess, "run", side_effect=run):
                result = tool.reference("solver", "cvc5", "(check-sat)", Path(directory) / "solver")
            self.assertEqual(result["answer"], "sat")

    def test_resource_wrapper_preserves_each_literal_argument(self):
        args = ["path with spaces", "value;$(literal)"]
        wrapped = tool.bounded(args, 120)
        self.assertEqual(wrapped[-2:], args)
        self.assertEqual(wrapped[4:8], ["timeout", "-s", "9", "120"])
        self.assertIn("ulimit -v 16000000", wrapped[2])

    def test_rows_preserve_named_model_and_separate_causes(self):
        row = tool.pipe_row("/input.smt2\tsat\tshape;width\t(assert (= |b c| true))\t\n")
        self.assertEqual(row["model"], "(assert (= |b c| true))")
        self.assertEqual(row["causes"], ["shape", "width"])
        with self.assertRaises(ValueError):
            tool.pipe_row("incomplete")

    def test_model_write_back_skips_comments_strings_and_quoted_names(self):
        source = '; (check-sat)\n(set-info :source "(check-sat)")\n(declare-const |(check-sat)| Bool)\n(check-sat \n)'
        model = '(assert (= |(check-sat)| true))'
        expected = source.rsplit('(check-sat', 1)[0] + model + '\n(check-sat)'
        self.assertEqual(tool.bind_model(source, model), expected)
        with self.assertRaises(ValueError):
            tool.bind_model('; (check-sat)\n', model)
        with self.assertRaises(ValueError):
            tool.bind_model('(check-sat)(check-sat)', model)


    def test_rows_are_bucketed_with_defect_apart_from_resource_and_refusal(self):
        self.assertEqual(tool.row_kind({"pipe": "sat", "reason": ""}), "decided")
        self.assertEqual(
            tool.row_kind({"pipe": "DEFECT", "reason": "check: Compare(id, ResultMismatch { bit: 0 })"}),
            "defect")
        self.assertEqual(tool.row_kind({"pipe": "STOPPED", "reason": "stopped: TimedOut"}), "resource")
        self.assertEqual(tool.row_kind({"pipe": "STOPPED", "reason": "budget: NodeBudget { limit: 8 }"}),
                         "resource")
        self.assertEqual(tool.row_kind({"pipe": "STOPPED", "reason": "incomplete"}), "resource")
        self.assertEqual(tool.row_kind({"pipe": "STOPPED", "reason": "an abnormal end: exit 124",
                                        "exit": 124}), "resource")
        self.assertEqual(tool.row_kind({"pipe": "STOPPED", "reason": "stopped: Cancelled"}), "stopped")
        self.assertEqual(tool.row_kind({"pipe": "NOT_ADMITTED_TODAY",
                                        "reason": "not admitted today: Check(...)"}), "refusal")
        self.assertEqual(tool.row_kind({"pipe": "REFUSED_BY_LOWERING",
                                        "reason": "lowering: Refused(...)"}), "refusal")

    def test_a_defect_row_is_classified_apart_from_not_admitted(self):
        self.assertEqual(tool.undecided_classification("DEFECT"), "defect")
        self.assertEqual(tool.undecided_classification("STOPPED"), "not admitted")
        self.assertEqual(tool.undecided_classification("NOT_ADMITTED_TODAY"), "not admitted")


if __name__ == "__main__":
    unittest.main()
