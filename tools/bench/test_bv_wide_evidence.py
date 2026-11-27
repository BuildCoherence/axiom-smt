"""Boundary coverage and pinned inputs for the wide file consumer."""

from argparse import Namespace

import hashlib
import json
import random
import tempfile
import unittest
from collections import Counter
from pathlib import Path

import bv_lower_evidence as evidence
import bv_text_evidence as text
import bv_wide_library as library
import bv_wide_problems as wide


class WideEvidenceTests(unittest.TestCase):
    def test_wide_mode_covers_every_width_and_both_statuses(self):
        rows = text.generate(3000, mode="wide")
        self.assertEqual(rows, text.generate(3000, mode="wide"))
        self.assertEqual(len(rows), 3000)
        self.assertEqual(len({row["script"] for row in rows}), 3000)
        widths = Counter(row["width"] for row in rows)
        for width in [65, 100, 128]:
            self.assertGreaterEqual(widths[width], 100)
        self.assertEqual(set(widths), set(wide.WIDTHS))
        for width in widths:
            self.assertEqual({row["expected_hint"] for row in rows if row["width"] == width}, {"sat", "unsat"})
        signatures = {row["signature"] for row in rows}
        self.assertEqual(signatures, set(wide.SIGNATURES))
        self.assertEqual({operator for row in rows for operator in row["operators"]},
                         set(wide.SIGNATURES) - {"word-ite"})
        for signature in signatures:
            selected = [row for row in rows if row["signature"] == signature]
            self.assertEqual({row["expected_hint"] for row in selected}, {"sat", "unsat"})
            if signature != "concat":
                self.assertEqual({row["width"] for row in selected}, set(wide.WIDTHS))
        self.assertTrue(any(row["width"] > 64 and row["signature"] == "bvsdivo" for row in rows))

    def test_signed_division_corner_values_use_the_standard_rules(self):
        rng = random.Random(0)
        cases = [
            ("bvsdiv", 8, 128, 255, 128),
            ("bvsdiv", 8, 128, 0, 1),
            ("bvsdiv", 8, 127, 0, 255),
            ("bvsdiv", 8, 249, 3, 254),
            ("bvsrem", 8, 249, 3, 255),
            ("bvsmod", 8, 249, 3, 2),
            ("bvsmod", 8, 7, 253, 254),
            ("bvsmod", 65, (1 << 65) - 7, 0, (1 << 65) - 7),
        ]
        for operator, width, a, b, expected in cases:
            with self.subTest(operator=operator, width=width, a=a, b=b):
                _, actual, result_width = wide.word_operation(operator, width, a, b, False, rng)
                self.assertEqual(actual, expected)
                self.assertEqual(result_width, width)

    def test_small_problem_inputs_remain_byte_identical(self):
        fixture = Path(__file__).resolve().parents[2] / "crates/axiom-smt/tests" / "fixtures" / "bv-text" / "lower-problems.tsv"
        expected = [line.split("\t")[1] for line in fixture.read_text().splitlines()]
        actual = [hashlib.sha256(row["script"].encode()).hexdigest() for row in text.generate(len(expected), mode="problems")]
        self.assertEqual(len(actual), 3001)
        self.assertEqual(actual, expected)

    def test_phase_counts_are_read_from_the_file_row(self):
        metrics = {"operations_above_four": 7, "compare_accepted": 7, "gates": 257}
        row = evidence.pipe_row("input\tunsat\t\t\tmetrics=" + json.dumps(metrics) + "\n")
        self.assertEqual(row["metrics"], metrics)

    def test_peak_memory_is_read_from_the_child_resource_log(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "resource"
            path.write_text("Maximum resident set size (kbytes): 1234\n")
            self.assertEqual(library.resource(path), 1234)

    def test_partial_last_row_is_truncated_before_resuming(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.jsonl"
            first = json.dumps({"path": "first", "pipe": "sat"}) + "\n"
            path.write_text(first + '{"path":"unfinished"')
            self.assertEqual(library.read_rows(path), [{"path": "first", "pipe": "sat"}])
            self.assertEqual(path.read_text(), first)
            with path.open("a") as output:
                output.write(json.dumps({"path": "second", "pipe": "unsat"}) + "\n")
            self.assertEqual(len(library.read_rows(path)), 2)

    def test_read_only_reference_cache_does_not_repair_its_partial_row(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.jsonl"
            first = json.dumps({"path": "first", "pipe": "sat"}) + "\n"
            contents = first + '{"path":"unfinished"'
            path.write_text(contents)
            self.assertEqual(library.read_rows(path, repair=False), [{"path": "first", "pipe": "sat"}])
            self.assertEqual(path.read_text(), contents)

    def test_refusal_groups_keep_the_concrete_model_kind(self):
        row = {"pipe": "NOT_ADMITTED_TODAY", "reason": "EvaluatorUnsupported(id, BitVector(AShr))"}
        self.assertEqual(library.refusal_reason(row), "model not checkable: AShr")
        row["reason"] = "budget: Compare(id, Work(BudgetExceeded { limit: 0 }))"
        self.assertEqual(library.refusal_reason(row), "resource: compare work budget")
        row["reason"] = "stopped: TimedOut"
        self.assertEqual(library.refusal_reason(row), "resource: caller time limit")
        row["reason"] = "stopped: ResourceExhausted(Memory)"
        self.assertEqual(library.refusal_reason(row), "resource: memory limit")


    def test_the_census_buckets_defect_apart_from_resource_and_refusal(self):
        rows = [
            {"path": "s", "pipe": "sat", "reason": ""},
            {"path": "d", "pipe": "DEFECT", "reason": "check: Compare(id, ResultMismatch { bit: 0 })"},
            {"path": "r", "pipe": "STOPPED", "reason": "stopped: TimedOut"},
            {"path": "b", "pipe": "STOPPED", "reason": "budget: NodeBudget { limit: 8 }"},
            {"path": "n", "pipe": "NOT_ADMITTED_TODAY",
             "reason": "not admitted today: Operation { kind: Add, reason: IndexTooBig { index: 9 } }"},
            {"path": "f", "pipe": "REFUSED_BY_LOWERING", "reason": "lowering: Refused(distinct)"},
            {"path": "a", "pipe": "STOPPED", "reason": "stopped: an abnormal end: exit 101"},
        ]
        kinds = dict(Counter(library.row_kind(row) for row in rows))
        self.assertEqual(kinds, {"decided": 1, "defect": 1, "resource": 2, "refusal": 2, "stopped": 1})

    def test_the_summary_counts_defect_rows_apart_from_resource_and_refusal(self):
        rows = [
            {"path": "s", "pipe": "sat", "reason": "", "seconds": 1.0},
            {"path": "d", "pipe": "DEFECT", "reason": "check: Compare(id, ResultMismatch { bit: 0 })",
             "seconds": 1.0},
            {"path": "r", "pipe": "STOPPED", "reason": "stopped: TimedOut", "seconds": 1.0},
            {"path": "n", "pipe": "NOT_ADMITTED_TODAY",
             "reason": "not admitted today: Operation { kind: Add, reason: IndexTooBig { index: 9 } }",
             "seconds": 1.0},
        ]
        args = Namespace(file_milliseconds=100, reference_milliseconds=100)
        summary = library.summarize(["s", "d", "r", "n"], rows, args, 0.0)
        self.assertEqual(summary["row_kinds"], {"decided": 1, "defect": 1, "resource": 1, "refusal": 1})

    def test_a_sat_model_is_agreed_only_when_both_solvers_confirm_it(self):
        confirmed = {"pipe": "sat", "model_cvc5": {"answer": "sat"}, "model_z3": {"answer": "sat"}}
        self.assertEqual(library.decided_classification(confirmed, ["sat", "sat"]), "agreed")
        one_timed_out = {"pipe": "sat", "model_cvc5": {"answer": "sat"}, "model_z3": {"answer": None}}
        self.assertEqual(library.decided_classification(one_timed_out, ["sat", "sat"]), "unconfirmed")
        both_refused = {"pipe": "sat", "model_cvc5": {"answer": None}, "model_z3": {"answer": None}}
        self.assertEqual(library.decided_classification(both_refused, ["sat", "sat"]), "unconfirmed")
        unsat = {"pipe": "unsat"}
        self.assertEqual(library.decided_classification(unsat, ["unsat", "unsat"]), "agreed")
        self.assertEqual(library.decided_classification(confirmed, ["sat", None]), "kept apart")

if __name__ == "__main__":
    unittest.main()
