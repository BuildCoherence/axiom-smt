#!/usr/bin/env python3
"""Tests of the checker fixtures' reference-status table, without solvers."""

import importlib.util
import unittest
from pathlib import Path

HERE = Path(__file__).resolve()
_spec = importlib.util.spec_from_file_location(
    "quantified_certification_statuses", HERE.with_name("quantified_certification_statuses.py"))
statuses = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(statuses)


class StatusTableTests(unittest.TestCase):
    def table(self):
        return statuses.read_table(statuses.TABLE.read_text())

    def test_the_table_has_six_rows_both_solvers_equal(self):
        comments, rows = self.table()
        self.assertEqual(len(rows), 6)
        self.assertEqual(statuses.problems(rows, statuses.fixture_rows()), [])
        self.assertEqual([line.split()[1] for line in comments], ["cvc5", "z3"])
        self.assertEqual({row["expected_status"] for row in rows}, {"sat", "unsat"})

    def test_every_fixture_states_one_status(self):
        for row in statuses.fixture_rows():
            self.assertIn(row["expected_status"], statuses.STATUSES)
        with self.assertRaises(ValueError):
            statuses.expected_status("(check-sat)")

    def test_a_disagreement_or_unknown_is_unresolved(self):
        _, rows = self.table()
        fixtures = statuses.fixture_rows()
        for cell in ("unknown", "timeout", "sat" if rows[0]["expected_status"] == "unsat" else "unsat"):
            for solver in ("cvc5", "z3"):
                changed = [dict(row) for row in rows]
                changed[0][solver] = cell
                self.assertEqual(len(statuses.problems(changed, fixtures)), 1)

    def test_changed_fixture_bytes_are_found(self):
        _, rows = self.table()
        fixtures = statuses.fixture_rows()
        changed = [dict(row) for row in fixtures]
        changed[1]["sha256"] = "0" * 64
        self.assertEqual(len(statuses.problems(rows, changed)), 1)
        self.assertIn("the rows are not one per fixture, in file-name order",
                      statuses.problems(rows[1:], fixtures))

    def test_a_wrong_column_line_is_refused(self):
        with self.assertRaises(ValueError):
            statuses.read_table("file\tsha256\texpected\tcvc5\tz3\n")
        with self.assertRaises(ValueError):
            statuses.read_table("\t".join(statuses.COLUMNS) + "\nonly\ttwo\n")


if __name__ == "__main__":
    unittest.main()
