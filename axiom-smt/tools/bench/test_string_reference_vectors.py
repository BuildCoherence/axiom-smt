#!/usr/bin/env python3
"""Unit tests for the independent concrete-string/integer evaluator and the
offline fixture check. Offline: no solver is run."""

import importlib.util
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("string_reference_vectors.py")
_spec = importlib.util.spec_from_file_location("string_reference_vectors", MODULE_PATH)
n = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(n)


class EvaluatorTests(unittest.TestCase):
    def test_concat(self):
        self.assertEqual(n.w_concat((0x61, 0x62), (0x63,)), (0x61, 0x62, 0x63))
        self.assertEqual(n.w_concat((), ()), ())

    def test_len(self):
        self.assertEqual(n.w_len(()), 0)
        self.assertEqual(n.w_len((0x41, 0x42, 0x43)), 3)

    def test_at_traps(self):
        self.assertEqual(n.w_at((0x61, 0x62, 0x61), 1), (0x62,))
        self.assertEqual(n.w_at((0x61, 0x62, 0x61), -1), ())
        self.assertEqual(n.w_at((0x61, 0x62, 0x61), 3), ())
        self.assertEqual(n.w_at((), 0), ())

    def test_substr_traps(self):
        self.assertEqual(n.w_substr((0x61, 0x62, 0x61), 1, 2), (0x62, 0x61))
        self.assertEqual(n.w_substr((0x61, 0x62, 0x61), -1, 1), ())
        self.assertEqual(n.w_substr((0x61, 0x62, 0x61), 0, 0), ())
        self.assertEqual(n.w_substr((0x61, 0x62, 0x61), 3, 1), ())
        self.assertEqual(n.w_substr((0x61, 0x62, 0x61), 1, 99), (0x62, 0x61))

    def test_indexof_traps(self):
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (), 3), 3)
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (), 4), -1)
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (0x63,), 0), -1)
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (0x61,), 1), 2)
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (0x61,), 3), -1)
        self.assertEqual(n.w_indexof((0x61, 0x62, 0x61), (0x61,), -1), -1)

    def test_contains_traps(self):
        self.assertTrue(n.w_contains((0x61, 0x62), ()))
        self.assertTrue(n.w_contains((0x61, 0x62, 0x61), (0x62,)))
        self.assertFalse(n.w_contains((0x61, 0x62), (0x61, 0x62, 0x61)))

    def test_prefixof_suffixof(self):
        self.assertTrue(n.w_prefixof((0x61,), (0x61, 0x62)))
        self.assertFalse(n.w_prefixof((0x61, 0x62), (0x61,)))
        self.assertTrue(n.w_suffixof((0x62,), (0x61, 0x62)))
        self.assertFalse(n.w_suffixof((0x61,), (0x61, 0x62)))

    def test_lt_le_traps(self):
        self.assertTrue(n.w_lt((0x10000,), (0x10001,)))
        self.assertFalse(n.w_lt((0x10001,), (0x10000,)))
        self.assertTrue(n.w_lt((0x41,), (0x41, 0x42)))
        self.assertFalse(n.w_lt((0x41,), (0x41,)))
        self.assertTrue(n.w_le((0x41,), (0x41,)))
        self.assertFalse(n.w_le((0x42,), (0x41,)))

    def test_replace_traps(self):
        self.assertEqual(n.w_replace((0x61, 0x61, 0x61), (0x61, 0x61), (0x62,)), (0x62, 0x61))
        self.assertEqual(n.w_replace((0x61, 0x62), (), (0x58,)), (0x58, 0x61, 0x62))
        self.assertEqual(n.w_replace((0x61, 0x62), (0x63,), (0x58,)), (0x61, 0x62))

    def test_replace_all_traps(self):
        self.assertEqual(n.w_replace_all((0x61, 0x61, 0x61), (0x61, 0x61), (0x62,)), (0x62, 0x61))
        self.assertEqual(n.w_replace_all((0x61, 0x62), (0x62,), (0x61, 0x62)), (0x61, 0x61, 0x62))
        self.assertEqual(n.w_replace_all((0x61, 0x62), (), (0x58,)), (0x61, 0x62))

    def test_is_digit_traps(self):
        self.assertTrue(n.w_is_digit((0x31,)))
        self.assertTrue(n.w_is_digit((0x30,)))
        self.assertFalse(n.w_is_digit((0x41,)))
        self.assertFalse(n.w_is_digit(()))
        self.assertFalse(n.w_is_digit((0x30, 0x31)))
        self.assertFalse(n.w_is_digit((0x2480,)))

    def test_to_int_traps(self):
        self.assertEqual(n.w_to_int((0x30, 0x30, 0x30, 0x37)), 7)
        self.assertEqual(n.w_to_int(()), -1)
        self.assertEqual(n.w_to_int((0x2D, 0x31)), -1)
        self.assertEqual(n.w_to_int((0x2B, 0x31)), -1)
        self.assertEqual(n.w_to_int((0x2480, 0x31)), -1)

    def test_from_int_traps(self):
        self.assertEqual(n.w_from_int(-1), ())
        self.assertEqual(n.w_from_int(0), (0x30,))
        self.assertEqual(n.w_from_int(123), (0x31, 0x32, 0x33))

    def test_to_code_traps(self):
        self.assertEqual(n.w_to_code(()), -1)
        self.assertEqual(n.w_to_code((0x61, 0x62)), -1)
        self.assertEqual(n.w_to_code((0x61,)), 0x61)

    def test_from_code_traps(self):
        self.assertEqual(n.w_from_code(0x30000), ())
        self.assertEqual(n.w_from_code(-1), ())
        self.assertEqual(n.w_from_code(0x2FFFF), (0x2FFFF,))
        self.assertEqual(n.w_from_code(0), (0,))


class FixtureIntegrityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.header, cls.colheader, cls.rows = n.read_fixture(n.FIXTURE)
        cls.nrows = [ln for ln in cls.header if ln.startswith("# rows ")]

    def test_header_declares_a_row_count(self):
        self.assertEqual(len(self.nrows), 1, self.header)

    def test_declared_row_count_matches_data_rows(self):
        declared = int(self.nrows[0].split()[-1])
        self.assertEqual(declared, len(self.rows))

    def test_column_header(self):
        self.assertEqual(self.colheader, "\t".join(n.COLUMNS))

    def test_every_row_recomputes_offline(self):
        for r in self.rows:
            args = n.parse_args_field(r["args"])
            expected = n.parse_value_field(r["expected"])
            self.assertEqual(n.eval_op(r["op"], args), expected,
                             "op=%r args=%r" % (r["op"], r["args"]))

    def test_args_and_expected_round_trip(self):
        for r in self.rows:
            args = n.parse_args_field(r["args"])
            expected = n.parse_value_field(r["expected"])
            self.assertEqual(n.args_field(args), r["args"])
            self.assertEqual(n.expected_field(expected), r["expected"])

    def test_no_duplicate_rows(self):
        keys = [(r["op"], r["args"], r["expected"]) for r in self.rows]
        self.assertEqual(len(set(keys)), len(keys))

    def test_verdicts_are_valid(self):
        for r in self.rows:
            self.assertIn(r["cvc5"], ("", "true", "false"))
            self.assertIn(r["z3"], ("", "true", "false"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
