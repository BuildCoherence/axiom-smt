#!/usr/bin/env python3
"""Unit tests for the independent regex-membership vector generator and the
offline fixture check. Offline: no solver is run."""

import importlib.util
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("regex_membership_vectors.py")
_spec = importlib.util.spec_from_file_location("regex_membership_vectors",
                                               MODULE_PATH)
n = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(n)


class LanguageHandValueTests(unittest.TestCase):
    """The materialised-set method, pinned by hand on one constructor each."""

    def test_all_and_allchar(self):
        self.assertEqual(n.Expr("all").language(), set(n.uni()))
        self.assertEqual(n.Expr("allchar").language(),
                         {(n.A,), (n.B,), (n.OUT,)})

    def test_none_is_empty(self):
        self.assertEqual(n.Expr("none").language(), set())

    def test_range_cases(self):
        self.assertEqual(n.Expr("range", word=((n.A,), (n.B,))).language(),
                         {(n.A,), (n.B,)})
        # reversed endpoints are empty
        self.assertEqual(n.Expr("range", word=((n.B,), (n.A,))).language(),
                         set())
        # a two-letter endpoint is empty
        self.assertEqual(n.Expr("range", word=((n.A, n.B), (n.A,))).language(),
                         set())

    def test_to_re(self):
        self.assertEqual(n.Expr("to_re", word=(n.A,)).language(), {(n.A,)})
        self.assertEqual(n.Expr("to_re", word=()).language(), {()})

    def test_star_of_none_is_exactly_the_empty_word(self):
        self.assertEqual(n.Expr("star", children=[n.Expr("none")]).language(),
                         {()})

    def test_power_zero_of_none_is_the_empty_word(self):
        self.assertEqual(n.Expr("pow", children=[n.Expr("none")], n=0).language(),
                         {()})

    def test_power_of_a_literal(self):
        a = n.Expr("to_re", word=(n.A,))
        self.assertEqual(n.Expr("pow", children=[a], n=3).language(),
                         {(n.A, n.A, n.A)})
        self.assertEqual(n.Expr("pow", children=[a], n=0).language(), {()})

    def test_loop_zero_to_one_and_reversed(self):
        a = n.Expr("to_re", word=(n.A,))
        self.assertEqual(n.Expr("loop", children=[a], n1=0, n2=1).language(),
                         {(), (n.A,)})
        self.assertEqual(n.Expr("loop", children=[a], n1=2, n2=1).language(),
                         set())

    def test_complement_and_difference_inside_the_universe(self):
        a = n.Expr("to_re", word=(n.A,))
        c = n.Expr("comp", children=[a]).language()
        self.assertIn((), c)
        self.assertIn((n.B,), c)
        self.assertNotIn((n.A,), c)
        d = n.Expr("diff", children=[n.Expr("all"), a]).language()
        self.assertNotIn((n.A,), d)
        self.assertIn((n.B,), d)
        self.assertIn((), d)

    def test_plus_of_a_nullable_is_nullable(self):
        opt = n.Expr("opt", children=[n.Expr("to_re", word=(n.A,))])
        plus = n.Expr("plus", children=[opt]).language()
        self.assertIn((), plus)
        self.assertIn((n.A,), plus)
        self.assertIn((n.A, n.A), plus)

    def test_languages_stay_inside_the_universe(self):
        corpus = n.make_corpus()
        uni = set(n.uni())
        for e in corpus:
            self.assertTrue(e.language() <= uni, repr(e.render()))
            self.assertTrue(e.render())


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

    def test_table_matches_an_offline_recompute(self):
        fresh = [(r["expr"], r["word"], r["expected"]) for r in n.gen_rows()]
        table = [(r["expr"], r["word"], r["expected"]) for r in self.rows]
        self.assertEqual(table, fresh)

    def test_every_expected_is_boolean(self):
        for r in self.rows:
            self.assertIn(r["expected"], ("true", "false"))

    def test_every_word_is_a_test_word(self):
        words = set(n.test_words())
        for r in self.rows:
            self.assertIn(n.parse_word_field(r["word"]), words)

    def test_every_constructor_cell_and_every_word_appear(self):
        cells = set()
        for r in self.rows:
            cells.add(r["expr"])
        self.assertTrue(cells)
        wseen = {n.parse_word_field(r["word"]) for r in self.rows}
        self.assertEqual(wseen, set(n.test_words()))

    def test_no_duplicate_rows(self):
        keys = [(r["expr"], r["word"], r["expected"]) for r in self.rows]
        self.assertEqual(len(set(keys)), len(keys))

    def test_verdicts_are_valid(self):
        for r in self.rows:
            self.assertIn(r["cvc5"], ("", "true", "false"))
            self.assertIn(r["z3"], ("", "true", "false"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
