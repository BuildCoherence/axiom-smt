#!/usr/bin/env python3
"""Unit tests for the independent universal-instance substituter and the row
generation.  Offline: no solver is run."""

import importlib.util
import unittest
from pathlib import Path


MODULE_PATH = Path(__file__).with_name("quantified_instance_vectors.py")
_spec = importlib.util.spec_from_file_location("quantified_instance_vectors", MODULE_PATH)
q = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(q)


class SubstituterTests(unittest.TestCase):
    def test_simple_single_binder(self):
        body = q.quant("forall", [("x", "U")],
                       q.app("q", [q.var("x", "U"), q.app("f", [q.var("x", "U")])]))
        out = q.substitute(body, [("x", "U")], [q.const("ca")])
        self.assertEqual(out, q.app("q", [q.const("ca"), q.app("f", [q.const("ca")])]))

    def test_shadowing_preserves_inner_binder(self):
        inner = q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))
        body = q.quant("forall", [("x", "U")],
                       q.con("and", [q.app("q", [q.var("x", "U"), q.var("x", "U")]), inner]))
        out = q.substitute(body, [("x", "U")], [q.const("ca")])
        self.assertEqual(
            out, q.con("and", [q.app("q", [q.const("ca"), q.const("ca")]),
                               q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))]))

    def test_two_inner_binders_de_bruijn_order(self):
        # block z (outer) y (inner); de Bruijn: vector[0]=cv is y (innermost),
        # vector[1]=cb is z (outermost).
        body = q.quant("forall", [("z", "U"), ("y", "V")],
                       q.eq(q.var("z", "U"), q.app("g", [q.var("y", "V"), q.var("z", "U")])))
        out = q.substitute(body, [("y", "V"), ("z", "U")], [q.const("cv"), q.const("cb")])
        # z -> cb, y -> cv:  = cb (g cv cb)
        self.assertEqual(out, q.eq(q.const("cb"), q.app("g", [q.const("cv"), q.const("cb")])))

    def test_exists_binder_preserved(self):
        body = q.quant("forall", [("x", "U")],
                       q.quant("exists", [("z", "U")],
                               q.app("q", [q.var("x", "U"), q.var("z", "U")])))
        out = q.substitute(body, [("x", "U")], [q.const("ca")])
        self.assertEqual(
            out, q.quant("exists", [("z", "U")],
                         q.app("q", [q.const("ca"), q.var("z", "U")])))

    def test_vector_length_mismatch_is_refused(self):
        body = q.quant("forall", [("x", "U")], q.app("q", [q.var("x", "U"), q.const("ca")]))
        with self.assertRaises(ValueError):
            q.substitute(body, [("x", "U")], [q.const("ca"), q.const("cb")])


class RowTests(unittest.TestCase):
    def test_rows_well_formed(self):
        rows = q.row_rows()
        self.assertEqual(len(rows), 7)
        expected_ids = ["r%d" % i for i in range(1, 8)]
        self.assertEqual([r[0] for r in rows], expected_ids)
        for (rid, assertion, block, vector, wrong_kind) in rows:
            self.assertIsInstance(assertion, tuple)
            self.assertEqual(assertion[0], "forall")
            self.assertEqual(len(block), len(vector))
            self.assertEqual(block, tuple(reversed(assertion[1])))
            self.assertIn(wrong_kind, ("unsubstituted", "swapped"))

    def test_expected_is_substituted_block(self):
        (rid, assertion, block, vector, _) = q.row_rows()[0]
        self.assertEqual(rid, "r1")
        out = q.substitute(assertion, block, vector)
        self.assertEqual(out, q.app("q", [q.const("ca"), q.app("f", [q.const("ca")])]))


class RefusalTests(unittest.TestCase):
    def test_vector_entry_of_another_sort_is_refused(self):
        body = q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))
        with self.assertRaises(ValueError):
            q.substitute(body, [("x", "U")], [q.const("cv")])

    def test_open_vector_entry_is_refused(self):
        body = q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))
        with self.assertRaises(ValueError):
            q.substitute(body, [("x", "U")], [q.var("y", "U")])

    def test_binary_function_returns_its_declared_sort(self):
        term = q.app("g", [q.const("ca"), q.const("cv")])
        self.assertEqual(q.sort_of(term), "U")


class GeneratedRowTests(unittest.TestCase):
    def test_at_least_the_minimum_rows_with_every_block_variable_used(self):
        rows = q.all_rows()
        self.assertGreaterEqual(len(rows), q.MINIMUM_ROWS)
        self.assertEqual(len({row[0] for row in rows}), len(rows))
        for (rid, assertion, vector, first) in rows[len(q.row_rows()):]:
            block = q.block_of(assertion)
            self.assertEqual(len(block), len(vector))
            self.assertIsNone(first)
            counts = [q.count_free(assertion[2], name) for (name, _) in block]
            self.assertGreater(min(counts), 0, rid)
            self.assertGreaterEqual(max(counts), 2, rid)
            q.substitute(assertion, block, vector)

    def test_generation_is_seeded(self):
        self.assertEqual(q.generated_rows(), q.generated_rows())

    def test_free_occurrence_replacement_skips_a_shadowed_variable(self):
        inner = q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))
        body = q.con("and", [inner, q.app("p", [q.var("x", "U")])])
        self.assertEqual(q.count_free(body, "x"), 1)
        out = q.replace_free_occurrence(body, "x", 0, q.const("wu"))
        self.assertEqual(out, q.con("and", [inner, q.app("p", [q.const("wu")])]))
        with self.assertRaises(ValueError):
            q.replace_free_occurrence(body, "x", 1, q.const("wu"))

    def test_plants_differ_from_the_expected_instance(self):
        import random
        rng = random.Random(1)
        for (rid, assertion, vector, first) in q.all_rows():
            expected = q.substitute(assertion, q.block_of(assertion), vector)
            plants = q.instance_plants(rng, assertion, vector, first)
            self.assertLessEqual(len(plants), q.PLANT_ATTEMPTS + 1)
            for (kind, wrong) in plants:
                self.assertIn(kind, ("unsubstituted", "wrong_term", "swapped"))
                self.assertNotEqual(wrong, expected, rid)

    def test_a_single_occurrence_gets_no_occurrence_plant(self):
        import random
        # x occurs once: changing it is again a uniform substitution.
        assertion = q.quant("forall", [("x", "U")], q.app("p", [q.var("x", "U")]))
        self.assertEqual(q.instance_plants(random.Random(3), assertion, (q.const("ca"),)), [])

    def test_ill_sorted_vector_is_refused_by_the_substituter(self):
        import random
        rng = random.Random(2)
        for (rid, assertion, vector, _) in q.all_rows():
            wrong = q.ill_sorted_vector(rng, assertion, vector)
            with self.assertRaises(ValueError, msg=rid):
                q.substitute(assertion, q.block_of(assertion), wrong)

    def test_vector_cell_is_one_list(self):
        self.assertEqual(q.smt_vector((q.const("cv"), q.app("f", [q.const("ca")]))),
                         "(cv (f ca))")


class SortResolutionTests(unittest.TestCase):
    def test_constants_resolve(self):
        self.assertEqual(q.CONSTANTS["ca"], "U")
        self.assertEqual(q.CONSTANTS["cb"], "U")
        self.assertEqual(q.CONSTANTS["cv"], "V")

    def test_bound_name_is_not_a_constant(self):
        self.assertNotIn("x", q.CONSTANTS)
        self.assertNotIn("y", q.CONSTANTS)


if __name__ == "__main__":
    unittest.main(verbosity=2)
