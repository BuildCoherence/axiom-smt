#!/usr/bin/env python3
"""Unit tests for the independent Skolemizer and the Skolem row generation.
Offline: no solver is run."""

import importlib.util
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("quantified_skolem_vectors.py")
_spec = importlib.util.spec_from_file_location("quantified_skolem_vectors", MODULE_PATH)
s = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(s)
iv = s.iv


def p(term):
    return iv.app("p", [term])


def q(left, right):
    return iv.app("q", [left, right])


class SkolemizerTests(unittest.TestCase):
    def test_root_existential_takes_a_constant(self):
        a = iv.quant("exists", [("x", "U")], p(iv.var("x", "U")))
        out = s.skolemize(a, (), (), [("sk0", ())])
        self.assertEqual(out, p(("const", "sk0", "U")))
        self.assertEqual(iv.smt_term(out), "(p sk0)")

    def test_witness_depends_on_the_enclosing_universal(self):
        a = iv.quant("forall", [("y", "U")],
                     iv.quant("exists", [("x", "U")], q(iv.var("y", "U"), iv.var("x", "U"))))
        found = {b[0]: b for b in s.blocks(a)}
        path, block, positive, enclosing, universal, polar = found[(0,)]
        self.assertTrue(positive and universal and polar)
        self.assertEqual(enclosing, (("y", "U"),))
        witnesses = s.plan(a, path, enclosing)
        self.assertEqual(witnesses, [("sk0", "U", ("y",))])
        out = s.skolemize(a, path, enclosing, [("sk0", ("y",))])
        self.assertEqual(iv.smt_term(out), "(forall ((y U)) (q y (sk0 y)))")
        self.assertEqual(s.witness_cell(witnesses, enclosing), "((sk0 (U) U (0)))")

    def test_negation_and_antecedent_flip_polarity(self):
        block = iv.quant("forall", [("x", "U")], p(iv.var("x", "U")))
        a = iv.con("implies", [block, ("not", block)])
        polarity = {b[0]: b[2] for b in s.blocks(a)}
        self.assertEqual(polarity, {(0,): False, (1, 0): False})

    def test_equality_gives_no_polarity(self):
        block = iv.quant("exists", [("x", "U")], p(iv.var("x", "U")))
        a = iv.eq(block, p(iv.const("ca")))
        self.assertEqual([b[5] for b in s.blocks(a)], [False])

    def test_inner_binder_capturing_a_dependency_is_renamed(self):
        # forall y. exists x. forall y. q(x, y): the witness's argument is the
        # outer y, so the inner y is renamed.
        inner = iv.quant("forall", [("y", "U")], q(iv.var("x", "U"), iv.var("y", "U")))
        a = iv.quant("forall", [("y", "U")], iv.quant("exists", [("x", "U")], inner))
        out = s.skolemize(a, (0,), (("y", "U"),), [("sk0", ("y",))])
        body = out[2]
        self.assertEqual(body[0], "forall")
        renamed = body[1][0][0]
        self.assertNotEqual(renamed, "y")
        witness = ("app", "sk0", (iv.var("y", "U"),), "U")
        self.assertEqual(body[2], q(witness, iv.var(renamed, "U")))

    def test_mixed_block_witnesses_are_in_de_bruijn_order(self):
        a = iv.quant("exists", [("x", "U"), ("z", "V")],
                     iv.app("qv", [iv.var("x", "U"), iv.var("z", "V")]))
        witnesses = s.plan(a, (), ())
        self.assertEqual([w[1] for w in witnesses], ["V", "U"])
        out = s.skolemize(a, (), (), [(n, d) for (n, _, d) in witnesses])
        self.assertEqual(iv.smt_term(out), "(qv sk1 sk0)")


class RowTests(unittest.TestCase):
    def test_rows_are_seeded_and_plentiful(self):
        rows = s.candidate_rows()
        self.assertEqual(len(rows), s.GENERATED_ROWS)
        self.assertGreaterEqual(len(rows), s.MINIMUM_ROWS)
        self.assertEqual([r[0] for r in rows], [r[0] for r in s.candidate_rows()])

    def test_every_wrong_kind_and_dependent_rows_occur(self):
        rows = s.candidate_rows()
        kinds = {r[6][0] for r in rows}
        self.assertEqual(kinds, {"constant_witness", "reversed", "wrong_occurrence"})
        self.assertGreater(sum(1 for r in rows if r[3]), len(rows) // 2)

    def test_chosen_blocks_are_directed_and_wrong_blocks_reversed(self):
        for (rid, assertion, path, enclosing, witnesses, conclusion, wrong) in s.candidate_rows():
            found = {b[0]: b for b in s.blocks(assertion)}
            _, block, positive, _, universal, polar = found[tuple(path)]
            self.assertTrue(universal and polar, rid)
            self.assertEqual(block[0] == "exists", positive, rid)
            self.assertFalse(iv.free_names(conclusion), rid)
            kind, wrong_path, _, wrong_witnesses, wrong_conclusion = wrong
            self.assertNotEqual(wrong_conclusion, assertion, rid)
            if kind == "reversed":
                wrong_block = found[tuple(wrong_path)]
                self.assertNotEqual(wrong_block[1][0] == "exists", wrong_block[2], rid)
            if kind == "constant_witness":
                self.assertTrue(enclosing, rid)
                self.assertTrue(all(not d for (_, _, d) in wrong_witnesses), rid)
            if kind == "wrong_occurrence":
                self.assertNotEqual(wrong_conclusion, conclusion, rid)


if __name__ == "__main__":
    unittest.main(verbosity=2)
