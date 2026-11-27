#!/usr/bin/env python3
"""Tests for the independent array model check tool.

Covers: the pinned fixtures against their recorded solver verdicts (the twenty
base models, the single-value alterations, the oracle's falsifying alterations,
and the seeded synthetic evaluation sample), the deterministic synthetic
sampling (its rule and seed), and the model-to-assertions translation.
"""
import random
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import array_model_check as m


def read_rows(path):
    """The data rows of one fixture: a list of (id, kind, detail, cvc5, z3)."""
    rows = []
    for line in Path(path).read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if fields[0] == "id":
            continue
        rows.append(tuple(fields))
    return rows


def head(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        if not line.startswith("# "):
            continue
        key, _, rest = line[2:].partition(" ")
        out[key] = rest
    return out


class ModelCheckFixtureTests(unittest.TestCase):
    def setUp(self):
        self.rows = read_rows(m.OUT)

    def test_carries_every_base_model_and_alteration(self):
        kinds = {}
        for _id, kind, _detail, _cvc5, _z3 in self.rows:
            kinds[kind] = kinds.get(kind, 0) + 1
        self.assertEqual(kinds.get("base"), 20)
        self.assertEqual(kinds.get("alt"), 409)
        self.assertEqual(kinds.get("oracle"), 574)

    def test_the_single_value_alterations_split_vetoed_and_accepted(self):
        sat = 0
        unsat = 0
        for _id, kind, _detail, cvc5, _z3 in self.rows:
            if kind != "alt":
                continue
            if cvc5 == "sat":
                sat += 1
            elif cvc5 == "unsat":
                unsat += 1
        self.assertEqual((unsat, sat), (136, 273))

    def test_every_row_is_decided_by_both_solvers(self):
        for _id, kind, _detail, cvc5, z3 in self.rows:
            self.assertIn(cvc5, ("sat", "unsat"), "a missing cvc5 answer")
            self.assertIn(z3, ("sat", "unsat"), "a missing z3 answer")
            self.assertEqual(cvc5, z3, "the two solvers disagree")
            if kind == "base":
                self.assertEqual(cvc5, "sat", "a base model is not sat")
            if kind == "oracle":
                self.assertEqual(cvc5, "unsat", "an oracle alteration is not unsat")

    def test_pins_the_reference_solver_binaries(self):
        top = head(m.OUT)
        self.assertEqual(top["tool"], "array_model_check.py")
        self.assertEqual(len(top["cvc5_bin_sha256"]), 64)
        self.assertEqual(len(top["z3_bin_sha256"]), 64)


class SyntheticFixtureTests(unittest.TestCase):
    def test_the_sample_rule_and_seed_are_pinned(self):
        top = head(m.SYN_OUT)
        self.assertEqual(top["mode"], "synthetic")
        self.assertEqual(int(top["seed"]), m.DEFAULT_SEED)
        size, _, total = top["sample"].split()
        self.assertEqual(int(size), m.DEFAULT_SAMPLE)
        self.assertEqual(int(total), 94608)

    def test_every_sampled_case_is_answered_by_both_and_matches(self):
        rows = read_rows(m.SYN_OUT)
        self.assertEqual(len(rows), m.DEFAULT_SAMPLE)
        for _id, kind, detail, cvc5, z3 in rows:
            self.assertEqual(kind, "synthetic")
            self.assertIn(cvc5, ("sat", "unsat"), "a missing solver answer")
            self.assertEqual(cvc5, z3, "the two solvers disagree")
            expected = "sat" if detail.rsplit(" ", 1)[1] == "g1" else "unsat"
            self.assertEqual(cvc5, expected, "a verdict differs from the expected")

    def test_the_fixture_is_the_seeded_sample_of_the_universe(self):
        values = m.synthetic_values()
        terms = m.synthetic_terms()
        cases = []
        for va_index, va in enumerate(values):
            for vb_index, vb in enumerate(values):
                for term_index, tree, is_array in terms:
                    probes = (0, 1, 2) if is_array else (None,)
                    for probe in probes:
                        for good in (True, False):
                            cases.append((va_index, vb_index, term_index, tree,
                                          is_array, probe, good))
        self.assertEqual(len(cases), 94608)
        chosen = sorted(random.Random(m.DEFAULT_SEED).sample(range(len(cases)),
                                                             m.DEFAULT_SAMPLE))

        def detail(case):
            va_index, vb_index, term_index, _tree, is_array, probe, good = case
            return ("va%d vb%d t%d %s p%d g%d"
                    % (va_index, vb_index, term_index,
                       "arr" if is_array else "sca",
                       -1 if probe is None else probe, 1 if good else 0))

        expected = {detail(cases[i]) for i in chosen}
        fixture = {row[0] for row in read_rows(m.SYN_OUT)}
        self.assertEqual(fixture, expected,
                         "the fixture is not the seeded sample of the universe")

    def test_the_sample_reproduces_and_moves_with_the_seed(self):
        values = m.synthetic_values()
        terms = m.synthetic_terms()
        cases = []
        for va_index, va in enumerate(values):
            for vb_index, vb in enumerate(values):
                for term_index, tree, is_array in terms:
                    probes = (0, 1, 2) if is_array else (None,)
                    for probe in probes:
                        for good in (True, False):
                            cases.append((va_index, vb_index, term_index, tree,
                                          is_array, probe, good))
        first = sorted(random.Random(m.DEFAULT_SEED).sample(range(len(cases)),
                                                            m.DEFAULT_SAMPLE))
        second = sorted(random.Random(m.DEFAULT_SEED).sample(range(len(cases)),
                                                             m.DEFAULT_SAMPLE))
        other = sorted(random.Random(m.DEFAULT_SEED + 1).sample(range(len(cases)),
                                                               m.DEFAULT_SAMPLE))
        self.assertEqual(first, second, "the same seed does not reproduce the sample")
        self.assertNotEqual(first, other, "a different seed gives the same sample")


class ModelToSmt2Tests(unittest.TestCase):
    def test_pins_the_constants_and_the_arrays_over_the_original(self):
        orig = m.FIXTURE / "orig" / "h_adm_one_elem.smt2"
        model = m._load_ordered(
            (m.FIXTURE / "models" / "h_adm_one_elem.lift").read_text())
        text = m.model_to_smt2(str(orig), model)
        self.assertIn("(set-logic QF_AX)", text)
        self.assertIn("(assert (= e v_Elem_1))", text)
        self.assertIn("(assert (= (select a v_Idx_0) v_Elem_1))", text)
        self.assertIn("(check-sat)", text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
