#!/usr/bin/env python3
"""Tests for quantified_reference_corpus.py.

Covers:
  * 30+ hand-derived evaluator cases (each item-2 construct once, shadowing in
    both directions, the forall-exists / exists-forall alternation pair).
  * sensitivity: flipping one table entry changes at least one expected value.
  * check detection: a changed expected value, a missing row, a duplicated row,
    and a changed formula are each detected (exit non-zero).

Run standalone:  python3 test_quantified_reference_corpus.py
Or via unittest: python3 -m unittest test_quantified_reference_corpus
"""

import importlib.util
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("qrc", HERE / "quantified_reference_corpus.py")
qrc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(qrc)


def _u2():
    """U={u0,u1} with c0=u1, f0=swap, f1=id, p0(u0)=T/p0(u1)=F, p1=diagonal,
    g0=projection1; plus V={v0} (c2=v0, f2=id, p2(v0)=T)."""
    return qrc.Model(
        {"U": ["u0", "u1"], "V": ["v0"]},
        {"c0": {"result": "U", "args": []}, "f0": {"result": "U", "args": ["U"]},
         "f1": {"result": "U", "args": ["U"]}, "p0": {"result": "Bool", "args": ["U"]},
         "p1": {"result": "Bool", "args": ["U", "U"]}, "g0": {"result": "U", "args": ["U", "U"]},
         "c2": {"result": "V", "args": []}, "f2": {"result": "V", "args": ["V"]},
         "p2": {"result": "Bool", "args": ["V"]}},
        {"c0": {(): "u1"}, "f0": {("u0",): "u1", ("u1",): "u0"},
         "f1": {("u0",): "u0", ("u1",): "u1"}, "p0": {("u0",): True, ("u1",): False},
         "p1": {("u0", "u0"): True, ("u0", "u1"): False, ("u1", "u0"): False, ("u1", "u1"): True},
         "g0": {("u0", "u0"): "u0", ("u0", "u1"): "u0", ("u1", "u0"): "u1", ("u1", "u1"): "u1"},
         "c2": {(): "v0"}, "f2": {("v0",): "v0"}, "p2": {("v0",): True}})


def _u3():
    """U={u0,u1,u2}: f0=+1 cycle, f1=identity, p0(u0,u2)=T, rest F; g0=projection2."""
    u = ["u0", "u1", "u2"]
    f0 = {(u[i],): u[(i + 1) % 3] for i in range(3)}
    return qrc.Model(
        {"U": u},
        {"c0": {"result": "U", "args": []}, "f0": {"result": "U", "args": ["U"]},
         "f1": {"result": "U", "args": ["U"]}, "p0": {"result": "Bool", "args": ["U"]},
         "p1": {"result": "Bool", "args": ["U", "U"]}, "g0": {"result": "U", "args": ["U", "U"]}},
        {"c0": {(): "u2"}, "f0": f0, "f1": {(e,): e for e in u},
         "p0": {("u0",): True, ("u1",): False, ("u2",): True},
         "p1": {(a, b): a == b for a in u for b in u},
         "g0": {(a, b): b for a in u for b in u}})


HAND_CASES_U2 = (
    ("forall base", "(forall ((x U)) (p0 x))", False),
    ("exists base", "(exists ((x U)) (p0 x))", True),
    ("multivar 2", "(forall ((x U) (y U)) (= x y))", False),
    ("multivar 3", "(exists ((x U) (y U) (z U)) (= x y))", True),
    ("Bool binder", "(forall ((b Bool)) (ite b (p0 u0) (p0 u1)))", False),
    ("diffsort binder", "(forall ((x U) (y V)) (= x u0))", False),
    ("diffsort nested", "(exists ((y V)) (forall ((x U)) (= y v0)))", True),
    ("depth2 for-exists", "(forall ((x U)) (exists ((y U)) (= x y)))", True),
    ("depth2 exists-for (alt pair)", "(exists ((y U)) (forall ((x U)) (= x y)))", False),
    ("depth3", "(forall ((x U)) (exists ((y U)) (forall ((z U)) (= x z))))", False),
    ("depth3 alt", "(exists ((x U)) (forall ((y U)) (exists ((z U)) (= x z))))", True),
    ("shadow variable", "(forall ((x U)) (forall ((x U)) (= x u0)))", False),
    ("shadow variable exists", "(exists ((x U)) (forall ((x U)) (p0 x)))", False),
    ("shadow constant", "(exists ((c0 U)) (p0 c0))", True),
    ("shadow constant forall", "(forall ((c0 U)) (=> (p0 c0) (p0 (f0 c0))))", False),
    ("vacuous", "(forall ((x U)) (p0 u0))", True),
    ("vacuous exists", "(exists ((x U)) (= u0 u1))", False),
    ("under not", "(not (exists ((x U)) (= x u1)))", False),
    ("under and", "(and (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))", False),
    ("under or", "(or (forall ((x U)) (p0 x)) (exists ((x U)) (= x u0)))", True),
    ("under imp", "(=> (forall ((x U)) (p0 x)) (forall ((x U)) (not (p0 x))))", True),
    ("under xor", "(xor (exists ((x U)) (p0 x)) (forall ((x U)) (p0 x)))", True),
    ("under ite", "(ite (p0 u1) (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))", True),
    ("Bool equality", "(= (forall ((x U)) (p0 x)) (exists ((x U)) (p0 x)))", False),
    ("Bool equality nested",
     "(= (forall ((x U)) (exists ((y U)) (= x y))) (exists ((y U)) (forall ((x U)) (= x y))))",
     False),
    ("let binds quantifier", "(let ((b (exists ((x U)) (p0 x)))) (or b (p0 u1)))", True),
    ("let var shadowed by binder", "(let ((x u1)) (forall ((x U)) (p0 x)))", False),
    ("binder shadowed by let", "(forall ((x U)) (let ((x u0)) (p0 x)))", True),
    ("distinct 3", "(forall ((x U)) (distinct (f0 x) (f1 x) u0))", False),
    ("nested fn", "(forall ((x U)) (= (f0 (f0 x)) x))", True),
    ("nested fn g", "(exists ((x U)) (= (g0 x (f0 x)) u1))", True),
    ("term equality", "(exists ((x U)) (= (f0 x) u0))", True),
    ("term equality forall", "(forall ((x U)) (=> (= x u0) (p0 x)))", True),
)

HAND_CASES_U3 = (
    ("distinct 3 true (3-elem)",
     "(exists ((x U)) (distinct (f0 x) (f1 x) c0))", True),
    ("3-elem for-exists diag", "(forall ((x U)) (exists ((y U)) (p1 x y)))", True),
    ("3-elem exists-for diag", "(exists ((y U)) (forall ((x U)) (p1 x y)))", False),
)


def _gen_tmp():
    d = Path(tempfile.mkdtemp(prefix="qvcheck-"))
    qrc.generate(str(d))
    return d


def _first_obligation(corpus, idn="n01-swap-differs"):
    p = corpus / "interpretations" / idn / "obligations.tsv"
    lines = [l for l in p.read_text().splitlines() if l.strip()]
    return p, lines


class TestQuantifiedReferenceCorpus(unittest.TestCase):

    def test_evaluator_hand_cases(self):
        m2 = _u2()
        for _label, formula, expected in HAND_CASES_U2:
            got = qrc.expected_truth(m2, formula)
            self.assertEqual(got, expected, "U2 case: got %s want %s (%s)"
                             % (got, expected, formula))
        m3 = _u3()
        for _label, formula, expected in HAND_CASES_U3:
            got = qrc.expected_truth(m3, formula)
            self.assertEqual(got, expected, "U3 case: got %s want %s (%s)"
                             % (got, expected, formula))
        self.assertGreaterEqual(len(HAND_CASES_U2) + len(HAND_CASES_U3), 30)

    def test_flipped_table_changes_expected(self):
        m2 = _u2()
        before = [qrc.expected_truth(m2, f) for _l, f, _e in HAND_CASES_U2]
        m2.table["p0"][("u1",)] = True  # flip p0(u1)
        after = [qrc.expected_truth(m2, f) for _l, f, _e in HAND_CASES_U2]
        self.assertTrue(any(b != a for b, a in zip(before, after)),
                        "flipping p0(u1) changed no obligation value")

    def test_check_detects_changed_expected(self):
        corpus = _gen_tmp()
        p, lines = _first_obligation(corpus)
        parts = lines[0].split("\t")
        parts[2] = "false" if parts[2] == "true" else "true"
        p.write_text("\n".join([parts[0] + "\t" + parts[1] + "\t" + parts[2]]
                              + lines[1:]) + "\n")
        problems = qrc.check(corpus)
        self.assertTrue(any("expected value changed" in x for x in problems), problems)

    def test_check_detects_missing_row(self):
        corpus = _gen_tmp()
        p, lines = _first_obligation(corpus)
        p.write_text("\n".join(lines[1:]) + "\n")  # drop the first row
        problems = qrc.check(corpus)
        self.assertTrue(any("row count mismatch" in x or "hash mismatch" in x
                            for x in problems), problems)

    def test_check_detects_duplicate_row(self):
        corpus = _gen_tmp()
        p, lines = _first_obligation(corpus)
        p.write_text("\n".join(lines + [lines[0]]) + "\n")  # append a duplicate
        problems = qrc.check(corpus)
        self.assertTrue(any("row count mismatch" in x or "duplicate row id" in x
                            or "hash mismatch" in x for x in problems), problems)

    def test_check_detects_changed_formula(self):
        corpus = _gen_tmp()
        p, lines = _first_obligation(corpus)
        new = lines[0].replace("(p0 x)", "(p0 u1)") if "(p0 x)" in lines[0] \
            else lines[0] + " "  # any byte change alters the hash
        p.write_text("\n".join([new] + lines[1:]) + "\n")
        problems = qrc.check(corpus)
        self.assertTrue(any("hash mismatch" in x or "expected value changed" in x
                            for x in problems), problems)

    def test_clean_corpus_passes_check(self):
        corpus = _gen_tmp()
        self.assertEqual(qrc.check(corpus), [], "clean corpus should check OK")


if __name__ == "__main__":
    unittest.main()
