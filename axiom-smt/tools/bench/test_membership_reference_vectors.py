"""Offline tests for the membership reference-vector generator.

These exercise the deterministic, solver-free parts: row generation, the
SMT-LIB and DSL renderings, the batch SMT structure, and the agreement / count
checks.  Running the solvers (generate / confirm) is a workstation step, not a
unit test, and is exercised separately.
"""

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import membership_reference_vectors as m  # noqa: E402


def dsl_rows():
    """generate_rows() with constraints rendered as the DSL string, as the
    fixture stores them."""
    return [{"id": r["id"], "constraints": m.constraints_dsl(r["constraints"])}
            for r in m.generate_rows()]


class RowGenerationTest(unittest.TestCase):
    def test_deterministic(self):
        r1 = m.generate_rows()
        r2 = m.generate_rows()
        self.assertEqual(len(r1), len(r2))
        for a, b in zip(r1, r2):
            self.assertEqual(m.constraints_dsl(a["constraints"]),
                             m.constraints_dsl(b["constraints"]))

    def test_row_count(self):
        self.assertGreaterEqual(len(m.generate_rows()), 2000)

    def test_operator_coverage(self):
        rows = dsl_rows()
        for op in m.OPS:
            n = sum(1 for r in rows if m.OP_DSL[op] in r["constraints"])
            self.assertGreaterEqual(n, 50, "operator %s" % op)

    def test_complement_and_negative_minimums(self):
        rows = dsl_rows()
        n_comp = sum(1 for r in rows if "comp(" in r["constraints"])
        n_neg = sum(1 for r in rows
                    if "notin(" in r["constraints"] or "neq(" in r["constraints"])
        self.assertGreaterEqual(n_comp, 100)
        self.assertGreaterEqual(n_neg, 100)

    def test_boundary_rows_present(self):
        dsls = [m.constraints_dsl(r["constraints"])
                for r in m.generate_rows()[:24]]
        self.assertIn("eq([])", dsls)
        self.assertIn("in(none())", dsls)
        self.assertIn("in(all())", dsls)
        self.assertTrue(any("loop(0,0," in d for d in dsls))
        self.assertTrue(any("pow(0," in d for d in dsls))
        self.assertTrue(any("comp(comp(" in d for d in dsls))

    def test_loop_and_power_bounds_stay_small(self):
        # loop / power bounds stay small so the reference build is bounded;
        # every node in every generated expression respects the bounds.
        def check(node):
            if node is None:
                return
            t = node[0]
            if t == "loop":
                self.assertTrue(0 <= node[2] <= node[3] <= 5, node)
            elif t == "power":
                self.assertTrue(0 <= node[2] <= 3, node)
            if t in ("concat", "union", "inter", "diff"):
                check(node[1])
                check(node[2])
            elif t in ("star", "plus", "opt", "comp"):
                check(node[1])
        for r in m.generate_rows():
            for c in r["constraints"]:
                check(c[1] if c[0] in ("in", "notin") else None)


class RenderingTest(unittest.TestCase):
    def test_smte_atoms(self):
        self.assertEqual(m.smte(("none",)), "re.none")
        self.assertEqual(m.smte(("all",)), "re.all")
        self.assertEqual(m.smte(("allchar",)), "re.allchar")
        self.assertEqual(m.smte(("tore", (97, 98))), "(str.to_re \"ab\")")
        self.assertEqual(m.smte(("range", 97, 99)), "(re.range \"a\" \"c\")")

    def test_smte_compound(self):
        self.assertEqual(m.smte(("star", ("tore", (97,)))),
                         "(re.* (str.to_re \"a\"))")
        self.assertEqual(m.smte(("plus", ("allchar",))), "(re.+ re.allchar)")
        self.assertEqual(m.smte(("opt", ("none",))), "(re.opt re.none)")
        self.assertEqual(m.smte(("comp", ("all",))), "(re.comp re.all)")
        self.assertEqual(m.smte(("concat", ("none",), ("all",))),
                         "(re.++ re.none re.all)")
        self.assertEqual(m.smte(("inter", ("all",), ("allchar",))),
                         "(re.inter re.all re.allchar)")
        self.assertEqual(m.smte(("diff", ("all",), ("allchar",))),
                         "(re.diff re.all re.allchar)")
        self.assertEqual(m.smte(("union", ("none",), ("all",))),
                         "(re.union re.none re.all)")

    def test_smte_power_and_loop(self):
        self.assertEqual(m.smte(("power", ("tore", (98,)), 3)),
                         "((_ re.^ 3) (str.to_re \"b\"))")
        self.assertEqual(m.smte(("loop", ("allchar",), 1, 2)),
                         "((_ re.loop 1 2) re.allchar)")

    def test_smt_constraint(self):
        self.assertEqual(m.smt_constraint(("in", ("star", ("tore", (97,))))),
                         "(str.in_re x (re.* (str.to_re \"a\")))")
        self.assertEqual(
            m.smt_constraint(("notin", ("tore", (97,)))),
            "(not (str.in_re x (str.to_re \"a\")))")
        self.assertEqual(m.smt_constraint(("eq", (97, 98))), "(= x \"ab\")")
        self.assertEqual(m.smt_constraint(("neq", (97, 98))),
                         "(not (= x \"ab\"))")

    def test_wordstr_escapes(self):
        self.assertEqual(m.wordstr((97, 98)), "\"ab\"")
        self.assertEqual(m.wordstr(()), "\"\"")
        self.assertEqual(m.wordstr((0x10000,)), "\"\\u{10000}\"")
        self.assertEqual(m.wordstr((0, 0x22, 0x5c)),
                         "\"\\u{0}\\u{22}\\u{5c}\"")

    def test_dsl_render(self):
        star_tore = ("in", ("star", ("tore", (97,))))
        self.assertEqual(m.constraints_dsl([star_tore]),
                         "in(star(tore([97])))")
        self.assertEqual(m.constraints_dsl([("eq", (97, 98)), ("neq", ())]),
                         "eq([97,98]);neq([])")
        loop_allchar = ("in", ("loop", ("allchar",), 1, 2))
        pow_tore = ("in", ("power", ("tore", (97,)), 0))
        self.assertEqual(m.constraints_dsl([loop_allchar, pow_tore]),
                         "in(loop(1,2,allchar()));in(pow(0,tore([97])))")

    def test_build_smt_structure(self):
        rows = [{"constraints": [("in", ("none",))]},
                {"constraints": [("eq", (97,)), ("neq", (97,))]}]
        smt = m.build_smt(rows)
        self.assertIn("(set-logic QF_S)", smt)
        self.assertIn("(declare-const x String)", smt)
        self.assertEqual(smt.count("(push 1)"), 2)
        self.assertEqual(smt.count("(pop 1)"), 2)
        self.assertEqual(smt.count("(check-sat)"), 2)


class CheckLogicTest(unittest.TestCase):
    def test_agreement_clean(self):
        rows = [
            {"id": "e", "constraints": "in(all())", "expected": "sat",
             "cvc5": "sat", "z3": "sat"},
            {"id": "f", "constraints": "in(none())", "expected": "unsat",
             "cvc5": "unsat", "z3": "unsat"},
            {"id": "g", "constraints": "in(all())", "expected": "",
             "cvc5": "sat", "z3": "unknown"},
        ]
        self.assertEqual(m.check_agreement(rows), [])

    def test_agreement_flags_solver_mismatch(self):
        rows = [{"id": "c", "constraints": "in(all())", "expected": "sat",
                 "cvc5": "sat", "z3": "unsat"}]
        errs = m.check_agreement(rows)
        self.assertEqual(len(errs), 1)
        self.assertIn("c", errs[0])

    def test_agreement_flags_kept_apart_that_agrees(self):
        rows = [{"id": "d", "constraints": "in(all())", "expected": "",
                 "cvc5": "sat", "z3": "sat"}]
        self.assertEqual(len(m.check_agreement(rows)), 1)

    def test_counts_pass_on_generated(self):
        rows = dsl_rows()
        for r in rows:
            r["expected"] = "sat"
            r["cvc5"] = "sat"
            r["z3"] = "sat"
        self.assertEqual(m.check_counts(rows), [])

    def test_counts_flags_low_agreement(self):
        rows = dsl_rows()[:100]
        for r in rows:
            r["expected"] = "sat"
            r["cvc5"] = "sat"
            r["z3"] = "sat"
        self.assertTrue(any("agreed" in e for e in m.check_counts(rows)))


if __name__ == "__main__":
    unittest.main()
