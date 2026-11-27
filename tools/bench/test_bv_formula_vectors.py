"""Tests for the pinned small bit-vector FORMULA reference vectors tool.

Hand-derived cases (every named case plus extras), the two-rendering tree
identity, and the offline `check` guard (passes on the fixture; fails on a
changed status, a changed count, a missing row, a duplicated id).
"""
import importlib.util
import tempfile
import unittest
from pathlib import Path

MODULE = Path(__file__).with_name("bv_formula_vectors.py")
_spec = importlib.util.spec_from_file_location("bv_formula_vectors", MODULE)
bfv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(bfv)

# Hand-derived expected (status, count) for every named case.
NAMED_EXPECTED = {
    "named-ult-diff": ("unsat", 0), "named-ult-agree": ("sat", 4),
    "named-slt-diff": ("unsat", 0), "named-slt-agree": ("sat", 4),
    "named-ule-diff": ("unsat", 0), "named-ule-agree": ("sat", 4),
    "named-sle-diff": ("unsat", 0), "named-sle-agree": ("sat", 4),
    "named-uaddo-diff": ("unsat", 0), "named-uaddo-agree": ("sat", 4),
    "named-saddo-diff": ("unsat", 0), "named-saddo-agree": ("sat", 4),
    "named-usubo-diff": ("unsat", 0), "named-usubo-agree": ("sat", 4),
    "named-ssubo-diff": ("unsat", 0), "named-ssubo-agree": ("sat", 4),
    "named-add-diff": ("unsat", 0), "named-add-agree": ("sat", 4),
    "named-nego-diff": ("unsat", 0), "named-nego-agree": ("sat", 2),
    "named-distinct3-w1": ("unsat", 0), "named-distinct3-w2": ("sat", 24),
    "named-pwdist-w1": ("unsat", 0),
    "named-xplus1-w1": ("unsat", 0), "named-xplus1-w2": ("unsat", 0),
    "named-xplus1-w3": ("unsat", 0), "named-xplus1-w4": ("unsat", 0),
    "named-xmul2-w2": ("unsat", 0), "named-xmul2-w3": ("unsat", 0),
    "named-xmul2-w4": ("unsat", 0),
    "named-negzero-w1": ("unsat", 0),
    "named-sdivo-w1": ("sat", 1), "named-mul15-w4": ("sat", 2),
    "named-xsq2-w4": ("unsat", 0),
}

# Extra hand-derived cases (cover =>, ite, distinct, overflow-and-equality).
EXTRA = [
    ([("a", 2), ("b", 2)], "(=> (bvult a b) (bvule a b))", "sat", 16),
    ([("a", 2), ("b", 2)], "(and (bvult a b) (bvugt a b))", "unsat", 0),
    ([("a", 3)],
     "(bvuge (ite (bvslt a (_ bv0 3)) (_ bv0 3) (bvmul a (_ bv2 3))) "
     "(_ bv0 3))", "sat", 8),
    ([("x", 2), ("y", 2)], "(distinct x y)", "sat", 12),
    ([("a", 4), ("b", 4)],
     "(and (bvsmulo a b) (bvule a (_ bv1 4)) (bvule b (_ bv1 4)))", "unsat", 0),
    ([("x", 2)], "(not (distinct x (_ bv0 2)))", "sat", 1),
]


def _hand_cases():
    cases = []
    for rid, vardefs, formula in bfv.named_cases():
        status, count = NAMED_EXPECTED[rid]
        cases.append((rid, list(vardefs), formula, status, count))
    for i, (vardefs, formula, status, count) in enumerate(EXTRA):
        cases.append((f"hand-extra-{i}", list(vardefs), formula, status, count))
    return cases


HAND_CASES = _hand_cases()


def analyze_case(vardefs, formula):
    var_widths = dict(vardefs)
    names = {n for n, _ in vardefs}
    ast = bfv.parse_formula(formula, names)
    bfv._type(ast, var_widths)  # raises on ill-typed
    return bfv.analyze(ast, vardefs, var_widths)


class HandCaseTests(unittest.TestCase):
    def test_has_at_least_30_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 30)

    def test_every_named_case_present(self):
        ids = {c[0] for c in HAND_CASES}
        self.assertEqual(set(NAMED_EXPECTED), ids & set(NAMED_EXPECTED))
        self.assertTrue(set(NAMED_EXPECTED) <= ids)

    def test_hand_derived_status_and_count(self):
        for rid, vardefs, formula, status, count in HAND_CASES:
            st, _wit, cnt, _sat = analyze_case(vardefs, formula)
            self.assertEqual(st, status, f"{rid}: status")
            self.assertEqual(cnt, count, f"{rid}: count")

    def test_reuses_operator_level_evaluator(self):
        # The 20 named operator-level operators are delegated to bvref.evaluate.
        self.assertEqual(bfv.OP_LEVEL_OPS, set(bfv.bvref.OPERATORS) -
                         {"bvequal", "bvdistinct"})


class RenderingTests(unittest.TestCase):
    def test_two_renderings_are_the_same_tree(self):
        for rid, vardefs, formula, status, _count in HAND_CASES:
            names = {n for n, _ in vardefs}
            ast = bfv.parse_formula(formula, names)
            # rendering 1: canonical prefix form round-trips the tree
            self.assertEqual(bfv.render_prefix(ast), formula, rid)
            # rendering 2: the SMT-LIB script embeds the same tree
            script = bfv.script_for(vardefs, [formula])
            assert_term = [ln for ln in script.splitlines()
                           if ln.startswith("(assert ")]
            self.assertEqual(len(assert_term), 1, rid)
            term = assert_term[0][len("(assert "):-1]
            self.assertEqual(term, formula, rid)
            self.assertEqual(bfv.parse_formula(term, names), ast, rid)

    def test_script_has_logic_and_declarations(self):
        vardefs = [("a", 1), ("b", 2)]
        script = bfv.script_for(vardefs, ["(bvule a a)"]).splitlines()
        self.assertEqual(script[0], "(set-logic QF_BV)")
        self.assertIn("(declare-const a (_ BitVec 1))", script)
        self.assertIn("(declare-const b (_ BitVec 2))", script)
        self.assertEqual(script[-1], "(exit)")


class CheckTests(unittest.TestCase):
    FIXTURE = bfv.DEFAULT_FIXTURE

    def _scratch(self, mutate_lines):
        lines = Path(self.FIXTURE).read_text().splitlines()
        mutate_lines(lines)
        fd, path = tempfile.mkstemp(suffix=".tsv")
        with open(path, "w") as f:
            f.write("\n".join(lines) + "\n")
        return path

    def _row_index(self, lines, rid):
        for i, ln in enumerate(lines):
            if ln and not ln.startswith("# ") and ln.split("\t")[0] == rid:
                return i
        raise AssertionError(f"row {rid} not found")

    def test_check_passes_on_fixture(self):
        self.assertEqual(bfv.check(self.FIXTURE), [])

    def test_check_fails_on_changed_status(self):
        def mutate(lines):
            i = self._row_index(lines, "named-ult-agree")
            f = lines[i].split("\t")
            f[3], f[4], f[5] = "unsat", "", "0"  # flip sat -> unsat
            lines[i] = "\t".join(f)
        path = self._scratch(mutate)
        try:
            problems = bfv.check(path)
            self.assertTrue(any("status" in p for p in problems),
                            f"no status problem: {problems}")
        finally:
            Path(path).unlink()

    def test_check_fails_on_changed_count(self):
        def mutate(lines):
            i = self._row_index(lines, "named-ult-agree")
            f = lines[i].split("\t")
            f[5] = "5"  # count 4 -> 5 (fixture says sat/4)
            lines[i] = "\t".join(f)
        path = self._scratch(mutate)
        try:
            problems = bfv.check(path)
            self.assertTrue(any("count" in p for p in problems),
                            f"no count problem: {problems}")
        finally:
            Path(path).unlink()

    def test_check_fails_on_missing_row(self):
        def mutate(lines):
            i = self._row_index(lines, "named-xsq2-w4")
            lines.pop(i)
            # fix the header row count so parse passes and check reaches the
            # row-set guard (the column-header line is not a data row)
            data = [l for l in lines if l and not l.startswith("#")]
            nrows = len(data) - 1  # data[0] is the column header
            for j, ln in enumerate(lines):
                if ln.startswith("# rows:"):
                    lines[j] = f"# rows: {nrows}"
                    break
        path = self._scratch(mutate)
        try:
            problems = bfv.check(path)
            self.assertTrue(any("missing" in p for p in problems),
                            f"no missing-row problem: {problems}")
        finally:
            Path(path).unlink()

    def test_parse_rejects_duplicated_id(self):
        def mutate(lines):
            i = self._row_index(lines, "named-xsq2-w4")
            dup = lines[i].replace("named-xsq2-w4", "named-ult-agree", 1)
            lines.insert(i + 1, dup)
        path = self._scratch(mutate)
        try:
            with self.assertRaises(bfv.FixtureError):
                bfv.parse_fixture(Path(path).read_text())
        finally:
            Path(path).unlink()


if __name__ == "__main__":
    unittest.main()
