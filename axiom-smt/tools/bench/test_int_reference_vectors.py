import importlib.util
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

MODULE = Path(__file__).with_name("int_reference_vectors.py")
spec = importlib.util.spec_from_file_location("int_reference_vectors", MODULE)
iref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(iref)


def make_model(constants=None, func_rows=None, func_defaults=None,
               div_zero_rows=None, div_zero_default=0,
               mod_zero_rows=None, mod_zero_default=0):
    """A seven-tuple model for evaluate(): (constants, func_rows,
    func_defaults, div_zero_rows, div_zero_default, mod_zero_rows,
    mod_zero_default). Unnamed symbols keep values that let every kind be
    evaluated without a lookup failure."""
    base_constants = {"ix": 0, "iy": 0, "iz": 0, "rx": Fraction(0),
                      "cb": False}
    if constants:
        base_constants.update(constants)
    base_rows = {"h": {}}
    if func_rows:
        base_rows.update(func_rows)
    base_defaults = {"h": 0}
    if func_defaults:
        base_defaults.update(func_defaults)
    div_zero_rows = {} if div_zero_rows is None else div_zero_rows
    mod_zero_rows = {} if mod_zero_rows is None else mod_zero_rows
    return (base_constants, base_rows, base_defaults, div_zero_rows,
            div_zero_default, mod_zero_rows, mod_zero_default)


def ev(formula, model):
    return iref.evaluate(iref.parse_formula(formula), model)


# Hand-derived evaluator cases. Integer arithmetic is exact. div and mod are
# Euclidean: 0 <= r < |n|, so q is the floor of m/n for positive n and the
# ceiling for negative n. By zero, div and mod are total, each reading its
# own interpretation, keyed by the numerator's value. to_real is the same
# value, to_int is the floor, is_int is true exactly on integral values.
HAND_CASES = [
    # Integer arithmetic, exact.
    ("(+ 7 5)", make_model(), 12),
    ("(+ ix iy)", make_model({"ix": 3, "iy": 5}), 8),
    ("(+ ix iy iz)", make_model({"ix": 1, "iy": 2, "iz": 3}), 6),
    ("(- ix)", make_model({"ix": 3}), -3),
    ("(- ix iy)", make_model({"ix": 10, "iy": 3}), 7),
    ("(- ix iy iz)", make_model({"ix": 10, "iy": 3, "iz": 2}), 5),
    ("(* ix iy)", make_model({"ix": 5, "iy": -2}), -10),
    ("(* ix iy iz)", make_model({"ix": 2, "iy": 3, "iz": 4}), 24),
    ("(* 0 ix)", make_model({"ix": 9}), 0),
    # div and mod at every sign combination of 7 and 2.
    ("(div 7 2)", make_model(), 3),
    ("(div -7 2)", make_model(), -4),
    ("(div 7 -2)", make_model(), -3),
    ("(div -7 -2)", make_model(), 4),
    ("(mod 7 2)", make_model(), 1),
    ("(mod -7 2)", make_model(), 1),
    ("(mod 7 -2)", make_model(), 1),
    ("(mod -7 -2)", make_model(), 1),
    # div and mod of exact multiples; the remainder is zero.
    ("(div 8 2)", make_model(), 4),
    ("(div -8 2)", make_model(), -4),
    ("(div 8 -2)", make_model(), -4),
    ("(div -8 -2)", make_model(), 4),
    ("(mod 8 2)", make_model(), 0),
    ("(mod 8 -2)", make_model(), 0),
    ("(mod -8 2)", make_model(), 0),
    # The divisor of one and of -1.
    ("(div ix 1)", make_model({"ix": 5}), 5),
    ("(div ix -1)", make_model({"ix": 5}), -5),
    ("(mod ix 1)", make_model({"ix": 5}), 0),
    ("(mod ix -1)", make_model({"ix": 5}), 0),
    # m = n*q + r with 0 <= r < |n| at a few more pairs.
    ("(div 5 3)", make_model(), 1),
    ("(mod 5 3)", make_model(), 2),
    ("(div -5 3)", make_model(), -2),
    ("(mod -5 3)", make_model(), 1),
    ("(div 5 -3)", make_model(), -1),
    ("(mod 5 -3)", make_model(), 2),
    ("(div -5 -3)", make_model(), 2),
    ("(mod -5 -3)", make_model(), 1),
    # Zero divisors are total, reading their interpretation.
    ("(div ix 0)", make_model({"ix": 5}, div_zero_rows={5: 7}), 7),
    ("(div ix 0)", make_model({"ix": 9}, div_zero_default=-3), -3),
    ("(div ix 0)",
     make_model({"ix": 5}, div_zero_rows={5: 7, 6: -1}), 7),
    ("(mod ix 0)", make_model({"ix": 5}, mod_zero_rows={5: -2}), -2),
    ("(mod ix 0)", make_model({"ix": 9}, mod_zero_default=4), 4),
    # div and mod by zero are separate operators.
    ("(div ix 0)",
     make_model({"ix": 5}, div_zero_rows={5: 7}, mod_zero_rows={5: -2}), 7),
    ("(mod ix 0)",
     make_model({"ix": 5}, div_zero_rows={5: 7}, mod_zero_rows={5: -2}),
     -2),
    # abs.
    ("(abs 3)", make_model(), 3),
    ("(abs -3)", make_model(), 3),
    ("(abs 0)", make_model(), 0),
    ("(abs ix)", make_model({"ix": -5}), 5),
    # to_real is the same value.
    ("(= (to_real ix) 3.0)", make_model({"ix": 3}), True),
    ("(= (to_real ix) 3.0)", make_model({"ix": 4}), False),
    ("(< (to_real ix) 0.0)", make_model({"ix": -1}), True),
    # to_int is the floor, at the negative halves.
    ("(to_int 0.5)", make_model(), 0),
    ("(to_int -0.5)", make_model(), -1),
    ("(to_int 2.5)", make_model(), 2),
    ("(to_int -2.5)", make_model(), -3),
    ("(to_int rx)", make_model({"rx": Fraction(-5, 2)}), -3),
    ("(to_int 5.0)", make_model(), 5),
    # is_int is true exactly on integral values.
    ("(is_int 1.0)", make_model(), True),
    ("(is_int 0.5)", make_model(), False),
    ("(is_int (- 0.5))", make_model(), False),
    ("(is_int (to_real ix))", make_model({"ix": 4}), True),
    ("(is_int rx)", make_model({"rx": Fraction(3, 2)}), False),
    # Comparisons at Int chain left to right.
    ("(< ix iy iz)", make_model({"ix": 0, "iy": 2, "iz": 5}), True),
    ("(< ix iy iz)", make_model({"ix": 2, "iy": 2, "iz": 5}), False),
    ("(<= ix iy iz)", make_model({"ix": 1, "iy": 1, "iz": 2}), True),
    ("(> ix iy iz)", make_model({"ix": 5, "iy": 2, "iz": 1}), True),
    ("(> ix iy iz)", make_model({"ix": 5, "iy": 5, "iz": 1}), False),
    ("(>= ix iy iz)", make_model({"ix": 3, "iy": 3, "iz": 1}), True),
    # A mixed comparison must pass through to_real.
    ("(<= (to_real ix) 0.5)", make_model({"ix": -1}), True),
    ("(> (to_real ix) 0.0)", make_model({"ix": 0}), False),
    # Equality and distinct at Int.
    ("(= ix iy)", make_model({"ix": 2, "iy": 2}), True),
    ("(= ix iy iz)", make_model({"ix": 2, "iy": 2, "iz": 2}), True),
    ("(= ix iy iz)", make_model({"ix": 2, "iy": 2, "iz": 3}), False),
    ("(distinct ix iy iz)", make_model({"ix": 1, "iy": 2, "iz": 3}), True),
    ("(distinct ix iy iz)", make_model({"ix": 2, "iy": 2, "iz": 3}), False),
    # ite at Int and at Boolean.
    ("(ite (is_int rx) ix iz)", make_model({"rx": Fraction(1), "ix": 4,
                                            "iz": 9}), 4),
    ("(ite (is_int rx) ix iz)", make_model({"rx": Fraction(1, 2), "ix": 4,
                                            "iz": 9}), 9),
    ("(ite cb ix iz)", make_model({"cb": True, "ix": 4, "iz": 9}), 4),
    ("(ite cb (is_int 0.5) (is_int 1.0))", make_model({"cb": True}), False),
    # Boolean connectives.
    ("(not cb)", make_model({"cb": False}), True),
    ("(and cb (is_int 0.5))", make_model({"cb": True}), False),
    ("(and cb cb)", make_model({"cb": False}), False),
    ("(or cb (is_int 0.5))", make_model({"cb": False}), False),
    # The function h is looked up by argument value, default otherwise.
    ("(h 5)", make_model(func_rows={"h": {(5,): 7}}), 7),
    ("(h 5)", make_model(func_defaults={"h": 9}), 9),
    ("(h ix)", make_model({"ix": 1}, func_rows={"h": {(1,): 4}}), 4),
    ("(h ix)", make_model({"ix": 4}, func_defaults={"h": 9}), 9),
]


class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 40)
        for formula, model, want in HAND_CASES:
            with self.subTest(formula=formula, want=want):
                self.assertEqual(ev(formula, model), want)

    def test_division_by_zero_is_total_and_consistent(self):
        # Two terms with the same numerator value read the same result.
        model = make_model({"ix": 5, "iy": 5}, div_zero_rows={5: 9})
        self.assertEqual(ev("(div ix 0)", model), 9)
        self.assertEqual(ev("(div iy 0)", model), 9)

    def test_modulus_by_zero_reads_its_own_interpretation(self):
        model = make_model({"ix": 5}, div_zero_rows={5: 7},
                           mod_zero_rows={5: -2})
        self.assertEqual(ev("(div ix 0)", model), 7)
        self.assertEqual(ev("(mod ix 0)", model), -2)

    def test_unknown_operator_is_a_value_error(self):
        term = ("power", [iref.num(2)])
        with self.assertRaises(ValueError):
            iref.evaluate(term, make_model())

    def test_real_division_by_zero_is_outside_the_table(self):
        term = iref.parse_formula("(/ 1.0 0.0)")
        with self.assertRaises(ValueError):
            iref.evaluate(term, make_model())


class EnumerationTests(unittest.TestCase):
    def test_row_counts(self):
        self.assertEqual(len(iref.corpus_rows()), 2000)
        self.assertEqual(len(iref.exhaustive_rows()), 321)
        self.assertEqual(len(iref.boundary_rows()), 16)
        self.assertEqual(len(iref.all_rows()), 2337)

    def test_corpus_stratification(self):
        corpus = iref.corpus_rows()
        self.assertEqual(len(corpus), iref.CORPUS_SIZE)
        kinds = {kind: 0 for kind in iref.KINDS}
        zero = 0
        mixed = 0
        row_hit = 0
        default_hit = 0
        truths = 0
        for row, expected in corpus:
            formula = row.formula
            for kind in iref.kinds_of(formula):
                kinds[kind] += 1
            if row.zero_used:
                zero += 1
            if "toreal" in iref.kinds_of(formula):
                mixed += 1
            model = row.model_for_eval()
            hit = False
            miss = False
            for name in iref.FUNCTIONS:
                for call in iref.function_call_sites(formula, row, name):
                    if call in model[1][name]:
                        hit = True
                    else:
                        miss = True
            if hit:
                row_hit += 1
            if miss:
                default_hit += 1
            if expected:
                truths += 1
        for kind, count in kinds.items():
            self.assertGreaterEqual(count, iref.KIND_TARGET,
                                    f"kind {kind} under-represented")
        self.assertGreaterEqual(zero, iref.ZERO_TARGET)
        self.assertGreaterEqual(mixed, iref.MIXED_TARGET)
        self.assertGreaterEqual(row_hit, iref.KIND_TARGET)
        self.assertGreaterEqual(default_hit, iref.KIND_TARGET)
        self.assertGreaterEqual(truths, 900)
        self.assertLessEqual(truths, 1100)


class FixtureLifecycleTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.fixture = self.tmp / "vectors.tsv"

    def tearDown(self):
        self._tmp.cleanup()

    def data_start(self):
        lines = self.fixture.read_text().splitlines()
        return lines.index("\t".join(iref.COLUMNS)) + 1

    def test_generate_twice_byte_identical(self):
        first = self.tmp / "first.tsv"
        second = self.tmp / "second.tsv"
        iref.generate(first)
        iref.generate(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        iref.generate(self.fixture)
        self.assertEqual(iref.check(self.fixture), [])

    def test_header_records_tool_digest(self):
        iref.generate(self.fixture)
        header, rows = iref.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], iref.tool_sha256())
        self.assertEqual(header["rows"], "2337")
        self.assertEqual(len(rows), 2337)
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_expected(self):
        iref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        fields = lines[start].split("\t")
        fields[2] = "true" if fields[2] == "false" else "false"
        lines[start] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = iref.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("row 0", problems[0])

    def test_check_fails_on_missing_row(self):
        iref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(iref.FixtureError):
            iref.parse_fixture(self.fixture.read_text())

    def test_check_fails_on_missing_column(self):
        iref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        lines[start] = "\t".join(lines[start].split("\t")[:-1])
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(iref.FixtureError):
            iref.parse_fixture(self.fixture.read_text())

    def test_malformed_rows_refused(self):
        iref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        good = lines[start]
        fields = good.split("\t")

        def with_field(index, value):
            bad = fields[:]
            bad[index] = value
            return "\t".join(bad)

        cases = {
            "wrong field count": good + "\textra",
            "bad expected value": with_field(2, "yes"),
            "bad solver status": with_field(3, "maybe"),
        }
        for label, bad in cases.items():
            with self.subTest(label=label):
                mutated = lines[:start] + [bad] + lines[start + 1:]
                self.fixture.write_text("\n".join(mutated) + "\n")
                with self.assertRaises(iref.FixtureError):
                    iref.parse_fixture(self.fixture.read_text())

    def test_check_reports_malformed_formula(self):
        iref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        fields = lines[start].split("\t")
        for label, formula in (("unbalanced", "(= ix 1"),
                               ("unknown atom", "(= zz 1)")):
            with self.subTest(label=label):
                bad = fields[:]
                bad[0] = formula
                self.fixture.write_text(
                    "\n".join(lines[:start] + ["\t".join(bad)]
                              + lines[start + 1:]) + "\n")
                problems = iref.check(self.fixture)
                self.assertTrue(
                    any("malformed" in p for p in problems),
                    f"{label}: {problems}")


def build_row(formula_text, model_text):
    row = iref.Row()
    row.formula = iref.parse_formula(formula_text)
    iref.parse_model(model_text, row)
    return row


class ScriptTests(unittest.TestCase):
    def test_script_declares_signature(self):
        row = build_row(
            "(= ix 1)",
            "V0=1;V1=-1;V2=1.0;V3=false;V4=9;Cix=0;Ciy=1;Ciz=1;Crx=2;"
            "Ccb=3;Dh=4")
        lines = iref.script_for(row).splitlines()
        self.assertEqual(lines[0], "(set-logic ALL)")
        self.assertIn("(declare-const ix Int)", lines)
        self.assertIn("(declare-const iy Int)", lines)
        self.assertIn("(declare-const iz Int)", lines)
        self.assertIn("(declare-const rx Real)", lines)
        self.assertIn("(declare-const cb Bool)", lines)
        self.assertIn("(assert (= ix 1))", lines)
        self.assertIn("(assert (= rx 1.0))", lines)
        self.assertIn("(assert (not cb))", lines)
        self.assertIn("(define-fun h ((x Int)) Int 9)", lines)
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertEqual(lines[-1], "(exit)")

    def test_formula_asserted_and_negated(self):
        row = build_row(
            "(< ix iy)",
            "V0=1;V1=2;V2=0.0;V3=false;Cix=0;Ciy=1;Ciz=0;Crx=2;Ccb=3;Dh=0")
        lines = iref.script_for(row).splitlines()
        self.assertIn("(assert (< ix iy))", lines)
        self.assertIn("(assert (not (< ix iy)))", lines)

    def test_function_rows_become_nested_ite(self):
        row = build_row(
            "(= (h ix) 5)",
            "V0=1;V1=5;V2=9;Cix=0;Ciy=0;Ciz=0;Crx=0;Ccb=0;Fh:0->1;Dh=2")
        lines = iref.script_for(row).splitlines()
        self.assertIn("(define-fun h ((x Int)) Int "
                      "(ite (= x 1) 5 9))", lines)

    def test_zero_divisor_asserted_by_its_interpretation(self):
        row = build_row(
            "(= (div ix 0) 7)",
            "V0=5;V1=7;V2=-1;V3=-1;V4=0;Cix=0;Ciy=1;Ciz=1;Crx=3;Ccb=4;"
            "Dh=2;Zd0->1;Zd*=2;Zm*=2")
        lines = iref.script_for(row).splitlines()
        self.assertIn("(assert (= (div 5 0) 7))", lines)
        self.assertNotIn("(assert (= (mod 5 0)", lines)

    def test_zero_divisor_default_when_unlisted(self):
        row = build_row(
            "(= (mod ix 0) 3)",
            "V0=9;V1=3;V2=0.0;V3=false;V4=1;Cix=0;Ciy=0;Ciz=0;Crx=2;Ccb=3;"
            "Dh=4;Zd*=4;Zm*=1")
        lines = iref.script_for(row).splitlines()
        self.assertIn("(assert (= (mod 9 0) 3))", lines)


if __name__ == "__main__":
    unittest.main()
