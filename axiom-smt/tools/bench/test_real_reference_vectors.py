import importlib.util
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

MODULE = Path(__file__).with_name("real_reference_vectors.py")
spec = importlib.util.spec_from_file_location("real_reference_vectors", MODULE)
rref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rref)


def make_model(constants=None, func_rows=None, func_defaults=None,
               zero_rows=None, zero_default=Fraction(0)):
    """A five-tuple model for evaluate(): (constants, func_rows,
    func_defaults, zero_rows, zero_default). Unnamed symbols keep values that
    let every kind be evaluated without a lookup failure."""
    base_constants = {"cx": Fraction(0), "cy": Fraction(0),
                      "cz": Fraction(0), "cb": False, "cg": "U0"}
    if constants:
        base_constants.update(constants)
    base_rows = {"f": {}, "g": {}}
    if func_rows:
        base_rows.update(func_rows)
    base_defaults = {"f": Fraction(0), "g": "U0"}
    if func_defaults:
        base_defaults.update(func_defaults)
    zero_rows = {} if zero_rows is None else zero_rows
    return (base_constants, base_rows, base_defaults, zero_rows,
            zero_default)


def ev(formula, model):
    return rref.evaluate(rref.parse_formula(formula), model)


# Hand-derived evaluator cases. Real arithmetic is exact: numerals and decimals
# collapse to the same rational, division by zero reads the model's
# interpretation, comparisons chain, distinct is pairwise by value, functions
# are looked up by argument value. Implication is right-associative: a => (b =>
# c) is false only when a and b are true and c is false.
HAND_CASES = [
    # Real arithmetic, exact.
    ("(+ cx cy)", make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 3)}),
     Fraction(5, 6)),
    ("(* cx cy)", make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 3)}),
     Fraction(1, 6)),
    ("(- cx cy)", make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 3)}),
     Fraction(1, 6)),
    ("(- cx cy cz)", make_model({"cx": 3, "cy": 1, "cz": 1}), Fraction(1)),
    ("(- cx)", make_model({"cx": Fraction(1, 2)}), Fraction(-1, 2)),
    ("(- (- cx))", make_model({"cx": Fraction(1, 2)}), Fraction(1, 2)),
    ("(/ cx cy)", make_model({"cx": 1, "cy": 3}), Fraction(1, 3)),
    # Division by zero reads the interpretation, keyed by numerator value.
    ("(/ cx 0)", make_model({"cx": 5}, zero_rows={5: Fraction(7)}),
     Fraction(7)),
    ("(/ cx 0)", make_model({"cx": 9}, zero_default=Fraction(-3)),
     Fraction(-3)),
    ("(/ cx 0)", make_model({"cx": 0}, zero_rows={Fraction(0): Fraction(2)}),
     Fraction(2)),
    # Equality is by rational value, not representation.
    ("(= cx (/ 2 4))", make_model({"cx": Fraction(1, 2)}), True),
    ("(= cx 0.5)", make_model({"cx": Fraction(1, 2)}), True),
    ("(= (/ 1 3) (/ 2 6))", make_model(), True),
    ("(= cx cy)", make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 2)}),
     True),
    # Chained comparisons: every adjacent pair.
    ("(< cx cy cz)", make_model({"cx": 0, "cy": Fraction(1, 2), "cz": 1}),
     True),
    ("(< cx cy cz)", make_model({"cx": 0, "cy": 0, "cz": 1}), False),
    ("(< cx cy cz)",
     make_model({"cx": 0, "cy": Fraction(1, 2), "cz": Fraction(1, 2)}),
     False),
    ("(<= cx cy cz)", make_model({"cx": 1, "cy": 1, "cz": 2}), True),
    ("(> cx cy cz)", make_model({"cx": 2, "cy": 1, "cz": 0}), True),
    ("(> cx cy cz)",
     make_model({"cx": 2, "cy": 2, "cz": 0}),
     False),
    ("(>= cx cy cz)", make_model({"cx": 3, "cy": 3, "cz": 1}), True),
    # n-ary equality at one sort.
    ("(= cx cy cz)", make_model({"cx": Fraction(1, 3),
                                 "cy": Fraction(1, 3),
                                 "cz": Fraction(1, 3)}),
     True),
    ("(= cx cy cz)", make_model({"cx": 0, "cy": 0, "cz": 1}), False),
    # distinct is pairwise over values; 1/2 and 0.5 are one value.
    ("(distinct cx cy cz)",
     make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 2), "cz": 1}),
     False),
    ("(distinct cx cy cz)", make_model({"cx": 0,
                                        "cy": Fraction(1, 2),
                                        "cz": 1}),
     True),
    # ite at every sort it is asked.
    ("(ite (< cx cy) cx cy)", make_model({"cx": 1, "cy": 2}), Fraction(1)),
    ("(ite (< cx cy) cx cy)", make_model({"cx": 2, "cy": 1}), Fraction(1)),
    ("(ite cb cx cy)", make_model({"cb": True, "cx": 7, "cy": 9}),
     Fraction(7)),
    ("(ite cb a b)", make_model({"cb": True}), "U0"),
    # Boolean connectives.
    ("(not cb)", make_model({"cb": False}), True),
    ("(and cb (not cb))", make_model({"cb": True}), False),
    ("(and cb (not cb))", make_model({"cb": False}), False),
    ("(or cb (not cb))", make_model({"cb": False}), True),
    ("(xor cb cb cb)", make_model({"cb": True}), True),
    ("(xor cb cb cb)", make_model({"cb": False}), False),
    # Implication is right-associative; true => false is false.
    ("(=> true false)", make_model(), False),
    ("(=> true false true)", make_model(), True),
    ("(=> cb (not cb))", make_model({"cb": True}), False),
    ("(=> cb (not cb))", make_model({"cb": False}), True),
    # Functions are looked up by argument value, default otherwise.
    ("(f cx cy)",
     make_model({"cx": Fraction(1, 2), "cy": Fraction(1, 3)},
                func_rows={"f": {(Fraction(1, 2), Fraction(1, 3)):
                                 Fraction(7)}}),
     Fraction(7)),
    ("(f cx cy)",
     make_model({"cx": 3, "cy": 3}, func_defaults={"f": Fraction(9)}),
     Fraction(9)),
    # Two different terms with one value read one row.
    ("(f cx cy)", make_model({"cx": 1, "cy": 1},
                             func_rows={"f": {(1, 1): Fraction(4)}}),
     Fraction(4)),
    # Nested application, looked up by value.
    ("(g (f cx cy))",
     make_model({"cx": 2, "cy": 2},
                func_rows={"f": {(2, 2): Fraction(5)},
                           "g": {(Fraction(5),): "U1"}},
                func_defaults={"f": Fraction(0), "g": "U0"}),
     "U1"),
    # Declared-sort equality by value.
    ("(= cg a)", make_model({"cg": "U0"}), True),
    ("(= cg a)", make_model({"cg": "U1"}), False),
    ("(distinct cg a b)", make_model({"cg": "U0"}), False),
]


class EvaluatorTests(unittest.TestCase):
    def test_handwritten_cases(self):
        self.assertGreaterEqual(len(HAND_CASES), 40)
        for formula, model, want in HAND_CASES:
            with self.subTest(formula=formula, want=want):
                self.assertEqual(ev(formula, model), want)

    def test_division_by_zero_is_total_and_consistent(self):
        # Two terms with the same numerator value read the same result.
        row = {Fraction(1, 2): Fraction(9)}
        model = make_model({"cx": Fraction(1, 2), "cy": Fraction(2, 4)},
                           zero_rows=row)
        self.assertEqual(ev("(/ cx 0)", model), Fraction(9))
        self.assertEqual(ev("(/ cy 0)", model), Fraction(9))

    def test_unknown_operator_is_a_value_error(self):
        term = ("bvneg", [rref.const("cx")])
        with self.assertRaises(ValueError):
            rref.evaluate(term, make_model())


class EnumerationTests(unittest.TestCase):
    def test_row_counts(self):
        self.assertEqual(len(rref.corpus_rows()), 2000)
        self.assertEqual(len(rref.exhaustive_rows()), 1826)
        self.assertEqual(len(rref.boundary_rows()), 8)
        self.assertEqual(len(rref.all_rows()), 3834)

    def test_corpus_stratification(self):
        corpus = rref.corpus_rows()
        self.assertEqual(len(corpus), rref.CORPUS_SIZE)
        kinds = {kind: 0 for kind in rref.KINDS}
        zero = 0
        row_hit = 0
        default_hit = 0
        truths = 0
        for row, expected in corpus:
            formula = row.formula
            for kind in rref.kinds_of(formula):
                kinds[kind] += 1
            if row.zero_used:
                zero += 1
            model = row.model_for_eval()
            hit = False
            miss = False
            for name in rref.FUNCTIONS:
                for call in rref.function_call_sites(formula, row, name):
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
            self.assertGreaterEqual(count, rref.KIND_TARGET,
                                    f"kind {kind} under-represented")
        self.assertGreaterEqual(zero, rref.ZERO_TARGET)
        self.assertGreaterEqual(row_hit, rref.KIND_TARGET)
        self.assertGreaterEqual(default_hit, rref.KIND_TARGET)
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
        return lines.index("\t".join(rref.COLUMNS)) + 1

    def test_generate_twice_byte_identical(self):
        first = self.tmp / "first.tsv"
        second = self.tmp / "second.tsv"
        rref.generate(first)
        rref.generate(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())

    def test_check_passes_on_generated(self):
        rref.generate(self.fixture)
        self.assertEqual(rref.check(self.fixture), [])

    def test_header_records_tool_digest(self):
        rref.generate(self.fixture)
        header, rows = rref.parse_fixture(self.fixture.read_text())
        self.assertEqual(header["tool_sha256"], rref.tool_sha256())
        self.assertEqual(header["rows"], "3834")
        self.assertEqual(len(rows), 3834)
        for value in header.values():
            self.assertNotIn(str(self.tmp), value)

    def test_check_fails_on_changed_expected(self):
        rref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        fields = lines[start].split("\t")
        fields[2] = "true" if fields[2] == "false" else "false"
        lines[start] = "\t".join(fields)
        self.fixture.write_text("\n".join(lines) + "\n")
        problems = rref.check(self.fixture)
        self.assertEqual(len(problems), 1)
        self.assertIn("row 0", problems[0])

    def test_check_fails_on_missing_row(self):
        rref.generate(self.fixture)
        lines = self.fixture.read_text().splitlines()
        self.fixture.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaises(rref.FixtureError):
            rref.parse_fixture(self.fixture.read_text())

    def test_check_fails_on_missing_column(self):
        rref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        lines[start] = "\t".join(lines[start].split("\t")[:-1])
        self.fixture.write_text("\n".join(lines) + "\n")
        with self.assertRaises(rref.FixtureError):
            rref.parse_fixture(self.fixture.read_text())

    def test_malformed_rows_refused(self):
        rref.generate(self.fixture)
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
                with self.assertRaises(rref.FixtureError):
                    rref.parse_fixture(self.fixture.read_text())

    def test_check_reports_malformed_formula(self):
        rref.generate(self.fixture)
        start = self.data_start()
        lines = self.fixture.read_text().splitlines()
        fields = lines[start].split("\t")
        for label, formula in (("unbalanced", "(= cx 1"),
                               ("unknown atom", "(= zz 1)")):
            with self.subTest(label=label):
                bad = fields[:]
                bad[0] = formula
                self.fixture.write_text(
                    "\n".join(lines[:start] + ["\t".join(bad)]
                              + lines[start + 1:]) + "\n")
                problems = rref.check(self.fixture)
                self.assertTrue(
                    any("malformed" in p for p in problems),
                    f"{label}: {problems}")


def build_row(formula_text, model_text):
    row = rref.Row()
    row.formula = rref.parse_formula(formula_text)
    rref.parse_model(model_text, row)
    return row


class ScriptTests(unittest.TestCase):
    def test_script_declares_signature_and_members(self):
        row = build_row(
            "(= cx 1)",
            "V0=1;V1=false;V2=U0;V3=U1;Ccx=0;Ccy=0;Ccz=0;Ccb=1;Ccg=2;"
            "Ca=2;Cb=3;Df=0;Dg=2")
        lines = rref.script_for(row).splitlines()
        self.assertEqual(lines[0], "(set-logic ALL)")
        self.assertIn("(declare-sort U 0)", lines)
        self.assertIn("(declare-const a U)", lines)
        self.assertIn("(declare-const b U)", lines)
        self.assertIn("(assert (distinct a b))", lines)
        self.assertIn("(declare-const cx Real)", lines)
        self.assertIn("(declare-const cb Bool)", lines)
        self.assertIn("(assert (= cx 1.0))", lines)
        self.assertIn("(assert (not cb))", lines)
        self.assertIn("(assert (= cg a))", lines)
        self.assertIn(
            "(define-fun f ((x Real) (y Real)) Real 1.0)", lines)
        self.assertIn("(define-fun g ((x Real)) U a)", lines)
        self.assertEqual(lines.count("(push 1)"), 2)
        self.assertEqual(lines.count("(pop 1)"), 2)
        self.assertEqual(lines.count("(check-sat)"), 2)
        self.assertEqual(lines[-1], "(exit)")

    def test_formula_asserted_and_negated(self):
        row = build_row(
            "(< cx cy)",
            "V0=1;V1=2;V2=false;V3=U0;V4=U1;Ccx=0;Ccy=1;Ccz=0;Ccb=2;"
            "Ccg=3;Ca=3;Cb=4;Df=0;Dg=3")
        lines = rref.script_for(row).splitlines()
        self.assertIn("(assert (< cx cy))", lines)
        self.assertIn("(assert (not (< cx cy)))", lines)

    def test_function_rows_become_nested_ite(self):
        row = build_row(
            "(= (f cx cy) 5)",
            "V0=1;V1=2;V2=5;V3=true;V4=U0;V5=U1;Ccx=0;Ccy=1;Ccz=0;Ccb=3;"
            "Ccg=4;Ca=4;Cb=5;Ff:0,1->2;Df=0;Dg=4")
        lines = rref.script_for(row).splitlines()
        self.assertIn(
            "(define-fun f ((x Real) (y Real)) Real "
            "(ite (and (= x 1.0) (= y 2.0)) 5.0 1.0))", lines)

    def test_zero_divisor_asserted_by_its_interpretation(self):
        row = build_row(
            "(= (/ cx 0) 7)",
            "V0=5;V1=7;V2=false;V3=U0;V4=U1;Ccx=0;Ccy=0;Ccz=0;Ccb=2;"
            "Ccg=3;Ca=3;Cb=4;Df=0;Dg=3;Z0->1")
        lines = rref.script_for(row).splitlines()
        self.assertIn("(assert (= (/ 5.0 0.0) 7.0))", lines)

    def test_zero_divisor_default_when_unlisted(self):
        row = build_row(
            "(= (/ cx 0) 3)",
            "V0=9;V1=3;V2=false;V3=U0;V4=U1;Ccx=0;Ccy=0;Ccz=0;Ccb=2;"
            "Ccg=3;Ca=3;Cb=4;Df=0;Dg=3;Z*=1")
        lines = rref.script_for(row).splitlines()
        self.assertIn("(assert (= (/ 9.0 0.0) 3.0))", lines)


if __name__ == "__main__":
    unittest.main()
