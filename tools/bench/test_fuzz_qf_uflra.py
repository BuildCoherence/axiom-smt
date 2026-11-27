import hashlib
import json
from fractions import Fraction
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import fuzz_harness as harness
import fuzz_qf_uflra as uflra


HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures/fuzz/qf_uflra"


def solver_spec(solver_id):
    definition = {"binary_sha256": hashlib.sha256(solver_id.encode()).hexdigest(),
                  "arguments": ["{input}"], "source": "unit test"}
    return harness.SolverSpec.create(solver_id, "reference", f"/fake/{solver_id}", definition)


class FakeRunner:
    def __init__(self, answers=None, statuses=None, query_answers=None):
        self.answers = answers or {"cvc5": "sat", "z3": "sat"}
        self.statuses = statuses or {}
        self.query_answers = query_answers or {}
        self.calls = []

    def __call__(self, specification, case):
        self.calls.append((specification.solver_id, case.query))
        status = self.statuses.get(specification.solver_id, "completed")
        logical = self.query_answers.get(
            (specification.solver_id, harness.sha256_bytes(case.query)),
            self.answers[specification.solver_id],
        )
        if status != "completed":
            logical = None
        return harness.OutcomeRecord.fake(
            specification,
            status=status,
            logical=logical,
            stdout=(logical + "\n").encode() if logical else b"invalid\n",
            returncode=0 if status == "completed" else 2,
        )


class QfUflraTests(unittest.TestCase):
    def setUp(self):
        self.cvc5 = solver_spec("cvc5")
        self.z3 = solver_spec("z3")
        self.references = (self.cvc5, self.z3)
        self.oracle = harness.StrictOracle({"cvc5": self.cvc5, "z3": self.z3})
        self.plan = harness.PlannedCase(uflra.LOGIC, uflra.GENERATOR, 1, 0, "mixed")

    def test_cli_forwards_the_declared_reference_fleet(self):
        declared = Path("/declared/reference-fleet.json")
        with mock.patch.object(uflra, "qualified_reference_specs",
                               side_effect=RuntimeError("selected declared fleet")) as loader:
            with self.assertRaisesRegex(RuntimeError, "selected declared fleet"):
                uflra.main(["--cases", "1", "--cvc5", "/declared/cvc5",
                            "--z3", "/declared/z3", "--reference-fleet", str(declared)])
        loader.assert_called_once_with(
            {"cvc5": "/declared/cvc5", "z3": "/declared/z3"}, fleet_path=declared)

    def test_exact_rational_renderer_uses_canonical_generator_spelling(self):
        examples = {
            Fraction(0): "0",
            Fraction(3): "3",
            Fraction(-3): "(- 3)",
            Fraction(1, 2): "(/ 1 2)",
            Fraction(-1, 2): "(/ (- 1) 2)",
        }
        for value, expected in examples.items():
            with self.subTest(value=value):
                self.assertEqual(uflra.render_rational(value), expected)
        self.assertEqual(uflra.render_rational(Fraction(-3, 2), 2), "(/ (- 6) 4)")
        for factor in (0, Fraction(3, 2), 2.0, True):
            with self.subTest(factor=factor), self.assertRaisesRegex(ValueError, "positive integer"):
                uflra.render_rational(Fraction(1, 2), factor)

    def test_generator_is_deterministic_typed_linear_real_plus_uf(self):
        seen_kinds = set()
        for profile in uflra.PROFILES:
            for index in range(12):
                plan = harness.PlannedCase(uflra.LOGIC, uflra.GENERATOR, 19, index, profile)
                problem = uflra.generate_problem(plan)
                query = problem.render()
                self.assertEqual(query, uflra.generate_problem(plan).render())
                self.assertTrue(query.startswith(b"(set-logic QF_UFLRA)\n"))
                self.assertEqual(query.count(b"(check-sat)"), 1)
                self.assertIn(b"(declare-sort U 0)", query)
                self.assertIn(b"(declare-fun value (U) Real)", query)
                self.assertIn(b"(declare-fun score (U Real) Real)", query)
                self.assertNotRegex(query.decode(), r"\b(forall|exists|Int|to_real)\b")
                self.assertNotRegex(query.decode(), r"\d+\.\d+")
                seen_kinds.add(uflra.planted_kind(plan))

                def check(term):
                    self.assertIn(term.operator,
                                  ("symbol", "rational", "application", "sum", "scale"))
                    if term.operator == "scale":
                        self.assertIsInstance(term.value, Fraction)
                        self.assertEqual(term.arguments[0].sort, uflra.REAL)
                    for argument in term.arguments:
                        check(argument)

                for assertion in problem.assertions:
                    check(assertion.left)
                    check(assertion.right)
        self.assertEqual(seen_kinds, {"sat", "bound-unsat", "congruence-unsat"})

    def test_fixed_seed_fixtures_bind_exact_bytes_identity_and_reference_results(self):
        # Retained fixture receipts bind to the historical competition fleet.
        qualified = harness.qualified_reference_specs(
            {"cvc5": "/fleet/cvc5", "z3": "/fleet/z3"},
            fleet_path=HERE / "fixtures/reference-fleet-2026.json")
        identities = {
            name: {"binary_sha256": specification.binary_sha256,
                   "config_sha256": specification.config_sha256}
            for name, specification in qualified.items()
        }
        fixtures = (("seed-0001.expected.json", 0, "sat"),
                    ("seed-0001-index-0001.expected.json", 1, "unsat"))
        for fixture, index, logical in fixtures:
            with self.subTest(fixture=fixture):
                expected = json.loads((FIXTURES / fixture).read_text())
                plan = harness.PlannedCase(
                    uflra.LOGIC, uflra.GENERATOR, 1, index, "mixed")
                problem = uflra.generate_problem(plan)
                base = uflra.generate_case(plan)
                self.assertEqual(expected["schema"], "axiom-fuzz-qf-uflra-fixture-v1")
                self.assertEqual(expected["generator"], uflra.GENERATOR.record())
                self.assertEqual(expected["logic"], uflra.LOGIC)
                self.assertEqual(expected["expected"], logical)
                self.assertEqual((expected["seed"], expected["index"], expected["profile"]),
                                 (plan.seed, plan.index, plan.profile))
                self.assertEqual(expected["reference_identities"], identities)
                self.assertEqual(base.query, (FIXTURES / expected["base"]["path"]).read_bytes())
                self.assertEqual(base.query_sha256, expected["base"]["sha256"])
                for result in expected["base"]["references"].values():
                    self.assertEqual((result["status"], result["logical"]),
                                     ("completed", logical))

                by_name = {case.metamorph.name: case
                           for case in uflra.metamorphic_cases(base, problem)}
                self.assertEqual(set(by_name),
                                 {item["name"] for item in expected["metamorphs"]})
                for item in expected["metamorphs"]:
                    case = by_name[item["name"]]
                    self.assertEqual(case.metamorph.version, item["version"])
                    self.assertEqual(case.metamorph.relation, item["relation"])
                    self.assertEqual(case.metamorph.record()["parameters"]["side_condition"],
                                     item["side_condition"])
                    self.assertEqual(case.derived_query,
                                     (FIXTURES / item["path"]).read_bytes())
                    self.assertEqual(case.derived_sha256, item["sha256"])
                    outcomes = item.get("references", expected.get("transformed_references"))
                    self.assertEqual(
                        outcomes,
                        {"cvc5": {"status": "completed", "logical": logical},
                         "z3": {"status": "completed", "logical": logical}},
                    )
                self.assertEqual(
                    expected["axiom"],
                    {"status": "not_run", "reason": "unsupported_by_scope"},
                )

    def test_metamorph_side_conditions_reject_inapplicable_inputs(self):
        problem = uflra.generate_problem(self.plan)
        names = [declaration.name for declaration in problem.declarations]
        missing = {name: f"r_{name}" for name in names[1:]}
        with self.assertRaisesRegex(ValueError, "cover every"):
            problem.rename_symbols(missing)
        duplicate = {name: "same" for name in names}
        with self.assertRaisesRegex(ValueError, "unique"):
            problem.rename_symbols(duplicate)
        reserved = {name: f"r_{name}" for name in names}
        reserved[names[0]] = "assert"
        with self.assertRaisesRegex(ValueError, "target"):
            problem.rename_symbols(reserved)
        with self.assertRaisesRegex(ValueError, "permutation"):
            problem.permute_assertions(tuple(range(len(problem.assertions) - 1)))
        with self.assertRaisesRegex(ValueError, "not a comparison"):
            problem.dual_comparison(0)

        integer_only = uflra.Problem(
            (uflra.Declaration("x", (), uflra.REAL),),
            (uflra.Assertion("=", uflra.Term.symbol("x", uflra.REAL),
                             uflra.Term.rational(0)),),
        )
        with self.assertRaisesRegex(ValueError, "no Real sum"):
            integer_only.insert_additive_zero()
        with self.assertRaisesRegex(ValueError, "no nonintegral rational"):
            integer_only.respell_rational(2)
        for factor in (0, Fraction(3, 2), 2.0, True):
            with self.subTest(factor=factor), self.assertRaisesRegex(ValueError, "positive integer"):
                problem.respell_rational(factor)

    def test_reference_only_evaluation_never_launches_a_candidate(self):
        for index, logical in ((0, "sat"), (1, "unsat"), (2, "unsat")):
            with self.subTest(index=index, logical=logical):
                plan = harness.PlannedCase(
                    uflra.LOGIC, uflra.GENERATOR, 1, index, "mixed")
                runner = FakeRunner(answers={"cvc5": logical, "z3": logical})
                bundle = uflra.evaluate_plan(plan, runner, self.references, self.oracle)
                self.assertTrue(bundle.clean)
                self.assertEqual(bundle.base_evaluation.expected, logical)
                self.assertTrue(all(evaluation.expected == logical
                                    for evaluation in bundle.metamorph_evaluations))
                self.assertEqual(len(runner.calls), 2 * (1 + len(uflra.METAMORPHS)))
                self.assertEqual({solver_id for solver_id, _ in runner.calls},
                                 {"cvc5", "z3"})
                self.assertEqual(
                    bundle.record()["axiom"],
                    {"status": "not_run", "reason": "unsupported_by_scope"},
                )

    def test_reference_failures_and_metamorphic_splits_fail_validation(self):
        cases = [
            (FakeRunner(answers={"cvc5": "sat", "z3": "unsat"}),
             "base_reference_split"),
            (FakeRunner(answers={"cvc5": "unknown", "z3": "sat"}),
             "base_reference_inconclusive"),
            (FakeRunner(statuses={"z3": "malformed"}), "base_reference_error"),
        ]
        for runner, classification in cases:
            with self.subTest(classification=classification):
                bundle = uflra.evaluate_plan(self.plan, runner, self.references, self.oracle)
                self.assertEqual(bundle.classification, classification)

        problem = uflra.generate_problem(self.plan)
        base = uflra.generate_case(self.plan)
        metamorphs = uflra.metamorphic_cases(base, problem)
        dual = next(case for case in metamorphs if case.metamorph.name == "comparison-dual")
        query_answers = {(solver, dual.derived_sha256): "unsat"
                         for solver in ("cvc5", "z3")}
        bundle = uflra.evaluate_plan(
            self.plan, FakeRunner(query_answers=query_answers), self.references, self.oracle)
        self.assertEqual(bundle.classification,
                         "comparison-dual_reference_metamorphic_split")

    def test_bounded_validation_reports_agreements_and_retains_explicit_non_run(self):
        plans = [harness.PlannedCase(uflra.LOGIC, uflra.GENERATOR, 4, index, "sat")
                 for index in range(3)]
        runner = FakeRunner()
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "cases.jsonl"
            summary = uflra.validate(plans, runner=runner, references=self.references,
                                     oracle=self.oracle, jobs=2, output=output, audit_every=2)
            rows = [json.loads(line) for line in output.read_text().splitlines()]
        self.assertTrue(summary.success)
        self.assertEqual((summary.cases, summary.base_agreements,
                          summary.metamorphic_agreements, summary.failures),
                         (3, 3, 3 * len(uflra.METAMORPHS), 0))
        self.assertEqual(summary.classifications, {"clean": 3})
        self.assertEqual(len(rows), 3)
        self.assertTrue(all(row["axiom"] ==
                            {"status": "not_run", "reason": "unsupported_by_scope"}
                            for row in rows))
        self.assertTrue(all(solver_id in ("cvc5", "z3")
                            for solver_id, _ in runner.calls))


if __name__ == "__main__":
    unittest.main()
