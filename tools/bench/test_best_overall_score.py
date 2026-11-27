import importlib.util
import math
from pathlib import Path
import unittest


MODULE = Path(__file__).with_name("best_overall_score.py")
SPEC = importlib.util.spec_from_file_location("best_overall_score", MODULE)
SCORER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SCORER)


def input_for(track, benchmarks, outcomes, names=("A", "B"), limit=1200):
    return {
        "schema": SCORER.SCHEMA,
        "benchmarks": [{"track": track, "division": "D", "logic": "L", **b}
                       for b in benchmarks],
        "entrants": [{"track": track, "division": "D", "solver": name,
                      "competitive": True, "team": name} for name in names],
        "outcomes": [{"track": track, "wall_seconds": 1, "cpu_seconds": 1, **o}
                     for o in outcomes],
        "limits": {track: {"wall_seconds": limit, "cores": 4}},
    }


def division(result, track, view, solver):
    return next(row for row in result["standings"][track][view]["divisions"]
                if row["solver"] == solver)


class BestOverallScoreTest(unittest.TestCase):
    def test_selection_cap_boundaries_and_floor(self):
        expected = {0: 0, 299: 299, 300: 300, 301: 300,
                    599: 300, 600: 300, 601: 300, 602: 301,
                    999: 499, 1000: 500, 1001: 500,
                    1009: 500, 1010: 501, 2019: 601}
        for population, cap in expected.items():
            with self.subTest(population=population):
                self.assertEqual(SCORER.selection_cap(population), cap)
        for population in (-1, 3.5, True):
            with self.subTest(invalid=population):
                with self.assertRaises(ValueError):
                    SCORER.selection_cap(population)

    def test_diagnostic_seams_keep_single_solver_contributions(self):
        data = input_for("SingleQuery", [{"id": "x", "status": "sat"},
                                         {"id": "y", "status": "unknown"},
                                         {"id": "z", "status": "unsat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "wall_seconds": 10},
            {"id": "y", "solver": "A", "answer": "unsat", "wall_seconds": 25},
        ], names=("A",))
        benchmarks, entrants, outcomes = SCORER.validate_input(data)
        removed, truth = SCORER.status_resolution(benchmarks, entrants, outcomes)
        self.assertEqual(removed, set())
        self.assertEqual(truth, {("SingleQuery", "x"): "sat",
                                 ("SingleQuery", "y"): "unsat",
                                 ("SingleQuery", "z"): "unsat"})
        items = [SCORER.view_contribution("SingleQuery", "24", benchmark,
                 outcomes.get((*identity, "A")), truth[identity], 1200)
                 for identity, benchmark in benchmarks.items()]
        self.assertEqual([item["correct"] for item in items], [1, 0, 0])
        self.assertEqual([item["par2_seconds"] for item in items], [10, 2400, 2400])
        self.assertEqual([item["solved"] for item in items], [True, False, False])
        points = SCORER.diagnostic_points(sum(item["correct"] for item in items),
                                         sum(item["errors"] for item in items), len(benchmarks))
        self.assertAlmostEqual(points, math.log10(3) / 9)
        self.assertEqual(SCORER.score(data)["standings"]["SingleQuery"]["24"]["divisions"], [])
        data["outcomes"][0]["wall_seconds"] = -1
        with self.assertRaisesRegex(ValueError, "invalid wall time"):
            SCORER.validate_input(data)

    def test_diagnostic_points_penalty_and_empty_population(self):
        self.assertEqual(SCORER.diagnostic_points(0, 0, 0), 0.0)
        self.assertEqual(SCORER.diagnostic_points(0, 0, 1), 0.0)
        self.assertEqual(SCORER.diagnostic_points(10, 0, 10), 1.0)
        self.assertEqual(SCORER.diagnostic_points(4, 1, 10), -2.0)
        self.assertEqual(SCORER.diagnostic_points(4, 2, 10), -2.0)
        self.assertAlmostEqual(SCORER.diagnostic_points(4, 0, 10), .16)

    def test_square_penalty_and_tie_break(self):
        data = input_for("SingleQuery", [{"id": "x", "status": "sat"},
                                         {"id": "y", "status": "sat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "wall_seconds": 2,
             "cpu_seconds": 2},
            {"id": "x", "solver": "B", "answer": "sat", "wall_seconds": 1,
             "cpu_seconds": 1},
        ])
        result = SCORER.score(data)
        self.assertEqual(result["standings"]["SingleQuery"]["parallel"]["winner"], "B")
        self.assertEqual([row["solver"] for row in
                          result["standings"]["SingleQuery"]["parallel"]["divisions"]],
                         ["B", "A"])
        self.assertAlmostEqual(division(result, "SingleQuery", "parallel", "A")["points"],
                               .25 * math.log10(2))
        data["outcomes"].append({"track": "SingleQuery", "id": "y", "solver": "B",
                                 "answer": "unsat", "wall_seconds": 1, "cpu_seconds": 1})
        result = SCORER.score(data)
        self.assertEqual(division(result, "SingleQuery", "parallel", "B")["errors"], 1)
        self.assertAlmostEqual(division(result, "SingleQuery", "parallel", "B")["points"],
                               -2 * math.log10(2))

    def test_sequential_cpu_and_24_seconds(self):
        data = input_for("SingleQuery", [{"id": "x", "status": "sat"},
                                         {"id": "y", "status": "unsat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "wall_seconds": 10,
             "cpu_seconds": 1300},
            {"id": "x", "solver": "B", "answer": "sat", "wall_seconds": 25,
             "cpu_seconds": 25},
            {"id": "y", "solver": "A", "answer": "unsat", "wall_seconds": 1,
             "cpu_seconds": 1},
            {"id": "y", "solver": "B", "answer": "unsat", "wall_seconds": 1,
             "cpu_seconds": 1},
        ])
        result = SCORER.score(data)
        self.assertEqual(division(result, "SingleQuery", "sequential", "A")["correct"], 1)
        self.assertEqual(division(result, "SingleQuery", "parallel", "A")["correct"], 2)
        self.assertEqual(division(result, "SingleQuery", "24", "B")["correct"], 1)
        self.assertEqual(division(result, "SingleQuery", "sat", "A")["denominator"], 2)
        self.assertEqual(division(result, "SingleQuery", "unsat", "A")["denominator"], 2)

    def test_unknown_status_disagreement_excludes_instance(self):
        data = input_for("SingleQuery", [{"id": "known", "status": "sat"},
                                         {"id": "unknown", "status": "unknown"}], [
            {"id": "known", "solver": "A", "answer": "sat"},
            {"id": "known", "solver": "B", "answer": "sat"},
            {"id": "unknown", "solver": "A", "answer": "sat"},
            {"id": "unknown", "solver": "B", "answer": "unsat"},
        ])
        removed, truth = SCORER.status_resolution(*SCORER.validate_input(data))
        self.assertEqual(removed, {("SingleQuery", "unknown")})
        self.assertEqual(truth, {("SingleQuery", "known"): "sat"})
        result = SCORER.score(data)
        self.assertEqual(result["removed_disagreements"],
                         [{"track": "SingleQuery", "id": "unknown"}])
        self.assertEqual(division(result, "SingleQuery", "parallel", "A")["denominator"], 1)
        data["outcomes"][1]["answer"] = "unsat"
        removed, truth = SCORER.status_resolution(*SCORER.validate_input(data))
        self.assertEqual(removed, set())
        self.assertEqual(truth[("SingleQuery", "unknown")], "sat")
        result = SCORER.score(data)
        self.assertEqual(result["removed_disagreements"], [])
        self.assertEqual(division(result, "SingleQuery", "parallel", "B")["errors"], 2)

    def test_incremental_partial_credit_and_wrong_answer(self):
        data = input_for("Incremental", [{"id": "x", "check_sats": 10}], [
            {"id": "x", "solver": "A", "answer": "Timeout", "nb_answers": 4},
            {"id": "x", "solver": "B", "answer": "IncrementalError", "nb_answers": 7},
        ])
        result = SCORER.score(data)
        self.assertEqual(division(result, "Incremental", "parallel", "A")["correct"], 4)
        self.assertAlmostEqual(division(result, "Incremental", "parallel", "A")["points"], .16)
        self.assertEqual(division(result, "Incremental", "parallel", "B")["correct"], 0)
        self.assertEqual(division(result, "Incremental", "parallel", "B")["errors"], 1)

    def test_model_and_core_validation_classes(self):
        model = input_for("ModelValidation", [{"id": "x", "status": "sat"},
                                              {"id": "y", "status": "sat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "artifact_validation": "malformed"},
            {"id": "y", "solver": "A", "answer": "sat", "artifact_validation": "unvalidated"},
            {"id": "x", "solver": "B", "answer": "sat", "artifact_validation": "invalid"},
        ])
        result = SCORER.score(model)
        self.assertEqual(division(result, "ModelValidation", "parallel", "A")["correct"], 0)
        self.assertEqual(division(result, "ModelValidation", "parallel", "A")["errors"], 0)
        self.assertEqual(division(result, "ModelValidation", "sequential", "B")["errors"], 1)
        core = input_for("UnsatCore", [{"id": "x", "asserts": 10}], [
            {"id": "x", "solver": "A", "answer": "unsat", "nb_answers": 3,
             "artifact_validation": "valid"},
            {"id": "x", "solver": "B", "answer": "unsat", "nb_answers": 2,
             "artifact_validation": "invalid"},
        ])
        result = SCORER.score(core)
        self.assertEqual(division(result, "UnsatCore", "parallel", "A")["correct"], 7)
        self.assertEqual(division(result, "UnsatCore", "sequential", "B")["errors"], 1)
        core["outcomes"][1]["artifact_validation"] = "malformed"
        result = SCORER.score(core)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["errors"], 0)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["correct"], 0)
        core["outcomes"][1]["artifact_validation"] = "valid"
        core["outcomes"][1]["nb_answers"] = 10
        result = SCORER.score(core)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["correct"], 0)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["par2_seconds"], 1)
        core["outcomes"][1]["answer"] = "UnsatCoreNotValidated"
        core["outcomes"][1].pop("artifact_validation")
        result = SCORER.score(core)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["errors"], 1)
        core["outcomes"][1]["artifact_validation"] = "unvalidated"
        result = SCORER.score(core)
        self.assertEqual(division(result, "UnsatCore", "parallel", "B")["errors"], 0)

    def test_parallel_and_derived_eligibility(self):
        data = input_for("Parallel", [{"id": "x", "status": "sat"},
                                      {"id": "y", "status": "sat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "wall_seconds": 400},
            {"id": "x", "solver": "B", "answer": "sat", "wall_seconds": 1},
            {"id": "x", "solver": "A-base", "answer": "sat", "wall_seconds": 500},
        ], names=("A", "B", "A-base"))
        data["entrants"][0]["base_solver"] = "A-base"
        data["entrants"][2]["competitive"] = False
        result = SCORER.score(data)
        self.assertFalse(division(result, "Parallel", "parallel", "A")["eligible"])
        data["outcomes"][0]["wall_seconds"] = 1
        result = SCORER.score(data)
        self.assertTrue(division(result, "Parallel", "parallel", "A")["eligible"])
        self.assertFalse(division(result, "Parallel", "parallel", "A-base")["eligible"])

    def test_published_24_view_requires_two_visible_entrants(self):
        data = input_for("Parallel", [{"id": "x", "status": "sat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "wall_seconds": 10},
            {"id": "x", "solver": "B", "answer": "sat", "wall_seconds": 20},
            {"id": "x", "solver": "C", "answer": "sat", "wall_seconds": 25},
        ], names=("A", "B", "C"))
        result = SCORER.score(data)
        self.assertEqual([row["solver"] for row in
                          result["standings"]["Parallel"]["24"]["divisions"]],
                         ["A", "B"])
        data["outcomes"][1]["wall_seconds"] = 25
        result = SCORER.score(data)
        self.assertEqual(result["standings"]["Parallel"]["24"]["divisions"], [])

    def test_splice_risk_requires_explicit_probability(self):
        data = input_for("SingleQuery", [{"id": "x", "status": "sat"},
                                         {"id": "y", "status": "sat"}], [
            {"id": "x", "solver": "A", "answer": "sat", "source": "splice"},
            {"id": "x", "solver": "B", "answer": "sat"},
        ])
        result = SCORER.score(data)
        self.assertIsNone(division(result, "SingleQuery", "parallel", "A")["risk_adjusted_points"])
        data["outcomes"][0]["error_probability"] = .1
        result = SCORER.score(data)
        row = division(result, "SingleQuery", "parallel", "A")
        expected = .9 * .25 * math.log10(2) + .1 * -2 * math.log10(2)
        self.assertAlmostEqual(row["risk_adjusted_points"], expected)


if __name__ == "__main__":
    unittest.main()
