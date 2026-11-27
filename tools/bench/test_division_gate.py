"""Evaluator behaviour on fixture receipts; none of these inputs is pilot or division evidence."""

import copy
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate_module  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

SEEDS = gate_module.SEEDS
BEFORE = "2026-10-01T00:00:00+00:00"
AFTER = "2026-10-02T00:00:00+00:00"
ROWS_PER_LOGIC = 200


def declaration(**changes):
    value = {"p": "0.05", "event": gate_module.RISK_EVENT, "method": "per-query-binomial-union",
             "confidence": "0.95", "future_events": 1, "declared_at": BEFORE,
             "population": "fixture QF_Equality rows", "assumptions": ["exchangeable originals"]}
    value.update(changes)
    return value


def seal(gate):
    gate["declaration_sha256"] = hashlib.sha256(selection.canonical_json(gate["declaration"])).hexdigest()
    return gate


def run(identity, seed, answer, stage="sweep", limit=60, **changes):
    value = {"id": identity, "seed": seed, "stage": stage, "limit_seconds": limit, "answer": answer,
             "execution": "complete", "stderr_bytes": 0, "memory_overrun": False, "observed_at": AFTER}
    value.update(changes)
    return value


def clean_gate(track="SingleQuery", division="QF_Equality", logics=("QF_AX", "QF_UF")):
    population, runs = [], []
    for logic in logics:
        for index in range(ROWS_PER_LOGIC):
            identity = f"non-incremental/{logic}/f/{index}.smt2"
            status = "sat" if index % 2 else "unsat"
            population.append({"id": identity, "logic": logic, "status": status, "profile": "fits",
                               "selected": index < 4})
            runs.append(run(identity, SEEDS[0], status, "admission"))
            runs += [run(identity, seed, status) for seed in SEEDS]
            if index < 4:
                runs.append(run(identity, SEEDS[0], status, "selection-1200", 1200))
    unsat = sorted({r["id"] for r in runs if r["stage"] == "sweep" and r["answer"] == "unsat"})
    sat_runs = [r for r in runs if r["stage"] == "sweep" and r["answer"] == "sat"]
    strata = [{"name": logic, "population": ROWS_PER_LOGIC,
               "ids": [row["id"] for row in population if row["logic"] == logic][:50]} for logic in logics]
    gate = {
        "schema": gate_module.INPUT_SCHEMA, "origin": "fixture", "track": track, "division": division,
        "declaration": declaration(), "population": population, "runs": runs,
        "soundness": {"eligible_binaries": ["b" * 64]},
        "fuzz": [{"logic": logic, "binary_sha256": "b" * 64, "clean": 10**6, "disagreements": []}
                 for logic in logics],
        "certificates": {"strength": "full", "sat_lrat": True, "audited_ids": unsat, "rejected": []},
        "cross_mode": {
            "cores": [{"id": unsat[0], "producer": "candidate", "resolve": {"cvc5": "unsat", "z3": "unsat"}}],
            "sat_certifier": [{"id": r["id"], "seed": r["seed"], "verdict": "pass"} for r in sat_runs],
            "models": [{"id": r["id"], "seed": r["seed"], "state": "valid"} for r in sat_runs],
            "incremental": [{"id": "x", "check": 0, "incremental": "sat", "scratch": "sat"}],
        },
        "forecast": {"population": len(population), "strata": strata},
    }
    return seal(gate)


def statuses(report):
    return {name: condition["status"] for name, condition in report["conditions"].items()}


class GateTest(unittest.TestCase):
    def evaluate(self, gate):
        return gate_module.evaluate(gate)

    def assert_only(self, report, name, status):
        expected = dict.fromkeys(gate_module.CONDITIONS, gate_module.PASS)
        expected[name] = status
        self.assertEqual(statuses(report), expected)
        self.assertFalse(report["division_entered"])

    def test_clean_fixture_passes_every_condition_but_never_enters(self):
        report = self.evaluate(clean_gate())
        self.assertEqual(set(statuses(report).values()), {gate_module.PASS})
        self.assertFalse(report["division_entered"])
        retained = clean_gate()
        retained["origin"] = "retained-run"
        self.assertTrue(self.evaluate(retained)["division_entered"])

    def test_wrong_answer_blocks_known_status_condition(self):
        gate = clean_gate()
        victim = next(r for r in gate["runs"] if r["stage"] == "sweep" and r["seed"] == SEEDS[1]
                      and r["answer"] == "unsat")
        victim["answer"] = "sat"
        report = self.evaluate(gate)
        sweep = report["conditions"]["known_status_sweep"]
        self.assertEqual(sweep["status"], gate_module.FAIL)
        self.assertEqual(sweep["evidence_ids"], [f"{victim['id']}@{SEEDS[1]}"])
        self.assertFalse(report["division_entered"])

    def test_wrong_answer_on_an_original_run_fails_the_sweep(self):
        gate = clean_gate()
        row = gate["population"][0]
        flipped = "sat" if row["status"] == "unsat" else "unsat"
        gate["runs"].append(run(row["id"], "original", row["status"]))
        self.assertEqual(statuses(self.evaluate(gate))["known_status_sweep"], gate_module.PASS)
        gate["runs"][-1]["answer"] = flipped
        sweep = self.evaluate(gate)["conditions"]["known_status_sweep"]
        self.assertEqual(sweep["status"], gate_module.FAIL)
        self.assertIn(f"{row['id']}@original", sweep["evidence_ids"])

    def test_missing_row_keeps_denominator_and_gate_incomplete(self):
        gate = clean_gate()
        clean = self.evaluate(copy.deepcopy(gate))["conditions"]["known_status_sweep"]
        target = gate["forecast"]["strata"][1]["ids"][0]
        gate["runs"] = [r for r in gate["runs"] if not (r["id"] == target and r["stage"] == "sweep"
                                                        and r["seed"] == SEEDS[0])]
        report = self.evaluate(gate)
        sweep = report["conditions"]["known_status_sweep"]
        self.assertEqual(sweep["status"], gate_module.INCOMPLETE)
        self.assertEqual((sweep["required"], sweep["scheduled"]), (clean["required"], clean["scheduled"]))
        self.assertEqual(sweep["finished"], clean["finished"] - 1)
        stratum = report["expected_value"]["strata"][1]
        self.assertEqual((stratum["sample"], stratum["outcomes"]["missing"]), (50, 1))
        self.assertEqual(report["expected_value"]["s"], "99/100")

    def test_malformed_and_unsatisfying_models_fail_cross_mode(self):
        for state, label in (("malformed", "malformed model"), ("invalid", "unsatisfying model")):
            with self.subTest(state=state):
                gate = clean_gate("ModelValidation", "QF_Equality", ("QF_UF",))
                gate["cross_mode"]["models"][3]["state"] = state
                report = self.evaluate(gate)
                self.assert_only(report, "cross_mode", gate_module.FAIL)
                self.assertTrue(any(label in reason for reason in report["conditions"]["cross_mode"]["reasons"]))

    def test_satisfiable_core_fails_and_reference_cores_do_not_count(self):
        gate = clean_gate()
        gate["cross_mode"]["cores"][0]["resolve"]["z3"] = "sat"
        self.assert_only(self.evaluate(gate), "cross_mode", gate_module.FAIL)
        gate = clean_gate()
        gate["cross_mode"]["cores"][0]["producer"] = "reference"
        report = self.evaluate(gate)
        self.assert_only(report, "cross_mode", gate_module.INCOMPLETE)
        self.assertIn("no candidate-generated core sample", report["conditions"]["cross_mode"]["reasons"])

    def test_model_validation_reports_are_imported_by_hash_and_schema(self):
        with tempfile.TemporaryDirectory() as scratch:
            gate = clean_gate("ModelValidation", "QF_Equality", ("QF_UF",))
            target = gate["cross_mode"]["models"][0]
            path = Path(scratch) / "model-validation.json"
            path.write_text(json.dumps({"schema": gate_module.MODEL_SCHEMA, "state": "invalid"}))
            gate["cross_mode"]["models"][0] = {"path": str(path), "id": target["id"], "seed": target["seed"],
                                               "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            report = self.evaluate(gate)
            self.assert_only(report, "cross_mode", gate_module.FAIL)
            self.assertIn("1 unsatisfying models", report["conditions"]["cross_mode"]["reasons"])
            path.write_text(json.dumps({"schema": "other", "state": "valid"}))
            gate["cross_mode"]["models"][0]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            report = self.evaluate(gate)
            self.assert_only(report, "cross_mode", gate_module.FAIL)
            self.assertIn("schema differs", report["conditions"]["cross_mode"]["reasons"][0])

    def test_dolmen_models_stand_for_sat_answers_outside_model_validation(self):
        gate = clean_gate()
        del gate["cross_mode"]["sat_certifier"]
        self.assertEqual(statuses(self.evaluate(gate))["cross_mode"], gate_module.PASS)
        gate["cross_mode"]["models"][0]["state"] = "malformed"
        self.assert_only(self.evaluate(gate), "cross_mode", gate_module.FAIL)
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch) / "model-validation.json"
            path.write_text(json.dumps({"schema": gate_module.MODEL_SCHEMA, "state": "unknown",
                                        "precheck": {"reason": "malformed model: unexpected definitions"}}))
            reference = {"path": str(path), "id": "x", "seed": 1,
                         "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            self.assertEqual(gate_module.import_model_report(reference)["state"], "malformed")
            path.write_text(json.dumps({"schema": gate_module.MODEL_SCHEMA, "state": "unknown",
                                        "precheck": {"reason": "partial model"}, "dolmen": None}))
            reference["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertEqual(gate_module.import_model_report(reference)["state"], "unknown")
            path.write_text(json.dumps({"schema": gate_module.MODEL_SCHEMA, "state": "unknown",
                                        "precheck": {"reason": "exact model inventory"},
                                        "dolmen": {"exit": gate_module.DOLMEN_PARSE_ERROR}}))
            reference["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertEqual(gate_module.import_model_report(reference)["state"], "malformed")

    def test_report_retains_the_declaration_it_judged(self):
        detail = self.evaluate(clean_gate())["expected_value"]
        self.assertEqual(detail["declaration"]["population"], "fixture QF_Equality rows")
        self.assertEqual((detail["declaration"]["confidence"], detail["p"]), ("0.95", "0.05"))
        self.assertEqual(detail["declaration_sha256"], clean_gate()["declaration_sha256"])

    def test_rejected_sat_answer_and_incremental_mismatch_fail_cross_mode(self):
        gate = clean_gate()
        gate["cross_mode"]["sat_certifier"][0]["verdict"] = "fail"
        self.assert_only(self.evaluate(gate), "cross_mode", gate_module.FAIL)
        gate = clean_gate("Incremental", "QF_Equality", ("QF_UF",))
        gate["cross_mode"]["incremental"][0]["scratch"] = "unsat"
        self.assert_only(self.evaluate(gate), "cross_mode", gate_module.FAIL)

    def test_unresolved_fuzz_disagreement_blocks_gate(self):
        gate = clean_gate()
        gate["fuzz"].append({"logic": "QF_UF", "binary_sha256": "b" * 64, "clean": 5, "disagreements": ["c9"]})
        report = self.evaluate(gate)
        self.assert_only(report, "fuzzing", gate_module.FAIL)
        self.assertEqual(report["conditions"]["fuzzing"]["evidence_ids"], ["c9"])

    def test_fuzz_counts_before_a_soundness_fix_are_ineligible(self):
        gate = clean_gate()
        gate["fuzz"][1]["binary_sha256"] = "a" * 64
        gate["fuzz"][1]["disagreements"] = ["old"]
        report = self.evaluate(gate)
        self.assert_only(report, "fuzzing", gate_module.FAIL)
        self.assertIn(f"{gate['fuzz'][1]['logic']}: campaign on aaaaaaaaaaaa ran a binary outside the eligible set; "
                      "its clean cases do not count", report["conditions"]["fuzzing"]["reasons"])
        self.assertFalse(any("aaaa" in reason and "soundness fix" in reason
                             for reason in report["conditions"]["fuzzing"]["reasons"]))
        gate["soundness"]["resolved"] = ["old"]
        report = self.evaluate(gate)
        self.assert_only(report, "fuzzing", gate_module.INCOMPLETE)
        self.assertEqual(report["conditions"]["fuzzing"]["finished"], 10**6)

    def test_fuzz_ledger_import_checks_row_hashes(self):
        with tempfile.TemporaryDirectory() as scratch:
            ledger = Path(scratch) / "cases.jsonl"
            lines = []
            kinds = ["clean"] * 3 + ["disagreement", "wrong-answer unsat/sat", "unknown sat"]
            for index, classification in enumerate(kinds):
                row = {"schema": gate_module.FUZZ_LEDGER_SCHEMA, "case_id": f"c{index}", "index": index,
                       "classification": classification}
                row["row_sha256"] = hashlib.sha256(selection.canonical_json(row)).hexdigest()
                lines.append(json.dumps(row))
            ledger.write_text("\n".join(lines) + "\n")
            reference = {"path": str(ledger), "sha256": hashlib.sha256(ledger.read_bytes()).hexdigest(),
                         "logic": "QF_UF", "binary_sha256": "b" * 64}
            imported = gate_module.import_fuzz_ledger(reference)
            self.assertEqual((imported["clean"], imported["disagreements"]), (3, ["c3", "c4"]))
            gate = clean_gate()
            gate["fuzz"].append(reference)
            self.assertEqual(self.evaluate(gate)["conditions"]["fuzzing"]["evidence_ids"], ["c3", "c4"])
            ledger.write_text(ledger.read_text().replace('"disagreement"', '"clean"'))
            reference["sha256"] = hashlib.sha256(ledger.read_bytes()).hexdigest()
            report = self.evaluate(gate)
            self.assert_only(report, "fuzzing", gate_module.FAIL)
            self.assertIn("differs from its hash", report["conditions"]["fuzzing"]["reasons"][0])

    def test_pre_lrat_stage1_report_cannot_enter_division(self):
        with tempfile.TemporaryDirectory() as scratch:
            path = Path(scratch) / "report.json"
            report = {"schema": gate_module.STAGE1_SCHEMA, "capability": "available-rules/pre-LRAT",
                      "lanes": [{"id": "checker.qf-uf.available-rules", "state": "PASS"}]}
            path.write_text(json.dumps(report))
            gate = clean_gate()
            gate["certificates"] = {"path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            self.assert_only(self.evaluate(gate), "certificates", gate_module.INCOMPLETE)
            report["lanes"][0]["state"] = "FAIL"
            path.write_text(json.dumps(report))
            unbound = self.evaluate(gate)
            self.assert_only(unbound, "certificates", gate_module.FAIL)
            self.assertIn("changed since it was bound", unbound["conditions"]["certificates"]["reasons"][0])
            gate["certificates"]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            self.assertEqual(self.evaluate(gate)["conditions"]["certificates"]["status"], gate_module.FAIL)

    def test_lemma_level_audit_is_not_full_strength(self):
        for change in ({"strength": "lemma"}, {"sat_lrat": False}):
            with self.subTest(change=change):
                gate = clean_gate()
                gate["certificates"].update(change)
                self.assert_only(self.evaluate(gate), "certificates", gate_module.INCOMPLETE)

    def test_qf_uf_subset_cannot_gate_qf_equality_with_qf_ax(self):
        gate = clean_gate(logics=("QF_UF",))
        report = self.evaluate(gate)
        self.assertEqual(report["required_logics"], ["QF_AX", "QF_UF"])
        self.assertEqual(report["covered_logics"], ["QF_UF"])
        for name in ("admission", "known_status_sweep"):
            self.assertEqual(report["conditions"][name]["status"], gate_module.INCOMPLETE)
            self.assertIn("no evidence population for logic QF_AX", report["conditions"][name]["reasons"])
        self.assertEqual(report["conditions"]["fuzzing"]["status"], gate_module.INCOMPLETE)
        self.assertFalse(report["division_entered"])

    def test_admission_counts_only_solved_runs(self):
        cases = {"crash": gate_module.FAIL, "timeout": gate_module.INCOMPLETE}
        for execution, status in cases.items():
            with self.subTest(execution=execution):
                gate = clean_gate()
                next(r for r in gate["runs"] if r["stage"] == "admission")["execution"] = execution
                self.assert_only(self.evaluate(gate), "admission", status)
        gate = clean_gate()
        next(r for r in gate["runs"] if r["stage"] == "admission")["stderr_bytes"] = 3
        self.assert_only(self.evaluate(gate), "admission", gate_module.FAIL)
        gate = clean_gate()
        prepared = next(r for r in gate["runs"] if r["stage"] == "admission")
        prepared["stage"] = "preparation"
        report = self.evaluate(gate)
        self.assert_only(report, "admission", gate_module.INCOMPLETE)
        self.assertIn("1 no-solve preparation rows are not solved admission evidence",
                      report["conditions"]["admission"]["reasons"])

    def test_largest_logic_sample_is_declared_and_complete(self):
        gate = clean_gate()
        known = sorted(row["id"] for row in gate["population"] if row["logic"] == "QF_UF")
        gate["declaration"]["sweep_samples"] = {"QF_UF": {"name": "fixture strata", "ids": known}}
        report = self.evaluate(seal(gate))
        self.assertEqual(statuses(report)["known_status_sweep"], gate_module.PASS)
        self.assertIn("QF_UF: stratified sample fixture strata of 200",
                      report["conditions"]["known_status_sweep"]["reasons"])
        gate["declaration"]["sweep_samples"]["QF_UF"]["ids"] = known[:150]
        self.assert_only(self.evaluate(seal(gate)), "known_status_sweep", gate_module.FAIL)

    def test_selection_runs_at_1200_seconds_are_required(self):
        gate = clean_gate()
        gate["runs"] = [r for r in gate["runs"] if r["stage"] != "selection-1200" or r["id"].endswith("/0.smt2")]
        self.assert_only(self.evaluate(gate), "known_status_sweep", gate_module.INCOMPLETE)

    def test_gate_strict_boundary(self):
        def expected_value(p, solved=True):
            gate = clean_gate()
            gate["declaration"] = declaration(p=p)
            if not solved:
                for r in gate["runs"]:
                    if r["stage"] == "sweep" and r["seed"] == SEEDS[0]:
                        r["answer"] = "unknown"
            report = self.evaluate(seal(gate))
            return report["conditions"]["expected_value"]["status"], report["expected_value"]

        status, detail = expected_value("1/3")
        self.assertEqual((status, detail["s"], detail["margin"]), (gate_module.FAIL, "1/1", "0/1"))
        self.assertFalse(detail["arithmetic_holds"])
        status, detail = expected_value("1/4")
        self.assertEqual((status, detail["margin"]), (gate_module.PASS, "1/4"))
        status, detail = expected_value("0.05", solved=False)
        self.assertEqual((status, detail["s"]), (gate_module.FAIL, "0/1"))

    def test_probability_declaration_errors_fail_closed(self):
        cases = {"NaN": "not a finite rational", "-0.1": "outside", "1.5": "outside",
                 "abc": "not a finite rational", "1/0": "not a finite rational", "0": "certainty",
                 0.05: "decimal or rational string"}
        for value, reason in cases.items():
            with self.subTest(p=value):
                gate = seal({**clean_gate(), "declaration": declaration(p=value)})
                report = self.evaluate(gate)
                self.assert_only(report, "expected_value", gate_module.FAIL)
                self.assertIn(reason, " ".join(report["conditions"]["expected_value"]["reasons"]))
        missing = clean_gate()
        del missing["declaration"]["confidence"]
        self.assert_only(self.evaluate(seal(missing)), "expected_value", gate_module.FAIL)
        postdated = seal({**clean_gate(), "declaration": declaration(declared_at="2026-10-03T00:00:00+00:00")})
        self.assertIn("p was declared after the first observation",
                      self.evaluate(postdated)["conditions"]["expected_value"]["reasons"])
        tampered = clean_gate()
        tampered["declaration"]["p"] = "0.06"
        self.assertIn("risk declaration differs from its retained hash",
                      self.evaluate(tampered)["conditions"]["expected_value"]["reasons"])

    def test_confidence_and_division_risk_are_not_query_rate(self):
        report = self.evaluate(clean_gate())
        detail = report["expected_value"]
        self.assertEqual(detail["independent_originals"], 2 * ROWS_PER_LOGIC)
        expected = 1 - 0.05 ** (1 / (2 * ROWS_PER_LOGIC))
        self.assertAlmostEqual(detail["per_query_upper"], expected, places=9)
        self.assertGreater(detail["per_query_upper"], 0)
        many = seal({**clean_gate(), "declaration": declaration(future_events=100)})
        result = self.evaluate(many)
        self.assert_only(result, "expected_value", gate_module.FAIL)
        self.assertFalse(result["expected_value"]["risk_supported"])
        self.assertTrue(result["expected_value"]["arithmetic_holds"])
        self.assertGreater(gate_module.binomial_upper(1, 400, gate_module.Fraction(95, 100)),
                           gate_module.binomial_upper(0, 400, gate_module.Fraction(95, 100)))

    def test_stratified_weights_must_sum_to_population(self):
        gate = clean_gate()
        gate["forecast"]["strata"][0]["population"] -= 1
        report = self.evaluate(gate)
        self.assert_only(report, "expected_value", gate_module.FAIL)
        self.assertIn("strata weights sum", report["conditions"]["expected_value"]["reasons"][0])

    def test_one_broken_receipt_fails_only_its_condition(self):
        gate = clean_gate()
        del gate["certificates"]["audited_ids"]
        self.assert_only(self.evaluate(gate), "certificates", gate_module.FAIL)

    def test_pilot_schedule_is_closed_and_separate_from_entry(self):
        gate = clean_gate()
        ids = [row["id"] for row in gate["population"] if row["logic"] == "QF_UF"][:8]
        gate["pilot"] = {"ids": ids, "seeds": list(SEEDS)}
        pilot = self.evaluate(gate)["pilot"]
        self.assertEqual((pilot["schedule_ok"], pilot["checks"], pilot["passed"]), (True, 24, True))
        self.assertEqual(pilot["observed_fraction"], "1/1")
        gate["pilot"] = {"ids": ids[:7], "seeds": list(SEEDS)}
        self.assertFalse(self.evaluate(gate)["pilot"]["schedule_ok"])
        gate["pilot"] = {"ids": ids, "seeds": [SEEDS[0], 7, 8]}
        self.assertFalse(self.evaluate(gate)["pilot"]["passed"])
        wrong = clean_gate()
        wrong["pilot"] = {"ids": ids, "seeds": list(SEEDS)}
        next(r for r in wrong["runs"] if r["id"] == ids[0] and r["stage"] == "sweep")["answer"] = "sat"
        result = self.evaluate(wrong)
        self.assertEqual((result["pilot"]["outcomes"]["wrong"], result["pilot"]["passed"]), (1, False))


class InventoryPopulationTest(unittest.TestCase):
    def test_population_requires_a_complete_inventory(self):
        with tempfile.TemporaryDirectory() as scratch:
            output = Path(scratch)
            (output / "shards").mkdir()
            row = {"id": "non-incremental/QF_UF/a/x.smt2", "logic": "QF_UF", "declared": {"status": "sat"},
                   "command_profile": {"class": "fits"}, "selected": ["SingleQuery"]}
            rows = output / "shards" / "non-incremental__QF_UF.part0.attempt1.rows.jsonl.gz"
            row["collection"] = "non-incremental"
            incremental = {**row, "id": "incremental/QF_UF/a/y.smt2", "collection": "incremental"}
            rows.write_bytes(gzip.compress(json.dumps(row).encode() + b"\n" + json.dumps(incremental).encode() + b"\n"))
            receipt = {"rows_sha256": hashlib.sha256(rows.read_bytes()).hexdigest()}
            (output / "shards" / "non-incremental__QF_UF.part0.attempt1.receipt.json").write_text(json.dumps(receipt))
            (output / "attempts.jsonl").write_text(json.dumps(
                {"event": "reserved", "shard": "non-incremental__QF_UF.part0", "attempt": 1}) + "\n")
            (output / "protocol.json").write_text(json.dumps({"archives": {"non-incremental/QF_UF": {"parts": 1}}}))
            protocol_sha = hashlib.sha256((output / "protocol.json").read_bytes()).hexdigest()
            summary = {"inventory_complete": True, "protocol_sha256": protocol_sha, "rows": 2}
            (output / "summary.json").write_text(json.dumps(summary))
            population = gate_module.inventory_population(output, "SingleQuery")
            self.assertEqual(population, [{"id": row["id"], "logic": "QF_UF", "status": "sat",
                                           "profile": "fits", "selected": True}])
            self.assertEqual([r["id"] for r in gate_module.inventory_population(output, "Incremental")],
                             ["incremental/QF_UF/a/y.smt2"])
            (output / "summary.json").write_text(json.dumps({**summary, "inventory_complete": False}))
            with self.assertRaisesRegex(ValueError, "unfinished"):
                gate_module.inventory_population(output, "SingleQuery")


if __name__ == "__main__":
    unittest.main()
