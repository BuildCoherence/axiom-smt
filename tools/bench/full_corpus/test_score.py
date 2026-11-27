import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

import corpus_score as score


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class ScoreTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="full-corpus-score-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.originals = {}
        for number in range(1, 7):
            path = self.root / f"original-{number}.smt2"
            path.write_bytes(f"(set-logic QF_UF)\n; original {number}\n".encode())
            self.originals[number] = path
        self.cases = [{"case_id": f"full-{number:05d}", "family": "fam-a" if number < 4 else "fam-b",
                       "status_label": "unsat" if number in (1, 2, 6) else "sat",
                       "size_bin": (number - 1) % 4, "sha256": digest(self.originals[number]),
                       "bytes": self.originals[number].stat().st_size}
                      for number in range(1, 7)]
        rows = []
        for case in self.cases:
            for solver in ("axiom", "z3"):
                rows.append(self.row(case["case_id"], solver, 1, len(rows) + 1))
        for pass_number in (2, 3):
            for solver in ("axiom", "z3"):
                rows.append(self.row(self.cases[0]["case_id"], solver, pass_number, len(rows) + 1))
        self.template = {"cases": self.cases, "schedule": {"rows": rows},
                         "panel": {"case_ids": [self.cases[0]["case_id"]]},
                         "request_template": {"solver_order": ["axiom", "z3"]},
                         "base_limits": {"wall_seconds": 20}}
        self.by_key = {(row["case_id"], row["solver"], row["pass"]): row for row in rows}
        self.spec = {
            (1, "axiom", 1): ("sat", 1, 0.5, 10),
            (1, "z3", 1): ("sat", 2, 1, 20),
            (2, "axiom", 1): ("unsat", 3, 2, 30),
            (2, "z3", 1): ("sat", 4, 2.5, 40),
            (3, "axiom", 1): ("unknown", 5, 3, 50),
            (3, "z3", 1): ("timeout", 20, 18, 60),
            (6, "axiom", 1): ("unsupported", 6, 4, 70),
            (6, "z3", 1): ("error", 7, 5, 80),
            (1, "axiom", 2): ("sat", 2, 1, 11),
            (1, "z3", 2): ("unsat", 3, 1.5, 21),
            (1, "axiom", 3): ("sat", 3, 1.5, 12),
            (1, "z3", 3): ("sat", 4, 2, 22),
        }
        records = {}
        for (number, solver, pass_number), (outcome, wall, cpu, peak) in self.spec.items():
            row = self.by_key[(self.cases[number - 1]["case_id"], solver, pass_number)]
            records[row["run_id"]] = self.record(row, outcome, wall, cpu, peak)
        invalid = self.by_key[(self.cases[3]["case_id"], "axiom", 1)]
        records[invalid["run_id"]] = {**invalid, "classification": {
            "valid_finished": False, "failure_category": "invalid_protocol"}}
        self.audit = {"partition": {
            "valid_finished": [row["run_id"] for row in rows if row["run_id"] in records and
                               records[row["run_id"]]["classification"]["valid_finished"]],
            "reserved_unfinished": [invalid["run_id"],
                                    self.by_key[(self.cases[4]["case_id"], "axiom", 1)]["run_id"]],
            "untouched": [self.by_key[(self.cases[number - 1]["case_id"], "z3", 1)]["run_id"]
                          for number in (4, 5)]}, "records": records, "complete": False}
        self.validation_pins = {}
        for kind in (*score.PRODUCER_KINDS.values(), *score.VERDICTS):
            path = self.root / kind
            path.write_bytes(kind.encode())
            self.validation_pins[kind] = self.pin(path)
        self.validation = {
            self.cases[0]["case_id"]: self.validation_record(1, "sat", "valid_original_model",
                                                             ("original_model_check",)),
            self.cases[1]["case_id"]: self.validation_record(2, "unsat", "valid_original_proof",
                                                             ("internal_proof_gate",
                                                              "external_original_proof_check"))}
        self.validation_pins = {"tools": self.validation_pins,
                                "cases": self.case_evidence_pins(self.validation)}

    @staticmethod
    def row(case_id, solver, pass_number, ordinal):
        return {"run_id": f"{case_id}-p{pass_number}-{solver}", "ordinal": ordinal,
                "case_id": case_id, "solver": solver, "pass": pass_number,
                "stage": "census" if pass_number == 1 else "panel",
                "shard": "base-000" if pass_number == 1 else f"base-00{pass_number}"}

    @staticmethod
    def record(row, outcome, wall, cpu, peak):
        if outcome in ("sat", "unsat", "unknown"):
            execution, protocol, logical = "completed", "status", outcome
        elif outcome in ("unsupported", "error"):
            execution, protocol, logical = "completed", outcome, None
        else:
            execution, protocol, logical = outcome, "not_executed", None
        return {**row, "classification": {"valid_finished": True,
                "execution_status": execution, "protocol": protocol, "logical": logical},
                "result": {"outcome": {"metrics": {
                    name: {"available": True, "value": value} for name, value in
                    (("wall", wall), ("cpu", cpu), ("peak_memory", peak))}}}}

    @staticmethod
    def pin(path):
        return {"path": str(path), "bytes": path.stat().st_size, "sha256": digest(path)}

    def stage_receipt(self, number, kind, answer, original, artifact):
        case = self.cases[number - 1]
        run_id = self.by_key[(case["case_id"], "axiom", 1)]["run_id"]
        stdout = self.root / f"{number}-{kind}.stdout"
        stderr = self.root / f"{number}-{kind}.stderr"
        stdout.write_bytes(score.VERDICTS.get(kind, f"{answer}\n".encode()))
        stderr.write_bytes(b"")
        binary = self.validation_pins[kind]
        receipt = {"schema": score.VALIDATION_STAGE_SCHEMA, "kind": kind,
                   "case_id": case["case_id"], "census_run_id": run_id, "answer": answer,
                   "original_pin": original, "artifact_pin": artifact,
                   "binary_pin": binary,
                   "argv": [binary["path"], original["path"], artifact["path"]],
                   "execution_status": "completed", "exit_code": 0,
                   "stdout_pin": self.pin(stdout), "stderr_pin": self.pin(stderr)}
        path = self.root / f"{number}-{kind}.receipt.json"
        path.write_text(json.dumps(receipt))
        return self.pin(path)

    def validation_record(self, number, answer, status, validators):
        case = self.cases[number - 1]
        census_run_id = self.by_key[(case["case_id"], "axiom", 1)]["run_id"]
        record = {"case_id": case["case_id"], "original_sha256": case["sha256"],
                  "census_run_id": census_run_id, "answer": answer, "status": status}
        artifact_path = self.root / f"{number}-{answer}.artifact"
        artifact_path.write_bytes((f"{answer} original {number}\n").encode())
        original = self.pin(self.originals[number])
        artifact = self.pin(artifact_path)
        report = {"schema": "axiom-qf-uf-original-validation-audit-v1", "audit_state": "verified",
                  **record, "original_pin": original, "artifact_pin": artifact,
                  "producer_receipt_pin": self.stage_receipt(
                      number, score.PRODUCER_KINDS[answer], answer, original, artifact),
                  "stages": [{"kind": kind, "state": "accepted", "receipt_pin":
                              self.stage_receipt(number, kind, answer, original, artifact)}
                             for kind in validators]}
        path = self.root / f"validation-{number}.json"
        path.write_text(json.dumps(report))
        return {**record, "evidence_path": str(path), "evidence_sha256": digest(path),
                "evidence_bytes": path.stat().st_size}

    @staticmethod
    def case_evidence_pins(validations):
        pins = {}
        for case_id, validation in validations.items():
            report = json.loads(Path(validation["evidence_path"]).read_text())
            pins[case_id] = {"audit_sha256": validation["evidence_sha256"],
                             "artifact_sha256": report["artifact_pin"]["sha256"],
                             "producer_receipt_sha256": report["producer_receipt_pin"]["sha256"],
                             "checker_receipt_sha256": {stage["kind"]: stage["receipt_pin"]["sha256"]
                                                        for stage in report["stages"]}}
        return pins

    def group(self, report, solver, pass_number, stratum="all", value="all"):
        return next(group for group in report["groups"] if
                    (group["solver"], group["pass"], group["stratum"], group["value"]) ==
                    (solver, pass_number, stratum, value))

    def test_independent_arithmetic_disagreement_and_censoring(self):
        report = score.score(self.template, self.audit, self.validation, self.validation_pins)
        self.assertEqual((report["case_count"], report["request_count"]), (6, 16))
        self.assertEqual(report["independently_validated_cases"], 2)
        self.assertEqual(report["disagreement_case_ids"],
                         [self.cases[0]["case_id"], self.cases[1]["case_id"]])
        self.assertEqual(report["contrary_to_validation_case_ids"],
                         [self.cases[0]["case_id"], self.cases[1]["case_id"]])
        self.assertEqual(report["label_conflict_case_ids"],
                         [self.cases[0]["case_id"], self.cases[1]["case_id"]])
        axiom = self.group(report, "axiom", 1)
        self.assertEqual((axiom["expected"], axiom["valid_finished"],
                          axiom["invalid_record"], axiom["reserved_unfinished"]), (6, 4, 1, 1))
        self.assertEqual((axiom["provisional_solved"], axiom["validated_solved"]), (2, 2))
        expected_axiom_par2 = sum(wall if outcome in ("sat", "unsat") else 40
                                  for (number, solver, pass_number), (outcome, wall, _, _) in self.spec.items()
                                  if solver == "axiom" and pass_number == 1)
        self.assertEqual(expected_axiom_par2, 1 + 3 + 40 + 40)
        self.assertEqual(axiom["all_case_par2"]["sum_seconds"], expected_axiom_par2)
        self.assertEqual(axiom["all_case_par2"]["denominator"], 6)
        self.assertEqual(axiom["all_case_par2"]["cost_count"], 4)
        self.assertIsNone(axiom["all_case_par2"]["mean_seconds"])
        self.assertEqual(axiom["validated_case_par2"], {
            "cost_count": 2, "sum_seconds": 4.0, "denominator": 2,
            "complete": True, "mean_seconds": 2.0})
        self.assertEqual(axiom["raw"]["wall_seconds"], 1 + 3 + 5 + 6)
        self.assertEqual(axiom["raw"]["cpu_seconds"], 0.5 + 2 + 3 + 4)
        self.assertEqual(axiom["raw"]["sum_peak_memory_bytes"], 10 + 30 + 50 + 70)
        self.assertEqual(axiom["raw"]["max_peak_memory_bytes"], 70)
        self.assertEqual(axiom["outcomes"], {"sat": 1, "unsat": 1,
                                               "unknown": 1, "unsupported": 1})
        z3 = self.group(report, "z3", 1)
        self.assertEqual(z3["outcomes"], {"sat": 2, "timeout": 1, "error": 1})
        self.assertEqual(z3["contrary_to_validation"], 1)
        self.assertEqual(z3["validated_case_par2"]["cost_count"], 1)
        self.assertFalse(z3["validated_case_par2"]["complete"])
        self.assertIsNone(z3["validated_case_par2"]["mean_seconds"])
        self.assertEqual(z3["all_case_par2"]["sum_seconds"], 2 + 4 + 40 + 40)
        self.assertEqual(z3["unstarted"], 2)
        self.assertEqual(self.group(report, "z3", 1, "family", "fam-b")["expected"], 3)
        self.assertEqual(self.group(report, "axiom", 1, "status_label", "unsat")["expected"], 3)
        self.assertEqual(self.group(report, "axiom", 1, "size_bin", 0)["expected"], 2)

    def test_paired_metrics_and_three_pass_variance(self):
        report = score.score(self.template, self.audit, self.validation, self.validation_pins)
        pair = next(pair for pair in report["paired"] if pair["pass"] == 1)
        self.assertEqual((pair["expected_common_cases"], pair["matched_answer_cases"]), (6, 1))
        self.assertEqual(pair["case_ids"], [self.cases[0]["case_id"]])
        self.assertEqual(pair["metrics"]["axiom"], {"wall_seconds": 1.0, "cpu_seconds": 0.5,
                                                     "sum_peak_memory_bytes": 10,
                                                     "max_peak_memory_bytes": 10})
        self.assertEqual(pair["metrics"]["z3"]["wall_seconds"], 2)
        panel = next(item for item in report["repeat_variance"] if item["solver"] == "axiom")
        self.assertEqual((panel["expected_panel_cases"], panel["three_finished_cases"],
                          panel["matching_three_pass_cases"]), (1, 1, 1))
        self.assertAlmostEqual(panel["cases"][0]["wall"]["population_variance"], 2 / 3)
        z3 = next(item for item in report["repeat_variance"] if item["solver"] == "z3")
        self.assertEqual((z3["three_finished_cases"], z3["matching_three_pass_cases"]), (1, 0))
        self.assertEqual(z3["cases"][0]["outcomes"], ["sat", "unsat", "sat"])

    def test_validation_requires_matching_retained_audit(self):
        for mutation in (lambda v: v.update(original_sha256="0" * 64),
                         lambda v: v.update(census_run_id="wrong"),
                         lambda v: v.update(answer="unsat"),
                         lambda v: v.pop("evidence_path"),
                         lambda v: v.update(evidence_sha256="0" * 64),
                         lambda v: v.update(evidence_bytes=1)):
            validation = copy.deepcopy(self.validation)
            mutation(validation[self.cases[0]["case_id"]])
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                score.score(self.template, self.audit, validation, self.validation_pins)
        evidence = Path(self.validation[self.cases[0]["case_id"]]["evidence_path"])
        report = json.loads(evidence.read_text())
        report["stages"][0]["receipt_pin"]["sha256"] = "0" * 64
        evidence.write_text(json.dumps(report))
        validation = copy.deepcopy(self.validation)
        validation[self.cases[0]["case_id"]]["evidence_sha256"] = digest(evidence)
        with self.assertRaisesRegex(ValueError, "independent case pins"):
            score.score(self.template, self.audit, validation, self.validation_pins)

    def test_validation_rejects_absent_or_fabricated_artifact_and_original(self):
        for number in (1, 2):
            validation = copy.deepcopy(self.validation)
            evidence = Path(validation[self.cases[number - 1]["case_id"]]["evidence_path"])
            report = json.loads(evidence.read_text())
            artifact = Path(report["artifact_pin"]["path"])
            original_artifact = artifact.read_bytes()
            artifact.unlink()
            with self.subTest(number=number, failure="absent"), self.assertRaisesRegex(
                    ValueError, "missing retained file"):
                score.score(self.template, self.audit, validation, self.validation_pins)
            artifact.write_bytes(b"fabricated artifact")
            with self.subTest(number=number, failure="fake"), self.assertRaisesRegex(
                    ValueError, "changed retained file"):
                score.score(self.template, self.audit, validation, self.validation_pins)
            artifact.write_bytes(original_artifact)

        validation = copy.deepcopy(self.validation)
        evidence = Path(validation[self.cases[0]["case_id"]]["evidence_path"])
        report = json.loads(evidence.read_text())
        original = Path(report["original_pin"]["path"])
        original.write_bytes(b"different original")
        with self.assertRaisesRegex(ValueError, "changed retained file"):
            score.score(self.template, self.audit, validation, self.validation_pins)

    def test_validation_requires_independent_pins_and_actual_positive_verdict(self):
        with self.assertRaisesRegex(ValueError, "independent validation pins"):
            score.score(self.template, self.audit, self.validation)
        pins = copy.deepcopy(self.validation_pins)
        pins["tools"]["original_model_check"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "independent pin"):
            score.score(self.template, self.audit, self.validation, pins)

        stdout = self.root / "1-original_model_check.stdout"
        stdout.write_bytes(b"INVALID\n")
        with self.assertRaisesRegex(ValueError, "changed retained file"):
            score.score(self.template, self.audit, self.validation, self.validation_pins)
        validation = copy.deepcopy(self.validation)
        case_id = self.cases[0]["case_id"]
        evidence = Path(validation[case_id]["evidence_path"])
        original_evidence_bytes = evidence.read_bytes()
        report = json.loads(evidence.read_text())
        stage = report["stages"][0]
        receipt = Path(stage["receipt_pin"]["path"])
        original_receipt_bytes = receipt.read_bytes()
        record = json.loads(receipt.read_text())
        record["stdout_pin"] = self.pin(stdout)
        receipt.write_text(json.dumps(record))
        stage["receipt_pin"] = self.pin(receipt)
        evidence.write_text(json.dumps(report))
        validation[case_id].update(evidence_sha256=digest(evidence),
                                   evidence_bytes=evidence.stat().st_size)
        pins = copy.deepcopy(self.validation_pins)
        pins["cases"] = self.case_evidence_pins(validation)
        with self.assertRaisesRegex(ValueError, "verifier output differs"):
            score.score(self.template, self.audit, validation, pins)
        stdout.write_bytes(b"VALID\n")
        receipt.write_bytes(original_receipt_bytes)
        evidence.write_bytes(original_evidence_bytes)
        receipt = self.root / "2-external_original_proof_check.receipt.json"
        record = json.loads(receipt.read_text())
        record["exit_code"] = 1
        receipt.write_text(json.dumps(record))
        validation = copy.deepcopy(self.validation)
        evidence = Path(validation[self.cases[1]["case_id"]]["evidence_path"])
        report = json.loads(evidence.read_text())
        stage = next(stage for stage in report["stages"] if
                     stage["kind"] == "external_original_proof_check")
        stage["receipt_pin"] = self.pin(receipt)
        evidence.write_text(json.dumps(report))
        validation[self.cases[1]["case_id"]].update(
            evidence_sha256=digest(evidence), evidence_bytes=evidence.stat().st_size)
        pins = copy.deepcopy(self.validation_pins)
        pins["cases"] = self.case_evidence_pins(validation)
        with self.assertRaisesRegex(ValueError, "execution differs"):
            score.score(self.template, self.audit, validation, pins)

    def test_rewritten_fake_artifact_cannot_repin_itself(self):
        validation = copy.deepcopy(self.validation)
        case_id = self.cases[0]["case_id"]
        evidence = Path(validation[case_id]["evidence_path"])
        report = json.loads(evidence.read_text())
        artifact = Path(report["artifact_pin"]["path"])
        artifact.write_bytes(b"fake model\n")
        report["artifact_pin"] = self.pin(artifact)
        for item in (report["producer_receipt_pin"], report["stages"][0]["receipt_pin"]):
            receipt = Path(item["path"])
            record = json.loads(receipt.read_text())
            record["artifact_pin"] = report["artifact_pin"]
            receipt.write_text(json.dumps(record))
            item.update(self.pin(receipt))
        evidence.write_text(json.dumps(report))
        validation[case_id].update(evidence_sha256=digest(evidence),
                                   evidence_bytes=evidence.stat().st_size)
        with self.assertRaisesRegex(ValueError, "independent case pins"):
            score.score(self.template, self.audit, validation, self.validation_pins)

    def test_proof_validation_requires_external_checker(self):
        validation = copy.deepcopy(self.validation)
        case_id = self.cases[1]["case_id"]
        evidence = Path(validation[case_id]["evidence_path"])
        report = json.loads(evidence.read_text())
        report["stages"].pop()
        evidence.write_text(json.dumps(report))
        validation[case_id].update(evidence_sha256=digest(evidence),
                                   evidence_bytes=evidence.stat().st_size)
        pins = copy.deepcopy(self.validation_pins)
        pins["cases"] = self.case_evidence_pins(validation)
        with self.assertRaisesRegex(ValueError, "stages differ"):
            score.score(self.template, self.audit, validation, pins)

    def test_invalid_finished_accounting_and_partition_are_rejected(self):
        audit = copy.deepcopy(self.audit)
        finished_id = audit["partition"]["valid_finished"][0]
        audit["records"][finished_id]["result"]["outcome"]["metrics"]["wall"]["available"] = False
        with self.assertRaisesRegex(ValueError, "unavailable wall"):
            score.score(self.template, audit, self.validation, self.validation_pins)
        audit = copy.deepcopy(self.audit)
        audit["partition"]["untouched"].pop()
        with self.assertRaisesRegex(ValueError, "partition differs"):
            score.score(self.template, audit, self.validation, self.validation_pins)
        audit = copy.deepcopy(self.audit)
        audit["partition"]["valid_finished"].append(audit["partition"]["reserved_unfinished"][0])
        with self.assertRaisesRegex(ValueError, "partition differs"):
            score.score(self.template, audit, self.validation, self.validation_pins)


if __name__ == "__main__":
    unittest.main()
