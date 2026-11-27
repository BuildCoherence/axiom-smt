import copy
from contextlib import ExitStack
import hashlib
import json
import locations
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest import mock

import reference_supplemental as supplemental
import score
import lost_source


class ReferenceSupplementalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads((supplemental.HERE / "selection.json").read_text()))
        cls.root = Path(cls.frozen["reference_job"]["root"])

    @property
    def report(self):
        if not hasattr(self, "_report"):
            self.enterContext(lost_source.recorded_input())
            self._report = supplemental.reference_report()
        return self._report

    def gap(self, ordinal):
        row = self.frozen["reference_job"]["requests"][ordinal - 1]
        expected = self.report["expected_statuses"][row["case_id"]]
        return row, expected

    def test_relocated_observer_replays_pinned_launchers_and_restores_bindings(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        drivers = (supplemental.driver, supplemental.driver.v1,
                   supplemental.driver.prior, supplemental.driver.second)
        bench = Path("/relocated/reference-observer")
        runtime = SimpleNamespace(executable="/relocated/python3")
        with ExitStack() as patches:
            for module in drivers:
                patches.enter_context(mock.patch.multiple(module, BENCH=bench, sys=runtime))
            self.assertEqual(supplemental.reference_report(), self.report)
            for module in drivers:
                self.assertEqual(module.BENCH, bench)
                self.assertIs(module.sys, runtime)

    def test_failed_audit_restores_driver_bindings(self):
        drivers = (supplemental.driver, supplemental.driver.v1,
                   supplemental.driver.prior, supplemental.driver.second)
        bindings = [(module.BENCH, module.sys) for module in drivers]
        with (mock.patch.object(supplemental.driver, "packet_and_selection",
                                return_value=({}, self.frozen)),
              mock.patch.object(supplemental.driver, "joint_audit",
                                side_effect=RuntimeError("audit failed"))):
            with self.assertRaisesRegex(RuntimeError, "audit failed"):
                supplemental._reference_audit(self.frozen)
        for module, (bench, runtime) in zip(drivers, bindings):
            self.assertEqual(module.BENCH, bench)
            self.assertIs(module.sys, runtime)

    def test_finished_reference_observation_contradiction_still_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        target = (self.root / supplemental.driver.RESULTS_NAME /
                  "checkpoint-059-r1-cvc5" / "batch-observation.json")
        original = Path.read_text

        def read(path, *args, **kwargs):
            payload = original(path, *args, **kwargs)
            if path == target:
                value = json.loads(payload)
                value["valid_envelope"] = False
                return json.dumps(value)
            return payload

        with mock.patch.object(Path, "read_text", read):
            with self.assertRaisesRegex(RuntimeError, "finished row contradicts observation"):
                supplemental.reference_report()

    def test_archived_launcher_requires_unique_adapter_and_valid_python_pin(self):
        for count in (0, 2):
            changed = copy.deepcopy(self.frozen)
            pins = changed["implementation"]["runner_files"]
            adapter = next(pin for pin in pins if Path(pin["path"]).name == "exec_solver.py")
            changed["implementation"]["runner_files"] = [adapter] * count
            with self.subTest(count=count):
                with self.assertRaisesRegex(ValueError, "launcher is not unique"):
                    supplemental._archived_launcher(changed)
        packet = supplemental._load_json(supplemental.driver.PACKET)
        packet["runtime_pins"]["python"]["sha256"] = "0" * 64
        with mock.patch.object(supplemental, "_load_json", return_value=packet):
            with self.assertRaisesRegex(RuntimeError, "pinned file drift"):
                supplemental._archived_launcher(self.frozen)

    def mutate_json(self, ordinal, filename, alter):
        row, expected = self.gap(ordinal)
        target = self.root / supplemental.archive_for(ordinal) / row["request"]["run_id"] / filename
        original = supplemental._load_json

        def load(path):
            value = original(path)
            if path == target:
                value = copy.deepcopy(value)
                alter(value)
            return value

        with mock.patch.object(supplemental, "_load_json", side_effect=load):
            with self.assertRaises(ValueError):
                supplemental.supplemental_tool_measurement(row, self.frozen, self.root, expected)

    def mutate_runner(self, ordinal, alter):
        row, expected = self.gap(ordinal)
        target = self.root / supplemental.archive_for(ordinal) / row["request"]["run_id"] / "runner.stdout"
        original = Path.read_bytes

        def read(path):
            value = original(path)
            return alter(value) if path == target else value

        with mock.patch.object(Path, "read_bytes", read):
            with self.assertRaises(ValueError):
                supplemental.supplemental_tool_measurement(row, self.frozen, self.root, expected)

    def test_all_three_are_child_measurements_with_failed_outer_envelopes(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        expected = {6: "unsat", 75: "unsat", 116: "sat"}
        for ordinal, answer in expected.items():
            with self.subTest(ordinal=ordinal):
                row, status = self.gap(ordinal)
                measurement = supplemental.supplemental_tool_measurement(row, self.frozen, self.root, status)
                self.assertEqual(measurement["kind"], "supplemental_tool_measurement")
                self.assertEqual(measurement["answer"], answer)
                self.assertFalse(measurement["canonical_failure"]["valid_envelope"])
                self.assertEqual(measurement["canonical_failure"]["ledger_state"], "reserved_unfinished")
                self.assertEqual(measurement["observer_ordering"], "unproved")
                scored_measurement, scored = supplemental.score_supplemental(row, self.frozen, self.root, status)
                self.assertEqual(scored_measurement, measurement)
                self.assertEqual(scored["par2_wall_seconds"],
                                 measurement["metrics"]["wall"])

    def test_denominator_controls_and_timeout_penalty(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        report = self.report
        self.assertEqual((report["denominator"], report["canonical_finished"], report["canonical_spent"]),
                         (272, 269, 3))
        self.assertEqual((report["canonical_solved"], report["canonical_timeouts"]), (265, 4))
        self.assertFalse(report["complete_for_numerical_exit"])
        self.assertEqual(report["unresolved_expected_status_cases"], ["checkpoint-028"])
        self.assertEqual(sum(group["cases"] for group in report["groups"]), 272)
        self.assertEqual(sum(group["solved"] for group in report["groups"]), 268)
        self.assertEqual(len({entry["run_id"] for entry in report["entries"]}), 272)
        for entry in report["entries"]:
            if entry["source"]["kind"] == "canonical_result" and entry["expected_status"] is not None:
                path = self.root / entry["source"]["archive"] / entry["run_id"] / "result.json"
                canonical = locations.resolve_paths(json.loads(path.read_text()))["outcome"]
                self.assertEqual({key: value for key, value in entry["score"].items()
                                  if key != "score_input_kind"},
                                 score.score_attempt(canonical, entry["expected_status"]))
        for ordinal in (5, 76, 117):
            entry = report["entries"][ordinal - 1]
            self.assertEqual(entry["source"]["kind"], "canonical_result")
            self.assertTrue(entry["score"]["solved"])
        timeouts = [entry for entry in report["entries"] if entry["source"].get("execution_status") == "timeout"]
        self.assertEqual(len(timeouts), 4)
        self.assertEqual({entry["case_id"] for entry in timeouts}, {"checkpoint-028"})
        self.assertTrue(all(entry["expected_status"] is None and not entry["score"]["solved"] and
                            entry["score"]["par2_wall_seconds"] == score.UNSOLVED_PAR2_SECONDS
                            for entry in timeouts))
        with self.assertRaises(ValueError):
            supplemental.supplemental_tool_measurement(
                self.frozen["reference_job"]["requests"][timeouts[0]["ordinal"] - 1],
                self.frozen, self.root, "sat")

    def test_wrong_archive_hash_and_expected_status_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with mock.patch.dict(supplemental.ARCHIVE_SHA256, {"results": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "archive hash differs"):
                supplemental.verify_frozen(self.frozen, self.root)
        row, status = self.gap(6)
        with self.assertRaisesRegex(ValueError, "answer or measurement"):
            supplemental.supplemental_tool_measurement(
                row, self.frozen, self.root, "sat" if status == "unsat" else "unsat")
        with self.assertRaises(ValueError):
            supplemental.score_supplemental(row, self.frozen, self.root, "unknown")
        self.assertEqual(supplemental.digest(supplemental.HERE / "score.py"),
                         self.frozen["implementation"]["score_py_sha256"])

    def test_source_and_binary_pin_tampering_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        row, status = self.gap(6)
        changed_source = copy.deepcopy(self.frozen)
        next(case for case in changed_source["cases"] if case["case_id"] == row["case_id"])["sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            supplemental.supplemental_tool_measurement(row, changed_source, self.root, status)
        changed_binary = copy.deepcopy(self.frozen)
        changed_binary["reference_job"]["comparator_pins"]["z3"]["binary"]["sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            supplemental.supplemental_tool_measurement(row, changed_binary, self.root, status)

    def test_scoring_and_adapter_implementation_pin_tampering_rejected(self):
        fixture = copy.deepcopy(self.frozen)
        for name in ("selection", "score", "locations"):
            fixture["implementation"][name + "_py_sha256"] = supplemental.digest(
                supplemental.HERE / (name + ".py"))
        fixture["reference_job"]["adapter_sha256"] = hashlib.sha256(
            (supplemental.HERE.parent / "run.py").read_bytes() +
            (supplemental.HERE.parent / "exec_solver.py").read_bytes()).hexdigest()
        for field in ("score_py_sha256", "selection_py_sha256", "locations_py_sha256"):
            with self.subTest(field=field):
                changed = copy.deepcopy(fixture)
                changed["implementation"][field] = "0" * 64
                with self.assertRaisesRegex(ValueError, "implementation differs"):
                    supplemental.verify_frozen(changed, self.root)
        changed = copy.deepcopy(fixture)
        changed["reference_job"]["adapter_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "implementation differs"):
            supplemental.verify_frozen(changed, self.root)
        changed = copy.deepcopy(fixture)
        changed["implementation"]["runner_files"][0]["sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            supplemental.verify_frozen(changed, self.root)

    def test_historical_source_pin_rejects_changed_workspace_path_resolution(self):
        self.assertNotEqual(supplemental.digest(supplemental.HERE / "locations.py"),
                            self.frozen["implementation"]["locations_py_sha256"])
        with self.assertRaisesRegex(ValueError, "implementation differs"):
            supplemental._verify_implementation_pins(self.frozen)

    def test_child_exit_and_metric_tampering_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.mutate_runner(6, lambda raw: raw.replace(b"returnvalue=0", b"returnvalue=1"))
        self.mutate_runner(75, lambda raw: raw.replace(b"cputime=0.052983s\n", b""))
        self.mutate_runner(116, lambda raw: raw.replace(b"memory=5451776B", b"memory=NaNB"))

    def test_output_header_answer_and_early_intervention_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        row, expected = self.gap(6)
        target = self.root / supplemental.archive_for(6) / row["request"]["run_id"] / "tool.output"
        original = Path.read_bytes
        for alter in (lambda raw: b"wrong header\n" + raw,
                      lambda raw: raw + b"sat\n"):
            with self.subTest(alter=alter):
                def read(path):
                    value = original(path)
                    return alter(value) if path == target else value

                with mock.patch.object(Path, "read_bytes", read):
                    with self.assertRaises(ValueError):
                        supplemental.supplemental_tool_measurement(row, self.frozen, self.root, expected)
        self.mutate_json(75, "result.json",
                         lambda value: value["supervisor"].update(cleanup_intervened=True))

    def test_request_affinity_scope_and_cleanup_tampering_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.mutate_json(6, "request.json", lambda value: value["argv"].append("--extra"))
        self.mutate_json(75, "comparator-affinity.json", lambda value: value.update(observed_affinity=[0]))
        self.mutate_json(75, "comparator-affinity.json", lambda value: value.update(pid=-1))
        self.mutate_json(116, "comparator-affinity.json", lambda value: value.update(cgroup="0::/wrong\n"))
        self.mutate_json(116, "tool.cgroup", lambda value: value.update(pid=-1))
        self.mutate_json(6, "batch-observation.json",
                         lambda value: value["cleanup"].update(cleanup_failed=True))
        self.mutate_json(75, "batch-observation.json",
                         lambda value: value["cleanup"]["cgroup_after_cleanup"].update(pids=[123]))


if __name__ == "__main__":
    unittest.main()
