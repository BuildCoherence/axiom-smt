import hashlib
import json
import os
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock
from dataclasses import replace

import fuzz_harness as harness
import fuzz_qf_uf


HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures/fuzz/qf_uf"
CLI_FIXTURE_SHA256 = "4c3eab1a398ac9807717280393f564451fc149a9be9c621f3839ed20635a3fe1"
MARKER = b"(assert (= a a))"


def solver_spec(solver_id, role):
    definition = {"binary_sha256": hashlib.sha256(solver_id.encode()).hexdigest(),
                  "arguments": ["{input}"], "source": "unit test"}
    return harness.SolverSpec.create(solver_id, role, f"/fake/{solver_id}", definition)


class FakeRunner:
    def __init__(self, *, split=False, reference_status=None, candidate_status="completed"):
        self.split = split
        self.reference_status = reference_status or {}
        self.candidate_status = candidate_status
        self.queries = []

    def __call__(self, spec, case):
        self.queries.append((spec.solver_id, case.query))
        valid = b"(check-sat)" in case.query \
            and (MARKER not in case.query or b"(declare-const a Bool)" in case.query)
        if not valid:
            return harness.OutcomeRecord.fake(
                spec, status="malformed", logical=None, stdout=b"invalid input\n")
        if spec.role == "reference":
            status = self.reference_status.get(spec.solver_id, "completed")
            logical = "unsat" if self.split and spec.solver_id == "z3" else "sat"
        elif spec.role == "diagnostic":
            status, logical = "completed", "unsat"
        else:
            status = self.candidate_status
            logical = "unsat" if MARKER in case.query else "sat"
        if status != "completed":
            logical = None
        return harness.OutcomeRecord.fake(
            spec, status=status, logical=logical,
            stdout=(logical + "\n").encode() if logical else b"partial\n",
            stderr=b"synthetic crash\n" if status == "crash" else b"",
            returncode=3 if status == "crash" else (None if status == "timeout" else 0))


class HarnessTests(unittest.TestCase):
    def setUp(self):
        self.generator = harness.GeneratorIdentity("qf_uf", "1")
        self.plan = harness.PlannedCase("QF_UF", self.generator, 7, 3, "small")
        self.case = harness.FuzzCase.create(self.plan, b"(check-sat)\n")
        self.cvc5 = solver_spec("cvc5", "reference")
        self.z3 = solver_spec("z3", "reference")
        self.yices = solver_spec("yices", "diagnostic")
        self.axiom = solver_spec("axiom", "candidate")
        self.references = (self.cvc5, self.z3)
        self.oracle = harness.StrictOracle({"cvc5": self.cvc5, "z3": self.z3})

    def evaluation(self, runner):
        references = tuple(runner(spec, self.case) for spec in self.references)
        diagnostic = runner(self.yices, self.case)
        candidate = runner(self.axiom, self.case)
        return harness.classify_evaluation(self.oracle, references, candidate, (diagnostic,))

    def test_case_identity_binds_generator_version_and_exact_bytes(self):
        same = harness.FuzzCase.from_record(self.case.record(True), self.case.query)
        self.assertEqual(same.case_id, self.case.case_id)
        self.assertEqual(same.record(True)["query_base64"], "KGNoZWNrLXNhdCkK")
        changed_plan = replace(self.plan, generator=harness.GeneratorIdentity("qf_uf", "2"))
        changed = harness.FuzzCase.create(changed_plan, self.case.query)
        self.assertNotEqual(changed.case_id, self.case.case_id)
        with self.assertRaisesRegex(ValueError, "query hash"):
            replace(self.case, query=b"(assert false)\n")

        metamorph = harness.MetamorphIdentity.create(
            "double-negation", "1", parameters={"assertion": 0})
        pair = harness.MetamorphicCase.create(self.case, metamorph, b"(assert (not (not true)))\n")
        self.assertNotEqual(pair.case_id, self.case.case_id)
        self.assertEqual(pair.record(True)["metamorph"]["relation"], "same-status")

    def test_qualified_oracle_requires_two_clean_pinned_agreements(self):
        clean = self.evaluation(FakeRunner())
        self.assertEqual((clean.classification, clean.expected, clean.observed),
                         ("clean", "sat", "sat"))
        self.assertEqual(clean.diagnostics[0].logical, "unsat")

        cases = [
            (FakeRunner(split=True), "reference_split"),
            (FakeRunner(reference_status={"cvc5": "timeout"}), "reference_timeout"),
            (FakeRunner(reference_status={"z3": "crash"}), "reference_crash"),
            (FakeRunner(reference_status={"z3": "malformed"}), "reference_error"),
            (FakeRunner(candidate_status="timeout"), "candidate_timeout"),
            (FakeRunner(candidate_status="crash"), "candidate_crash"),
        ]
        for runner, expected in cases:
            with self.subTest(expected=expected):
                self.assertEqual(self.evaluation(runner).classification, expected)

        disagreement_case = harness.FuzzCase.create(
            replace(self.plan, index=4),
            b"(declare-const a Bool)\n" + MARKER + b"\n(check-sat)\n")
        runner = FakeRunner()
        references = tuple(runner(spec, disagreement_case) for spec in self.references)
        candidate = runner(self.axiom, disagreement_case)
        classified = harness.classify_evaluation(self.oracle, references, candidate)
        self.assertEqual((classified.classification, classified.expected, classified.observed),
                         ("disagreement", "sat", "unsat"))

        wrong_pin = replace(references[0], binary_sha256="0" * 64)
        classified = harness.classify_evaluation(
            self.oracle, (wrong_pin, references[1]), candidate)
        self.assertEqual(classified.classification, "reference_identity_error")
        unknown = harness.OutcomeRecord.fake(self.cvc5, logical="unknown")
        classified = harness.classify_evaluation(
            self.oracle, (unknown, references[1]), candidate)
        self.assertEqual(classified.classification, "reference_inconclusive")
        candidate_unknown = harness.OutcomeRecord.fake(self.axiom, logical="unknown")
        classified = harness.classify_evaluation(
            self.oracle, references, candidate_unknown)
        self.assertEqual(classified.classification, "candidate_inconclusive")

        base = clean
        metamorphic_case = harness.FuzzCase.create(
            replace(self.plan, index=5),
            b"(declare-const a Bool)\n" + MARKER + b"\n(check-sat)\n")
        runner = FakeRunner()
        derived = harness.classify_evaluation(
            self.oracle, tuple(runner(spec, metamorphic_case) for spec in self.references),
            runner(self.axiom, metamorphic_case))
        relation = harness.classify_metamorphic(
            harness.MetamorphIdentity.create("assertion-permutation", "1"), base, derived)
        self.assertEqual(relation.classification, "metamorphic_disagreement")

    def test_qualified_reference_definitions_come_from_fleet_fixture(self):
        specs = harness.qualified_reference_specs({"cvc5": "/fleet/cvc5", "z3": "/fleet/z3"})
        fixture = json.loads(harness.FLEET_PATH.read_text())
        self.assertEqual(set(specs), {"cvc5", "z3"})
        for name in harness.REQUIRED_REFERENCES:
            self.assertEqual(specs[name].binary_sha256, fixture[name]["binary_sha256"])
            self.assertEqual(specs[name].config_sha256,
                             harness.sha256_bytes(harness.canonical_json(fixture[name])))
            self.assertEqual(specs[name].role, "reference")

    def test_reference_campaign_failures_record_one_candidate_and_adjudication(self):
        cases = (
            (FakeRunner(split=True), "reference_split"),
            (FakeRunner(reference_status={"cvc5": "timeout"}), "reference_timeout"),
            (FakeRunner(reference_status={"z3": "crash"}), "reference_crash"),
            (FakeRunner(reference_status={"z3": "malformed"}), "reference_error"),
        )
        for runner, classification in cases:
            with self.subTest(classification=classification), tempfile.TemporaryDirectory() as root:
                schedule = harness.CaseSchedule(
                    logic="QF_UF", generator=self.generator, seed=7, profile="small", count=1)
                campaign = harness.Campaign(
                    schedule=schedule,
                    generator=lambda plan: harness.FuzzCase.create(plan, self.case.query),
                    runner=runner, oracle=self.oracle, references=self.references,
                    candidate=self.axiom, output=root)
                result = campaign.run()
                self.assertFalse(result.success)
                self.assertEqual(result.counts, {classification: 1})
                self.assertEqual([name for name, _ in runner.queries].count("axiom"), 1)
                bundle, = result.bundles
                receipt = json.loads((bundle / "receipt.json").read_text())
                for key in ("original_evaluation", "minimized_evaluation"):
                    self.assertIsNone(receipt[key]["expected"])
                    self.assertIsNone(receipt[key]["observed"])
                    self.assertEqual(receipt[key]["candidate"]["logical"], "sat")
                intake = json.loads((bundle / "p0-intake.json").read_text())
                self.assertEqual(intake["priority"], "P3")
                self.assertTrue(intake["title"].startswith(f"Adjudicate {classification} "))
                self.assertEqual(intake["candidate"]["logical"], "sat")

    def test_reference_metamorphic_intake_is_adjudication(self):
        evaluation = self.evaluation(FakeRunner(split=True))
        for classification in ("reference_metamorphic_split",
                               "double-negation:reference-disagreement"):
            with self.subTest(classification=classification), tempfile.TemporaryDirectory() as root:
                evaluation = replace(evaluation, classification=classification)
                bundle = harness.EvidenceStore(root).failure(
                    self.case, evaluation, self.case.query, evaluation)
                intake = json.loads((bundle / "p0-intake.json").read_text())
                self.assertEqual(intake["priority"], "P3")
                self.assertTrue(intake["title"].startswith("Adjudicate "))

    @unittest.skipUnless(sys.platform == "linux", "Linux process-group supervision")
    def test_timeout_stops_owned_descendants_and_retains_partial_output(self):
        binary = str(Path(sys.executable).resolve())
        script = ("import subprocess,sys,time; "
                  "child=subprocess.Popen([sys.executable,'-c','import time; time.sleep(60)'],"
                  "stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); "
                  "print(child.pid,flush=True); time.sleep(60)")
        spec = harness.SolverSpec.create("nested", "candidate", binary, {
            "binary_sha256": harness.sha256_file(binary),
            "arguments": ["-c", script, "{input}"], "source": "nested timeout fixture"})
        outcome = harness.SubprocessRunner(1.0)(spec, self.case)
        self.assertEqual(outcome.status, "timeout")
        pid = int(outcome.stdout.strip())
        state_path = Path(f"/proc/{pid}/stat")

        def running():
            try:
                return state_path.read_text().rpartition(")")[2].split()[0] not in {"Z", "X", "x"}
            except (FileNotFoundError, ProcessLookupError):
                return False

        try:
            until = time.monotonic() + 1.0
            while running() and time.monotonic() < until:
                time.sleep(0.01)
            self.assertFalse(running(), f"owned descendant {pid} survived timeout")
        finally:
            if running():
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    def timeout_with_process_states(self, states, *, kill_error=None):
        outcome = harness.OutcomeRecord.fake(self.axiom, status="timeout", logical=None,
                                             stdout=b"424242\n", returncode=None)
        observations = [f"424242 (nested) {state} 1 2 3" for state in states]
        with mock.patch.object(harness, "SubprocessRunner") as runner, \
                mock.patch.object(Path, "read_text", autospec=True, side_effect=observations) as reads, \
                mock.patch.object(os, "kill", side_effect=kill_error) as kill, \
                mock.patch.object(time, "monotonic", side_effect=(0.0, 2.0)):
            runner.return_value.return_value = outcome
            self.test_timeout_stops_owned_descendants_and_retains_partial_output()
            runner.assert_called_once_with(1.0)
            self.assertEqual(reads.call_args_list, [mock.call(Path("/proc/424242/stat"))] * 3)
        return kill

    def test_timeout_check_treats_zombie_and_dead_process_states_as_stopped(self):
        for state in ("Z", "X", "x"):
            with self.subTest(state=state):
                kill = self.timeout_with_process_states((state, state, state))
                kill.assert_not_called()

    def test_timeout_cleanup_allows_exit_after_last_proc_observation(self):
        kill = self.timeout_with_process_states(("Z", "Z", "R"), kill_error=ProcessLookupError())
        kill.assert_called_once_with(424242, signal.SIGKILL)

    def test_timeout_check_still_refuses_a_live_descendant(self):
        with self.assertRaisesRegex(AssertionError, "owned descendant 424242 survived timeout"):
            self.timeout_with_process_states(("R", "R", "R"))

    def test_timeout_cleanup_does_not_hide_permission_errors(self):
        with self.assertRaises(PermissionError):
            self.timeout_with_process_states(("Z", "Z", "R"), kill_error=PermissionError())

    def test_subprocess_runner_pins_binary_and_retains_exact_raw_output(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            binary = root / "solver"
            binary.write_text(f"#!{sys.executable}\nprint('sat')\n")
            binary.chmod(0o755)
            definition = {"binary_sha256": harness.sha256_file(binary),
                          "arguments": ["{input}"], "source": "unit test executable"}
            spec = harness.SolverSpec.create("cvc5", "reference", str(binary), definition)
            outcome = harness.SubprocessRunner(1.0, root)(spec, self.case)
            self.assertEqual((outcome.status, outcome.logical, outcome.stdout, outcome.stderr),
                             ("completed", "sat", b"sat\n", b""))
            retained = outcome.record(True)
            self.assertEqual(harness.decode_saved_raw(retained), (b"sat\n", b""))

            binary.write_text(f"#!{sys.executable}\nprint('unsat')\n")
            binary.chmod(0o755)
            drift = harness.SubprocessRunner(1.0, root)(spec, self.case)
            self.assertEqual((drift.status, drift.logical), ("pin_drift", None))

    def test_million_case_schedule_is_lazy_bounded_and_deterministic(self):
        schedule = harness.CaseSchedule(logic="QF_UF", generator=self.generator, seed=11,
                                        profile="mixed", count=1_000_001, shard_size=10_000)
        plans = schedule.plans()
        self.assertIs(iter(plans), plans)
        self.assertEqual(next(plans).index, 0)
        self.assertEqual(schedule.plan_at(1_000_000).index, 1_000_000)
        self.assertEqual(len(schedule), 1_000_001)
        shards = schedule.shards()
        first = next(shards)
        self.assertEqual((first.number, first.start, first.stop), (0, 0, 10_000))
        duplicate = next(harness.CaseSchedule(
            logic="QF_UF", generator=self.generator, seed=11, profile="mixed",
            count=1_000_001, shard_size=10_000).shards())
        self.assertEqual(first.shard_sha256, duplicate.shard_sha256)

        lock = threading.Lock()
        active = 0
        high_water = 0

        def work(value):
            nonlocal active, high_water
            with lock:
                active += 1
                high_water = max(high_water, active)
            time.sleep(0.005)
            with lock:
                active -= 1
            return value

        self.assertEqual(sorted(harness.bounded_map(work, range(20), 3)), list(range(20)))
        self.assertLessEqual(high_water, 3)

        ordered = list(harness.bounded_ordered_map(
            lambda value: (time.sleep((3 - value % 3) * 0.001), value)[1],
            range(20), 3))
        self.assertEqual(ordered, list(range(20)))

    def test_previous_validation_policy_ledger_is_not_resumed(self):
        def schedule():
            return harness.CaseSchedule(logic="QF_UF", generator=self.generator,
                                        seed=3, profile="small", count=1)

        def generate(plan):
            return harness.FuzzCase.create(plan, b"(check-sat)\n")

        with tempfile.TemporaryDirectory() as temporary:
            with mock.patch.object(harness, "HARNESS_VERSION", "1"):
                previous_schedule = schedule()
            previous = harness.Campaign(
                schedule=previous_schedule, generator=generate, runner=FakeRunner(),
                oracle=self.oracle, references=self.references, candidate=self.axiom,
                output=temporary)
            self.assertTrue(previous.run().success)
            current = harness.Campaign(
                schedule=schedule(), generator=generate, runner=FakeRunner(),
                oracle=self.oracle, references=self.references, candidate=self.axiom,
                output=temporary)
            with self.assertRaisesRegex(ValueError, "ledger schedule differs"):
                current.run()

    def test_retention_is_compact_and_campaign_resumes(self):
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            schedule = harness.CaseSchedule(logic="QF_UF", generator=self.generator, seed=3,
                                            profile="small", count=3, shard_size=2)
            generated = []

            def generate(plan):
                generated.append(plan.index)
                return harness.FuzzCase.create(plan, f"; {plan.index}\n(check-sat)\n".encode())

            first = harness.Campaign(
                schedule=schedule, generator=generate, runner=FakeRunner(), oracle=self.oracle,
                references=self.references, candidate=self.axiom, output=output,
                retention=harness.RetentionPolicy(audit_every=2)).run(limit=1)
            self.assertEqual((first.completed, first.next_index, first.success), (1, 1, False))
            second = harness.Campaign(
                schedule=schedule, generator=generate, runner=FakeRunner(), oracle=self.oracle,
                references=self.references, candidate=self.axiom, output=output,
                retention=harness.RetentionPolicy(audit_every=2)).run()
            self.assertEqual((second.completed, second.next_index, second.success), (2, 3, True))
            self.assertEqual(generated, [0, 1, 2])
            rows = [json.loads(line) for line in (output / "cases.jsonl").read_text().splitlines()]
            self.assertEqual(len(rows), 3)
            self.assertEqual([row["retained"] for row in rows], ["audit", None, "audit"])
            self.assertTrue(all("query_base64" not in row for row in rows))
            self.assertTrue(all("stdout_base64" not in outcome
                                for row in rows for outcome in row["outcomes"]))
            audits = list((output / "audits").iterdir())
            self.assertEqual(len(audits), 2)
            self.assertTrue(all((path / "query.smt2").is_file() for path in audits))

    def test_injected_disagreement_shrinks_bundles_and_replays_saved_bytes(self):
        original = (FIXTURES / "injected-disagreement.smt2").read_bytes()
        expected_minimum = (FIXTURES / "injected-disagreement.min.smt2").read_bytes()
        expected = json.loads((FIXTURES / "injected-disagreement.expected.json").read_text())
        plan = harness.PlannedCase("QF_UF", self.generator, 101, 0, "small")
        schedule = harness.CaseSchedule(logic="QF_UF", generator=self.generator, seed=101,
                                        profile="small", count=1)
        generated = 0

        def generate(generated_plan):
            nonlocal generated
            generated += 1
            return harness.FuzzCase.create(generated_plan, original)

        def shrink(query, interesting):
            return fuzz_qf_uf.shrink_bytes(query, interesting, budget=5.0)

        with tempfile.TemporaryDirectory() as temporary:
            runner = FakeRunner()
            campaign = harness.Campaign(
                schedule=schedule, generator=generate, runner=runner, oracle=self.oracle,
                references=self.references, candidate=self.axiom, diagnostics=(self.yices,),
                output=temporary, shrinker=shrink)
            result = campaign.run()
            self.assertEqual((result.success, result.exit_code, result.counts),
                             (False, 1, {"disagreement": 1}))
            self.assertEqual(generated, 1)
            self.assertEqual(len(result.bundles), 1)
            bundle = result.bundles[0]
            self.assertEqual((bundle / "original.smt2").read_bytes(), original)
            self.assertEqual((bundle / "minimized.smt2").read_bytes(), expected_minimum)

            receipt = json.loads((bundle / "receipt.json").read_text())
            intake = json.loads((bundle / "p0-intake.json").read_text())
            actual = {
                "failure_class": receipt["reproducer"]["failure_class"],
                "original_sha256": receipt["reproducer"]["original"]["sha256"],
                "minimized_sha256": receipt["reproducer"]["minimized"]["sha256"],
                "references": {row["solver_id"]: row["logical"] for row in
                               receipt["minimized_evaluation"]["references"]},
                "candidate": {"solver_id": receipt["minimized_evaluation"]["candidate"]["solver_id"],
                              "logical": receipt["minimized_evaluation"]["candidate"]["logical"]},
            }
            expected_core = {
                "failure_class": expected["failure_class"],
                "original_sha256": expected["original_sha256"],
                "minimized_sha256": expected["minimized_sha256"],
                "references": {name: row["logical"]
                               for name, row in expected["references"].items()},
                "candidate": {key: expected["candidate"][key]
                              for key in ("solver_id", "logical")},
            }
            self.assertEqual(actual, expected_core)
            self.assertEqual(intake["priority"], "P0")
            self.assertEqual(intake["dedupe_key"], bundle.name)
            self.assertEqual(intake["regression"]["sha256"], expected["minimized_sha256"])
            self.assertIn("triage-to-beads", intake["operator_action"])
            self.assertNotIn("br ", json.dumps(intake))
            ledger = json.loads((Path(temporary) / "cases.jsonl").read_text())
            self.assertEqual(ledger["retained"], "failure")
            self.assertTrue(all("stdout_base64" not in row for row in ledger["outcomes"]))
            self.assertIn("stdout_base64", receipt["minimized_evaluation"]["candidate"])
            raw = harness.decode_saved_raw(receipt["minimized_evaluation"]["candidate"])
            self.assertEqual(raw, (b"unsat\n", b""))

            replay = harness.replay_bundle(bundle, FakeRunner(), self.oracle,
                                           self.references, self.axiom, (self.yices,))
            self.assertEqual((replay.classification, replay.expected, replay.observed),
                             ("disagreement", "sat", "unsat"))

            again = campaign.evidence.failure(
                harness.FuzzCase.create(plan, original),
                harness.classify_evaluation(
                    self.oracle,
                    tuple(FakeRunner()(spec, harness.FuzzCase.create(plan, original))
                          for spec in self.references),
                    FakeRunner()(self.axiom, harness.FuzzCase.create(plan, original))),
                expected_minimum, replay)
            self.assertEqual(again, bundle)
            self.assertEqual(len(list((Path(temporary) / "failures").iterdir())), 1)

    def test_qf_uf_gen_cli_bytes_are_unchanged(self):
        process = subprocess.run(
            [sys.executable, str(HERE / "fuzz_qf_uf.py"), "gen", "--seed", "7", "--index", "3",
             "--profile", "small"], capture_output=True, check=False)
        self.assertEqual(process.returncode, 0, process.stderr.decode())
        self.assertEqual(hashlib.sha256(process.stdout).hexdigest(), CLI_FIXTURE_SHA256)
        self.assertEqual(process.stderr, b"")


if __name__ == "__main__":
    unittest.main()
