import json
import os
from pathlib import Path
import tempfile
import unittest
from dataclasses import replace

import fuzz_certifier as certifier
import fuzz_harness as harness
import fuzz_qf_uf
from test_fuzz_harness import solver_spec


class CertifierTests(unittest.TestCase):
    def setUp(self):
        self.references = tuple(solver_spec(name, "reference")
                                for name in harness.REQUIRED_REFERENCES)
        self.candidate = solver_spec("axiom-certifier", "candidate")
        self.oracle = harness.StrictOracle({s.solver_id: s for s in self.references})

    def outcome(self, fault, result, recovery, logical=None):
        return harness.OutcomeRecord.fake(
            self.candidate, logical=logical,
            stdout=f"test probe ... CERTIFIER_RESULT\t{fault}\t{result}\t{recovery}\nok\n".encode())

    def classify(self, candidate, expected):
        references = tuple(harness.OutcomeRecord.fake(s, logical=expected)
                           for s in self.references)
        return certifier.classify_fault(self.oracle, references, candidate)

    def test_libtest_prefix_and_single_record_are_checked(self):
        raw = self.outcome("clean", "sat", "sat", "sat").stdout
        self.assertEqual(certifier.probe_result(raw), ("clean", "sat", "sat"))
        for bad in (b"running 0 tests\n", raw + raw,
                    raw.replace(b"\tsat\tsat", b"\tinvalid\tsat"),
                    raw.replace(b"\tsat\tsat", b"\tsat\tunknown")):
            with self.subTest(raw=bad), self.assertRaises(ValueError):
                certifier.probe_result(bad)

    def test_rejection_does_not_hide_missing_fault_or_bad_recovery(self):
        for fault in certifier.FAULTS:
            expected = "sat" if fault == "sat-model" else "unsat"
            label = "model-rejected" if expected == "sat" else "unsat-rejected"
            logical = None if expected == "sat" else "unknown"
            candidate = self.outcome(fault, label, expected, logical)
            self.assertEqual(self.classify(candidate, expected).classification,
                             f"injected_{fault}")
            missed = self.outcome(fault, expected, expected, expected)
            self.assertEqual(self.classify(missed, expected).classification, "fault_not_detected")
            opposite = "unsat" if expected == "sat" else "sat"
            broken = self.outcome(fault, label, opposite, logical)
            self.assertEqual(self.classify(broken, expected).classification,
                             "certifier_recovery_disagreement")
            self.assertEqual(self.classify(candidate, opposite).classification,
                             "fault_not_applicable")
            self.assertEqual(self.classify(replace(candidate, status="crash"), expected)
                             .classification, "candidate_crash")

    def test_clean_certificate_rejection_is_inconclusive_not_success(self):
        candidate = self.outcome("clean", "certificate-rejected", "sat", "unknown")
        self.assertEqual(self.classify(candidate, "sat").classification, "candidate_inconclusive")
        references = tuple(harness.OutcomeRecord.fake(s, logical="sat")
                           for s in self.references)
        split = (references[0], replace(references[1], logical="unsat"))
        self.assertEqual(certifier.classify_fault(self.oracle, split, candidate).classification,
                         "reference_split")

    def test_normalization_rejects_wrong_fault_and_diagnostics(self):
        runner = certifier.CertifierRunner(1)
        candidate = replace(self.candidate, environment=(("AXIOM_FUZZ_FAULT", "sat-model"),))
        stdout = self.outcome("sat-model", "model-rejected", "sat").stdout
        self.assertEqual(runner.normalize(candidate, stdout, b""), ("completed", None))
        self.assertEqual(runner.normalize(candidate, stdout, b"panic"), ("malformed", None))
        wrong = self.outcome("clean", "sat", "sat", "sat").stdout
        self.assertEqual(runner.normalize(candidate, wrong, b""), ("malformed", None))

    def test_checked_campaign_executes_and_retains_metamorphic_pairs(self):
        plan = harness.PlannedCase("QF_UF", fuzz_qf_uf.GENERATOR, 1, 0, "small")
        _, script = fuzz_qf_uf.generate(1, 0, "small")
        case = harness.FuzzCase.create(plan, script.encode())
        queries = []

        def runner(spec, query):
            queries.append(query.query)
            return (self.outcome("clean", "sat", "sat", "sat")
                    if spec.role == "candidate" else harness.OutcomeRecord.fake(spec, logical="sat"))

        with tempfile.TemporaryDirectory() as output:
            campaign = certifier.CheckedCampaign(
                schedule=harness.CaseSchedule(logic="QF_UF", generator=fuzz_qf_uf.GENERATOR,
                                               seed=1, count=1, profile="small"),
                generator=lambda _: case, runner=runner, oracle=self.oracle,
                references=self.references, candidate=self.candidate, output=output,
                retention=harness.RetentionPolicy(audit_every=1))
            self.assertTrue(campaign.run().success)
            record = json.loads(next(Path(output).glob("audits/*/receipt.json")).read_text())
            variants = record["evaluation"]["metamorphs"]
            self.assertTrue(variants)
            self.assertEqual(len(queries), 3 * (1 + len(variants)))
            for variant in variants:
                self.assertEqual(variant["relation"]["classification"], "clean")
                self.assertIn("stdout_base64", variant["relation"]["derived"]["candidate"])

    def test_checked_probe_refuses_profiles_that_can_check_more_than_once(self):
        for profile in ("incremental", "fold-core", "fold-full", "fold-args"):
            with self.subTest(profile=profile), tempfile.TemporaryDirectory() as output:
                with self.assertRaisesRegex(ValueError, "single-check profile"):
                    certifier.verify_checked("unused", self.references, output,
                                             seed=1, count=1, profile=profile)
                self.assertEqual(list(Path(output).iterdir()), [])

    def test_metamorphic_failure_replays_through_saved_query_evaluator(self):
        plan = harness.PlannedCase("QF_UF", fuzz_qf_uf.GENERATOR, 1, 0, "small")
        _, script = fuzz_qf_uf.generate(1, 0, "small")
        case = harness.FuzzCase.create(plan, script.encode())
        pair = next(iter(fuzz_qf_uf.metamorphic_cases(case)))

        def runner(spec, query):
            if spec.role == "candidate":
                logical = "unsat" if query.query == pair.derived_query else "sat"
                return self.outcome("clean", "sat", "sat", logical)
            return harness.OutcomeRecord.fake(spec, logical="sat")

        evaluate = lambda query: certifier.evaluate_checked(
            query, runner, self.oracle, self.references, self.candidate)
        with tempfile.TemporaryDirectory() as output:
            evaluation = evaluate(case)
            self.assertTrue(evaluation.failed)
            self.assertIn("metamorphic_disagreement", evaluation.classification)
            bundle = harness.EvidenceStore(output).failure(case, evaluation, case.query, evaluation)
            for original in (True, False):
                replay = harness.replay_bundle(bundle, runner, self.oracle, self.references,
                                               self.candidate, original=original, evaluator=evaluate)
                self.assertEqual(replay.signature, evaluation.signature)

    def test_derived_reference_failure_keeps_adjudication_intake_priority(self):
        plan = harness.PlannedCase("QF_UF", fuzz_qf_uf.GENERATOR, 1, 0, "small")
        _, script = fuzz_qf_uf.generate(1, 0, "small")
        case = harness.FuzzCase.create(plan, script.encode())
        pair = next(iter(fuzz_qf_uf.metamorphic_cases(case)))

        def runner(spec, query):
            if spec.role == "candidate":
                return self.outcome("clean", "sat", "sat", "sat")
            status = "timeout" if query.query == pair.derived_query else "completed"
            return harness.OutcomeRecord.fake(spec, status=status,
                                               logical=None if status == "timeout" else "sat")

        evaluation = certifier.evaluate_checked(case, runner, self.oracle,
                                                self.references, self.candidate)
        self.assertIn(":reference_timeout", evaluation.classification)
        with tempfile.TemporaryDirectory() as output:
            bundle = harness.EvidenceStore(output).failure(case, evaluation, case.query, evaluation)
            self.assertEqual(json.loads((bundle / "p0-intake.json").read_text())["priority"], "P3")

    def test_proposed_bead_is_frozen_without_claiming_filing(self):
        with tempfile.TemporaryDirectory() as output:
            bundle = Path(output) / "bundle"
            bundle.mkdir()
            intake_path = bundle / "p0-intake.json"
            intake_path.write_text(json.dumps({"schema": harness.INTAKE_SCHEMA, "priority": "P0"}))
            proposal = Path(output) / "proposal.md"
            proposal.write_text("Priority: P0\nRepair reproduced defect.\n")
            harness.link_p0_proposal(bundle, proposal)
            harness.link_p0_proposal(bundle, proposal)
            intake = json.loads(intake_path.read_text())
            self.assertNotIn("bead_id", intake)
            self.assertEqual(intake["proposed_bead"]["status"], "proposed")
            saved = bundle / intake["proposed_bead"]["path"]
            self.assertEqual(saved.read_bytes(), proposal.read_bytes())
            self.assertEqual(harness.sha256_file(saved), intake["proposed_bead"]["sha256"])
            proposal.write_text("Changed proposal")
            with self.assertRaisesRegex(ValueError, "another proposal"):
                harness.link_p0_proposal(bundle, proposal)
            harness.link_p0_bead(bundle, "controller-filed-id")
            self.assertEqual(json.loads(intake_path.read_text())["bead_id"], "controller-filed-id")

    @unittest.skipUnless(os.environ.get("AXIOM_CERTIFIER_TEST_BIN"),
                         "set AXIOM_CERTIFIER_TEST_BIN to the cargo lib test executable")
    def test_real_artifact_faults_shrink_replay_and_reject_changed_configuration(self):
        self.check_public_route(os.environ["AXIOM_CERTIFIER_TEST_BIN"])

    @unittest.skipUnless(os.environ.get("AXIOM_CERTIFIER_CLI_TEST_BIN")
                         and os.environ.get("AXIOM_CERTIFIER_CLI_BIN"),
                         "set the CLI probe and CLI executable paths")
    def test_public_cli_faults_shrink_replay_and_reject_changed_configuration(self):
        self.check_public_route(os.environ["AXIOM_CERTIFIER_CLI_TEST_BIN"],
                                os.environ["AXIOM_CERTIFIER_CLI_BIN"])

    @unittest.skipUnless(os.environ.get("AXIOM_CERTIFIER_TEST_BIN")
                         and os.environ.get("AXIOM_CERTIFIER_CLI_TEST_BIN")
                         and os.environ.get("AXIOM_CERTIFIER_CLI_BIN"),
                         "set both public probe executables and the CLI path")
    def test_public_recovery_preserves_defined_assumption_admission(self):
        bindings = {name: fuzz_qf_uf.resolve(name, certifier.REFERENCE_BINARIES[name])
                    for name in harness.REQUIRED_REFERENCES}
        references = tuple(harness.qualified_reference_specs(bindings).values())
        oracle = harness.StrictOracle({s.solver_id: s for s in references})
        runner = certifier.CertifierRunner(10)
        routes = [(os.environ["AXIOM_CERTIFIER_TEST_BIN"], None),
                  (os.environ["AXIOM_CERTIFIER_CLI_TEST_BIN"], os.environ["AXIOM_CERTIFIER_CLI_BIN"])]
        for binary, cli in routes:
            for value in ("true", "false"):
                with self.subTest(route="cli" if cli else "session", value=value):
                    case = harness.FuzzCase.create(
                        harness.PlannedCase("QF_UF", certifier.GENERATOR, 1, 0, "clean"),
                        f"(define-fun alias () Bool {value})(check-sat-assuming (alias))".encode())
                    evaluation = certifier.classify_fault(
                        oracle, tuple(runner(spec, case) for spec in references),
                        runner(certifier.probe_spec(binary, "clean", cli), case))
                    self.assertEqual(evaluation.classification, "clean")
                    self.assertEqual(evaluation.expected, "sat" if value == "true" else "unsat")

    def check_public_route(self, binary, cli_binary=None):
        bindings = {name: fuzz_qf_uf.resolve(name, certifier.REFERENCE_BINARIES[name])
                    for name in harness.REQUIRED_REFERENCES}
        references = tuple(harness.qualified_reference_specs(bindings).values())
        with tempfile.TemporaryDirectory() as output:
            reports = certifier.fault_demo(binary, references, output, shrink_budget=5.0, cli_binary=cli_binary)
            self.assertEqual(len(reports), len(certifier.FAULTS))
            proposal = Path(output) / "proposal.txt"
            proposal.write_text("P0 synthetic fixture only; controller owns filing.\n")
            demo = certifier.disagreement_demo(binary, references, Path(output) / "disagreement",
                                               proposal, shrink_budget=5.0, cli_binary=cli_binary)
            self.assertLess(demo["minimized_size"], demo["original_size"])
            intake = json.loads((Path(demo["bundle"]) / "p0-intake.json").read_text())
            self.assertEqual(intake["failure_class"], "disagreement")
            self.assertEqual(intake["proposed_bead"]["status"], "proposed")
            self.assertNotIn("bead_id", intake)

            if cli_binary is not None:
                saved_candidate = certifier.probe_spec(binary, "clean", cli_binary)
                bad_environment = dict(saved_candidate.environment)
                bad_environment["AXIOM_FUZZ_CLI_SHA256"] = "0" * 64
                drifted = replace(saved_candidate, environment=tuple(sorted(bad_environment.items())))
                case = harness.FuzzCase.create(
                    harness.PlannedCase("QF_UF", certifier.GENERATOR, 1, 0, "clean"),
                    b"(assert true)(check-sat)")
                self.assertEqual(certifier.CertifierRunner(10, output)(drifted, case).status,
                                 "pin_drift")

            oracle = harness.StrictOracle({s.solver_id: s for s in references})
            runner = certifier.CertifierRunner(10, output)
            for report in reports:
                self.assertLess(report["minimized_size"], report["original_size"])
                bundle = Path(report["bundle"])
                receipt = json.loads((bundle / "receipt.json").read_text())
                candidate = certifier.probe_spec(binary, report["fault"], cli_binary)
                for original in (True, False):
                    replay = certifier.replay_fault(bundle, runner, oracle, references, candidate,
                                                    original=original)
                    self.assertEqual(replay.signature, receipt["reproducer"]["failure_signature"])
                wrong = certifier.probe_spec(binary, "clean", cli_binary)
                with self.assertRaisesRegex(ValueError, "configuration differs"):
                    certifier.replay_fault(bundle, runner, oracle, references, wrong)
                minimized = bundle / "minimized.smt2"
                minimized.write_bytes(minimized.read_bytes() + b"\n")
                with self.assertRaisesRegex(ValueError, "minimized bytes differ"):
                    certifier.replay_fault(bundle, runner, oracle, references, candidate)


if __name__ == "__main__":
    unittest.main()
