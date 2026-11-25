#!/usr/bin/env python3
"""Exercise public certifier routes with test-only artifact faults through the shared fuzz harness."""

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import sys
import tempfile

import fuzz_harness as harness
import fuzz_qf_uf
import qbench

REFERENCE_BINARIES = harness.default_reference_binaries(qbench.DATA, qbench.REFERENCE_BINARIES)


TEST_NAME = "session::tests::certify_tests::fuzz_certifier_artifact_input"
CLI_TEST_NAME = "fuzz_certifier_cli_input"
GENERATOR = harness.GeneratorIdentity("certifier-artifact", "1")
FIXTURES = Path(__file__).with_name("fixtures") / "fuzz/certifier"
FAULTS = ("sat-model", "unsat-dropped-edge", "unsat-wrong-argument", "unsat-stale-literal")
RESULT_PREFIX = "CERTIFIER_RESULT\t"


def probe_result(stdout):
    """Decode the private Rust probe's single result record."""
    records = [line.partition(RESULT_PREFIX)[2].split("\t")
               for line in stdout.decode("utf-8", "strict").splitlines()
               if RESULT_PREFIX in line]
    harness._require(len(records) == 1 and len(records[0]) == 3,
                     "probe must emit exactly one result record")
    fault, result, recovery = records[0]
    harness._require(fault in (*FAULTS, "clean"), "probe fault differs")
    harness._require(result in ("model-rejected", "unsat-rejected", "certificate-rejected", "sat", "unsat"),
                     "probe result differs")
    harness._require(recovery in harness.DECIDED, "probe recovery is undecided")
    return fault, result, recovery


def probe_spec(test_binary, fault, cli_binary=None):
    """Bind one private fault to the exact Rust test executable."""
    harness._require(fault in (*FAULTS, "clean"), "unsupported certifier fault")
    binary = Path(test_binary).resolve()
    environment = {"AXIOM_FUZZ_INPUT": "{input}", "AXIOM_FUZZ_FAULT": fault}
    if cli_binary is not None:
        cli = Path(cli_binary).resolve()
        environment.update({"AXIOM_FUZZ_CLI": str(cli),
                            "AXIOM_FUZZ_CLI_SHA256": harness.sha256_file(cli)})
    definition = {"binary_sha256": harness.sha256_file(binary),
                  "arguments": ["--ignored", "--exact", CLI_TEST_NAME if cli_binary else TEST_NAME, "--nocapture",
                                "--test-threads=1"],
                  "environment": environment,
                  "source": "public CLI probe" if cli_binary else "public Session probe"}
    return harness.SolverSpec.create("axiom-certifier", "candidate", str(binary), definition)


class CertifierRunner(harness.SubprocessRunner):
    def __call__(self, spec, case):
        environment = dict(spec.environment)
        child = environment.get("AXIOM_FUZZ_CLI")
        if child is not None and harness.sha256_file(child) != environment["AXIOM_FUZZ_CLI_SHA256"]:
            return self._without_launch(spec, "pin_drift")
        outcome = super().__call__(spec, case)
        if child is not None and harness.sha256_file(child) != environment["AXIOM_FUZZ_CLI_SHA256"]:
            return replace(outcome, status="pin_drift", logical=None)
        return outcome

    def normalize(self, spec, stdout, stderr):
        if spec.role != "candidate":
            return super().normalize(spec, stdout, stderr)
        try:
            fault, result, _ = probe_result(stdout)
            harness._require(not stderr, "probe emitted diagnostics")
            harness._require(fault == dict(spec.environment)["AXIOM_FUZZ_FAULT"],
                             "probe executed another fault")
        except (ValueError, UnicodeError):
            return "malformed", None
        logical = {"model-rejected": None, "unsat-rejected": "unknown",
                   "certificate-rejected": "unknown"}.get(result, result)
        return "completed", logical


def classify_fault(oracle, references, candidate, diagnostics=()):
    """Preserve oracle agreement, exact artifact rejection, and successful recovery."""
    evaluation = harness.classify_evaluation(oracle, references, candidate, diagnostics)
    if evaluation.expected is None or candidate.status != "completed":
        return evaluation
    fault, result, recovery = probe_result(candidate.stdout)
    if fault == "clean":
        return evaluation if recovery == evaluation.expected else replace(
            evaluation, classification="certifier_recovery_disagreement")
    expected = "sat" if fault == "sat-model" else "unsat"
    rejected = "model-rejected" if fault == "sat-model" else "unsat-rejected"
    if evaluation.expected != expected:
        return replace(evaluation, classification="fault_not_applicable")
    if recovery != expected:
        return replace(evaluation, classification="certifier_recovery_disagreement")
    if result != rejected:
        return replace(evaluation, classification="fault_not_detected")
    return replace(evaluation, classification=f"injected_{fault}")


class FaultCampaign(harness.Campaign):
    def evaluate(self, case):
        references = tuple(self.runner(spec, case) for spec in self.references)
        candidate = self.runner(self.candidate, case)
        return classify_fault(self.oracle, references, candidate)


@dataclass(frozen=True)
class CheckedEvaluation(harness.CaseEvaluation):
    metamorphs: tuple = ()

    def record(self, include_raw=False):
        record = super().record(include_raw)
        record["metamorphs"] = [
            {"case": pair.record(include_raw), "relation": relation.record(include_raw)}
            for pair, relation in self.metamorphs]
        return record


def evaluate_checked(case, runner, oracle, references, candidate):
    """Check a saved query and its deterministic same-status transformations."""
    def evaluate(query):
        return classify_fault(oracle, tuple(runner(s, query) for s in references),
                              runner(candidate, query))

    base = evaluate(case)
    variants = []
    if base.failed:
        return base
    for pair in fuzz_qf_uf.metamorphic_cases(case):
        plan = harness.PlannedCase(case.logic, case.generator, case.seed,
                                   case.index, case.profile)
        derived = evaluate(harness.FuzzCase.create(plan, pair.derived_query))
        relation = harness.classify_metamorphic(pair.metamorph, base, derived)
        variants.append((pair, relation))
        if relation.failed:
            classification = (derived.classification if derived.expected is None
                              else relation.classification)
            return CheckedEvaluation(
                f"{pair.metamorph.name}:{classification}",
                derived.expected, derived.observed, derived.references, derived.candidate,
                metamorphs=tuple(variants))
    return CheckedEvaluation(base.classification, base.expected, base.observed,
                             base.references, base.candidate, metamorphs=tuple(variants))


class CheckedCampaign(FaultCampaign):
    def evaluate(self, case):
        return evaluate_checked(case, self.runner, self.oracle, self.references, self.candidate)


def verify_checked(test_binary, references, output, *, seed, count, profile, timeout=10.0,
                   jobs=1, shrink_budget=10.0, cli_binary=None):
    """Verify fixed-seed status queries and every applicable registered metamorph."""
    harness._require(profile in fuzz_qf_uf.SINGLE_CHECK_PROFILES,
                     "checked probe requires a single-check profile")
    schedule = harness.CaseSchedule(logic="QF_UF", generator=fuzz_qf_uf.GENERATOR,
                                    seed=seed, count=count, profile=profile)
    oracle = harness.StrictOracle({spec.solver_id: spec for spec in references})

    def generate(plan):
        _, script = fuzz_qf_uf.generate(plan.seed, plan.index, plan.profile)
        commands, truncated = fuzz_qf_uf.parse(script)
        queries = list(fuzz_qf_uf.check_queries(commands))
        harness._require(not truncated and len(queries) == 1, "expected exactly one query")
        return harness.FuzzCase.create(plan, queries[0].encode())

    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="checked-", dir=output) as scratch:
        campaign = CheckedCampaign(
            schedule=schedule, generator=generate, runner=CertifierRunner(timeout, scratch),
            oracle=oracle, references=references, candidate=probe_spec(test_binary, "clean", cli_binary),
            output=output, retention=harness.RetentionPolicy(audit_every=1),
            shrinker=lambda query, interesting: fuzz_qf_uf.shrink_bytes(
                query, interesting, budget=shrink_budget))
        return campaign.run(jobs=jobs)


def replay_fault(bundle, runner, oracle, references, candidate, *, original=False):
    """Replay a fault bundle without changing its executable or injection identity."""
    receipt = json.loads((Path(bundle) / "receipt.json").read_text())
    harness._require(receipt.get("schema") == "axiom-fuzz-failure-bundle-v1",
                     "failure bundle schema differs")
    for key in ("original_evaluation", "minimized_evaluation"):
        saved = receipt[key]["candidate"]
        harness._require((saved["binary_sha256"], saved["config_sha256"]) ==
                         (candidate.binary_sha256, candidate.config_sha256),
                         "saved fault executable or configuration differs")
        saved_references = {(s["solver_id"], s["binary_sha256"], s["config_sha256"])
                            for s in receipt[key]["references"]}
        current_references = {(s.solver_id, s.binary_sha256, s.config_sha256) for s in references}
        harness._require(saved_references == current_references, "saved reference bindings differ")
    evaluator = None
    if receipt["case"]["generator"] == fuzz_qf_uf.GENERATOR.record():
        evaluator = lambda case: evaluate_checked(case, runner, oracle, references, candidate)
    return harness.replay_bundle(bundle, runner, oracle, references, candidate,
                                 original=original, classifier=classify_fault, evaluator=evaluator)


def fault_demo(test_binary, references, output, *, timeout=10.0, shrink_budget=10.0,
               p0_bead=None, p0_proposal=None, cli_binary=None):
    """Detect, reduce, and replay every real artifact fault against qualified references."""
    oracle = harness.StrictOracle({spec.solver_id: spec for spec in references})
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    with tempfile.TemporaryDirectory(prefix="certifier-", dir=output) as scratch:
        runner = CertifierRunner(timeout, scratch)
        for index, fault in enumerate(FAULTS):
            query = (FIXTURES / ("sat-model.smt2" if fault == "sat-model"
                                 else "unsat-euf.smt2")).read_bytes()
            schedule = harness.CaseSchedule(logic="QF_UF", generator=GENERATOR, seed=1,
                                            start=index, count=1, profile=fault)
            case = harness.FuzzCase.create(schedule.plan_at(index), query)
            candidate = probe_spec(test_binary, fault, cli_binary)
            campaign = FaultCampaign(
                schedule=schedule, generator=lambda plan, query=query: harness.FuzzCase.create(
                    plan, query), runner=runner, oracle=oracle, references=references,
                candidate=candidate, output=output / fault,
                shrinker=lambda query, interesting: fuzz_qf_uf.shrink_bytes(
                    query, interesting, budget=shrink_budget))
            clean = classify_fault(oracle, tuple(runner(spec, case) for spec in references),
                                   runner(probe_spec(test_binary, "clean", cli_binary), case))
            harness._require(clean.classification == "clean", f"clean probe failed: {clean.signature}")
            campaign.run()
            rows = [json.loads(line) for line in campaign.ledger.path.read_text().splitlines()]
            harness._require(len(rows) == 1 and rows[0]["classification"] == f"injected_{fault}",
                             f"fault was not detected: {fault}")
            bundle = campaign.output / rows[0]["evidence_path"]
            receipt = json.loads((bundle / "receipt.json").read_text())
            harness._require(receipt["reproducer"]["minimized"]["size"] < len(query),
                             f"fault did not shrink: {fault}")
            for original in (True, False):
                replay = replay_fault(bundle, runner, oracle, references, candidate, original=original)
                harness._require(replay.signature == receipt["reproducer"]["failure_signature"],
                                 f"fault replay changed: {fault}, original={original}")
            if p0_bead is not None:
                harness.link_p0_bead(bundle, p0_bead)
            if p0_proposal is not None:
                harness.link_p0_proposal(bundle, p0_proposal)
            reports.append({"fault": fault, "bundle": str(bundle),
                            "original_size": len(query),
                            "minimized_size": receipt["reproducer"]["minimized"]["size"],
                            "original_and_minimized_replay": "pass",
                            "p0_bead": p0_bead,
                            "p0_proposal": "p0-proposal.md" if p0_proposal else None})
    return reports



def disagreement_demo(test_binary, references, output, proposal, *, timeout=10.0,
                      shrink_budget=10.0, cli_binary=None):
    """Demonstrate intake with a deliberately altered normalized answer after real checking."""
    marker = b"(assert (= a a))"
    query = (FIXTURES.parent / "qf_uf/injected-disagreement.smt2").read_bytes()
    base = probe_spec(test_binary, "clean", cli_binary)
    definition = {"binary_sha256": base.binary_sha256, "arguments": list(base.arguments),
                  "environment": dict(base.environment),
                  "source": "test-only normalized answer corruption fixture v1",
                  "normalized_fault": {"marker_hex": marker.hex(), "answer": "unsat"}}
    candidate = harness.SolverSpec.create("axiom-answer-fixture", "candidate", base.binary, definition)
    oracle = harness.StrictOracle({spec.solver_id: spec for spec in references})
    schedule = harness.CaseSchedule(logic="QF_UF", generator=GENERATOR, seed=1, count=1,
                                    profile="normalized-disagreement")
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="disagreement-", dir=output) as scratch:
        subprocess_runner = CertifierRunner(timeout, scratch)

        def runner(spec, case):
            outcome = subprocess_runner(spec, case)
            if spec.role == "candidate" and marker in case.query \
                    and outcome.status == "completed" and outcome.logical == "sat":
                return replace(outcome, logical="unsat", stdout=outcome.stdout +
                               b"HARNESS_NORMALIZED_FAULT\tunsat\n")
            return outcome

        campaign = harness.Campaign(
            schedule=schedule, generator=lambda plan: harness.FuzzCase.create(plan, query),
            runner=runner, oracle=oracle, references=references, candidate=candidate, output=output,
            shrinker=lambda query, interesting: fuzz_qf_uf.shrink_bytes(
                query, interesting, budget=shrink_budget))
        campaign.run()
        row = json.loads(campaign.ledger.path.read_text())
        harness._require(row["classification"] == "disagreement", "demo disagreement absent")
        bundle = output / row["evidence_path"]
        receipt = json.loads((bundle / "receipt.json").read_text())
        harness._require(receipt["reproducer"]["minimized"]["size"] < len(query),
                         "demo disagreement did not shrink")
        for original in (True, False):
            replay = harness.replay_bundle(bundle, runner, oracle, references, candidate,
                                          original=original)
            harness._require(replay.signature == receipt["reproducer"]["failure_signature"],
                             "demo disagreement replay changed")
        harness.link_p0_proposal(bundle, proposal)
        return {"bundle": str(bundle), "original_size": len(query),
                "minimized_size": receipt["reproducer"]["minimized"]["size"],
                "original_and_minimized_replay": "pass", "proposed_bead": "p0-proposal.md",
                "synthetic_normalized_answer_fault": True}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    demo = subparsers.add_parser("fault-demo")
    replay = subparsers.add_parser("replay")
    verify = subparsers.add_parser("verify")
    for command in (demo, replay, verify):
        command.add_argument("--test-bin", required=True, help="Session or CLI probe test executable")
        command.add_argument("--cli-bin", help="pinned test-hook CLI; requires the CLI probe executable")
        command.add_argument("--cvc5", default=REFERENCE_BINARIES["cvc5"])
        command.add_argument("--z3", default=REFERENCE_BINARIES["z3"])
        command.add_argument("--reference-fleet", type=Path, default=harness.FLEET_PATH,
                            help="JSON declaration pinning required reference binaries and configurations")
        command.add_argument("--timeout", type=float, default=10.0)
    verify.add_argument("--out", type=Path, required=True)
    verify.add_argument("--seed", type=int, default=1)
    verify.add_argument("--cases", type=int, required=True)
    verify.add_argument("--profile", choices=fuzz_qf_uf.SINGLE_CHECK_PROFILES, default="small")
    verify.add_argument("--jobs", type=int, default=1)
    demo.add_argument("--out", type=Path, required=True)
    demo.add_argument("--shrink-budget", type=float, default=10.0)
    demo.add_argument("--p0-proposal", type=Path, help="proposed P0 text; never claims filing")
    demo.add_argument("--p0-bead", help="actual controller-filed P0 bead ID; never creates a bead")
    replay.add_argument("bundles", nargs="+", type=Path)
    link = subparsers.add_parser("link-bead")
    link.add_argument("bundle", type=Path)
    link.add_argument("bead_id")
    args = parser.parse_args(argv)
    if args.command == "link-bead":
        harness.link_p0_bead(args.bundle, args.bead_id)
        return 0
    bindings = {name: fuzz_qf_uf.resolve(name, getattr(args, name))
                for name in harness.REQUIRED_REFERENCES}
    references = tuple(harness.qualified_reference_specs(bindings, fleet_path=args.reference_fleet).values())
    oracle = harness.StrictOracle({spec.solver_id: spec for spec in references})
    if args.command == "verify":
        result = verify_checked(args.test_bin, references, args.out, seed=args.seed,
                                count=args.cases, profile=args.profile, timeout=args.timeout,
                                jobs=args.jobs, cli_binary=args.cli_bin)
        print(json.dumps({"completed": result.completed, "counts": result.counts,
                          "next_index": result.next_index, "success": result.success}))
        return result.exit_code
    if args.command == "fault-demo":
        print(json.dumps(fault_demo(args.test_bin, references, args.out, timeout=args.timeout,
                                   shrink_budget=args.shrink_budget, p0_bead=args.p0_bead,
                                   p0_proposal=args.p0_proposal, cli_binary=args.cli_bin), indent=2))
    else:
        with tempfile.TemporaryDirectory(prefix="certifier-replay-") as scratch:
            runner = CertifierRunner(args.timeout, scratch)
            for bundle in args.bundles:
                receipt = json.loads((bundle / "receipt.json").read_text())
                fault = receipt["original_evaluation"]["candidate"]["environment"]["AXIOM_FUZZ_FAULT"]
                candidate = probe_spec(args.test_bin, fault, args.cli_bin)
                for original in (True, False):
                    result = replay_fault(bundle, runner, oracle, references, candidate,
                                          original=original)
                    harness._require(result.signature == receipt["reproducer"]["failure_signature"],
                                     f"replay changed: {bundle}")
                print(f"PASS {fault}: original and minimized {bundle}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
