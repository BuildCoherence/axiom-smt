import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

import fuzz_harness as harness
import fuzz_qf_uf as qf_uf


HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures/fuzz/qf_uf"
CLI_FIXTURE_SHA256 = "4c3eab1a398ac9807717280393f564451fc149a9be9c621f3839ed20635a3fe1"
# Digest of seed 846's first 100 query hashes under each profile that predates the fold profiles.
EARLIER_STREAM_SHA256 = {
    "small": "119531dc8504b76d91f63140cd286bea1881e7b4a26c2ccf3af36c91364bfabe",
    "medium": "957e4b2fbaebd03b364dedc8027f0c1b9924f1ab0a2f7c35b92050f4a17aef23",
    "eq-heavy": "ebf8b44078ab80b03a1e40fead039c0805c365b6fd3ad4eb08e078a9b2e75cf4",
    "bool-heavy": "45e9c3114d4d3859e4c222700f911dafd24a7fb8c3d5b998508c8cecdff574dd",
    "incremental": "8c79bd08d7080501214d1e24dbd3c014a12711ca9049563ce6697b5f2f4a5b6d",
    "large": "c3239d3aaa478982a4bdb009a29436956c7c480ba0059102346d4320acf22631",
    "mixed": "0c4c9e1f17d1b829a8d6261c6a953663e7da24145f5ed92a672aefc2219c81f5",
}
FOLD_PATTERNS = {spelling: qf_uf.parse(spelling)[0][0]
                 for spelling in qf_uf.FOLD_SAME + qf_uf.FOLD_NEGATED}


def case(query, *, seed=1, index=0):
    plan = harness.PlannedCase("QF_UF", qf_uf.GENERATOR, seed, index, "small")
    return harness.FuzzCase.create(plan, query.encode())


def boolean_status(query):
    commands, truncated = qf_uf.parse(query.decode())
    if truncated:
        raise AssertionError("truncated test query")
    names = [command[1] for command in commands
             if qf_uf.head(command) == "declare-const" and command[2] == "Bool"]

    def evaluate(term, values):
        if isinstance(term, str):
            if term in ("true", "false"):
                return term == "true"
            return values[term]
        operator = term[0]
        arguments = [evaluate(argument, values) for argument in term[1:]]
        if operator == "not":
            return not arguments[0]
        if operator == "and":
            return all(arguments)
        if operator == "or":
            return any(arguments)
        if operator == "=":
            return all(value == arguments[0] for value in arguments)
        raise AssertionError(f"unsupported test operator {operator}")

    assertions = [command[1] for command in commands if qf_uf.head(command) == "assert"]
    for bits in range(1 << len(names)):
        values = {name: bool(bits & (1 << offset)) for offset, name in enumerate(names)}
        if all(evaluate(assertion, values) for assertion in assertions):
            return "sat"
    return "unsat"


def holes(pattern, term):
    """Returns the subterms of term at the pattern's {x} holes, or None when term does not match."""
    if pattern == "{x}":
        return [term]
    if isinstance(pattern, str) or isinstance(term, str):
        return [] if pattern == term else None
    if len(pattern) != len(term):
        return None
    found = []
    for part, subterm in zip(pattern, term):
        inner = holes(part, subterm)
        if inner is None:
            return None
        found += inner
    return found


def folded_arguments(commands):
    """Yields the spelling of each argument that another application has unspelled in its place."""
    functions = {c[1] for c in commands if qf_uf.head(c) == "declare-fun" and c[2]}
    spelling_macros = {
        c[1] for c in commands if qf_uf.head(c) == "define-fun" and len(c[2]) == 1
        and any(holes(pattern, c[4]) == [c[2][0][0]] for pattern in FOLD_PATTERNS.values())}
    nodes = [node for command in commands for node in qf_uf._walk(command)
             if isinstance(node, list)]
    applications = {qf_uf.dump(node) for node in nodes}
    for node in nodes:
        if qf_uf.head(node) not in functions:
            continue
        for position, argument in enumerate(node[1:], 1):
            unfolded = [(spelling, holes(pattern, argument))
                        for spelling, pattern in FOLD_PATTERNS.items()]
            unfolded = [(spelling, found[0]) for spelling, found in unfolded if found]
            if qf_uf.head(argument) in spelling_macros:
                unfolded.append(("define-fun", argument[1]))
            for spelling, inner in unfolded:
                if qf_uf.dump(node[:position] + [inner] + node[position + 1:]) in applications:
                    yield spelling


def orbit_ranges(commands):
    """Counts disjunctions that equate terms with several constants met only in such equalities."""
    constants = {c[1] for c in commands
                 if (qf_uf.head(c) == "declare-const" and c[2] != "Bool")
                 or (qf_uf.head(c) == "declare-fun" and not c[2] and c[3] != "Bool")}
    nodes = [node for command in commands
             if qf_uf.head(command) in ("assert", "define-fun", "get-value")
             for node in qf_uf._walk(command) if isinstance(node, list)]
    for node in nodes:
        if not (qf_uf.head(node) == "=" and len(node) == 3 and isinstance(node[1], list)):
            constants -= {part for part in node if isinstance(part, str)}

    def ranges(node):
        if qf_uf.head(node) != "or" or any(qf_uf.head(part) != "=" or len(part) != 3
                                           for part in node[1:]):
            return False
        members = {qf_uf.dump(part[2]) for part in node[1:]}
        return len(members) > 1 and members <= constants
    return sum(ranges(node) for node in nodes)


def run(output, *, code=0, timeout=False, solver="solver"):
    stdout = output.encode()
    return qf_uf.Run(output, "", code, timeout, stdout, b"", (solver, "input.smt2"))


class ScriptedEvaluator(qf_uf.Evaluator):
    def __init__(self, answers):
        specs = {}
        for name, role in (("cvc5", "reference"), ("z3", "reference"),
                           ("axiom", "candidate")):
            definition = {"binary_sha256": hashlib.sha256(name.encode()).hexdigest(),
                          "arguments": ["{input}"], "source": "unit test"}
            specs[name] = harness.SolverSpec.create(name, role, f"/{name}", definition)
        super().__init__({name: [name] for name in ("cvc5", "z3", "yices", "axiom")},
                         1.0, None, specs)
        self.answers = answers
        self.launched = []

    def run(self, solver, text):
        self.launched.append((solver, text))
        if isinstance(self.answers[solver], qf_uf.Run):
            return self.answers[solver]
        return run(self.answers[solver] + "\n", solver=solver)


class ReferenceFleetTests(unittest.TestCase):
    def test_injected_models_have_start_mode_configuration_across_reset(self):
        scripts = [
            ("(declare-const p Bool)(assert p)(check-sat)", ["sat"], 1),
            ("(set-option :produce-models true)(declare-const p Bool)(assert p)"
             "(check-sat)(reset)(declare-const q Bool)(assert q)(check-sat)",
             ["sat", "sat"], 2),
            ("(set-option :produce-models true)(declare-const p Bool)(assert p)"
             "(check-sat)(get-value (p))", ["sat"], 1),
        ]
        for script, expected, model_count in scripts:
            with self.subTest(script=script):
                commands, _ = qf_uf.parse(script)
                observed = qf_uf.axiom_commands(commands, expected)
                enabled, start_mode = False, True
                requested = 0
                for command in observed:
                    kind = qf_uf.head(command)
                    if kind == "reset":
                        enabled, start_mode = False, True
                    elif kind == "set-option" and command[1] == ":produce-models":
                        self.assertTrue(start_mode)
                        enabled = command[2] == "true"
                    elif kind == "get-model":
                        self.assertTrue(enabled)
                        requested += 1
                    elif kind not in ("set-option", "set-info", "exit"):
                        start_mode = False
                self.assertEqual(requested, model_count)

    def test_declared_fleet_selects_its_pins_and_rejects_binary_drift(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            binaries = {}
            fleet = {}
            for name in ("axiom", "cvc5", "z3"):
                binary = root / name
                binary.write_text("#!/bin/sh\nexit 0\n" + name)
                binary.chmod(0o700)
                binaries[name] = str(binary)
                if name != "axiom":
                    fleet[name] = {
                        "binary_sha256": harness.sha256_file(binary),
                        "arguments": ["{input}"],
                        "source": "declared test fleet",
                    }
            declaration = root / "fleet.json"
            declaration.write_text(json.dumps(fleet))
            args = argparse.Namespace(
                **binaries, yices=str(root / "absent"),
                reference_fleet=declaration, timeout=1.0)
            with mock.patch("builtins.print"):
                evaluator = qf_uf.make_evaluator(args, directory)
            for name in ("cvc5", "z3"):
                self.assertEqual(evaluator.specs[name].binary_sha256,
                                 fleet[name]["binary_sha256"])
                self.assertEqual(evaluator.specs[name].source, "declared test fleet")
            Path(binaries["z3"]).write_text("changed")
            with self.assertRaisesRegex(SystemExit, "binary hash differs"):
                qf_uf.make_evaluator(args, directory)
            args.reference_fleet = harness.FLEET_PATH
            with self.assertRaisesRegex(SystemExit, "binary hash differs"):
                qf_uf.make_evaluator(args, directory)
            args.reference_fleet = root / "missing.json"
            with self.assertRaises(FileNotFoundError):
                qf_uf.make_evaluator(args, directory)

    def test_solver_commands_accept_explicit_fleet_and_keep_the_default(self):
        commands = (
            ("cmd_fuzz", []),
            ("cmd_campaign", ["campaign", "--cases", "1", "--out", "/unused"]),
            ("cmd_replay", ["replay", "/retained.smt2"]),
        )
        for handler, argv in commands:
            with self.subTest(handler=handler), mock.patch.object(
                    qf_uf, handler, side_effect=lambda args, _scratch: args.reference_fleet):
                self.assertEqual(qf_uf.main(argv), harness.FLEET_PATH)
                self.assertEqual(qf_uf.main(
                    [*argv, "--reference-fleet", "/declared/fleet.json"]),
                    Path("/declared/fleet.json"))


class FleetValidationTests(unittest.TestCase):
    def test_false_sat_reference_cannot_approve_bad_artifacts(self):
        for model in (True, False):
            with self.subTest(model=model):
                evaluator = ScriptedEvaluator(
                    {"cvc5": "sat", "z3": "sat", "axiom": "sat"})
                pending = {
                    "check": 0,
                    "scope": qf_uf.parse("(declare-const a Bool)\n(assert a)\n")[0],
                    "assumptions": [],
                    "model": qf_uf.parse(
                        "((define-fun a () Bool false))")[0][0] if model else None,
                    "values": [] if model else [(["a"], [["a", "false"]])],
                }
                outcome = {"failures": [], "models": 0, "references": ("cvc5", "z3")}

                def planted(solver, _query):
                    return ("sat", "sat\n") if solver == "z3" else ("unsat", "unsat\n")

                with mock.patch.object(evaluator, "verdict", side_effect=planted) as verdict:
                    self.assertTrue(evaluator.validate(pending, outcome))
                self.assertEqual({call.args[0] for call in verdict.call_args_list},
                                 {"cvc5", "z3"})
                self.assertEqual(outcome["failures"][0]["kind"], "reference-disagreement")

    def test_every_adjudicated_sat_requests_a_model(self):
        for tail in ("", "(get-value (a))", "(get-model)", "(get-model)(get-value (a))"):
            with self.subTest(tail=tail):
                commands = qf_uf.parse(
                    "(declare-const a Bool)(assert a)(check-sat)" + tail +
                    "(push 1)(assert (not a))(check-sat)(pop 1)")[0]
                projected = list(qf_uf.axiom_commands(commands, ["sat", "unsat"]))
                self.assertEqual(sum(qf_uf.head(c) == "get-model" for c in projected), 1)
                status_only = list(qf_uf.axiom_commands(commands, []))
                self.assertFalse(any(qf_uf.head(c) in qf_uf.MODEL_QUERIES for c in status_only))

    def test_validation_verdict_rejects_crash_and_extra_output(self):
        for output, code in (("sat\n", 1), ("sat\nsat\n", 0),
                             ('sat\n(error "bad")\n', 0), ("sat\n(", 0)):
            with self.subTest(output=output, code=code):
                evaluator = ScriptedEvaluator({
                    "cvc5": "sat", "z3": run(output, code=code), "axiom": "sat"})
                verdict, _output = evaluator.verdict(
                    "z3", "(declare-const a Bool)\n(assert a)\n(check-sat)\n")
                self.assertNotEqual(verdict, "sat")

    def test_default_fleet_uses_qualified_pins_and_bindings(self):
        import fuzz_certifier
        import fuzz_qf_uflra
        fleet = json.loads(harness.FLEET_PATH.read_text())
        self.assertEqual(fleet["z3"]["binary_sha256"],
                         "7af73c0f3b7615729959f58b99544bbbe51b82b1661c21aa0f39dc312b0a408a")
        expected = str(qf_uf.qbench.DATA / "qualified-references/z3-5.3.0/bin/z3")
        with mock.patch.dict("os.environ", {}, clear=True):
            defaults = harness.default_reference_binaries(
                qf_uf.qbench.DATA, {"cvc5": "/existing/cvc5", "z3": "/historical/z3"})
        self.assertEqual(defaults["z3"], expected)
        self.assertEqual(defaults["cvc5"], "/existing/cvc5")
        for module in (qf_uf, fuzz_certifier, fuzz_qf_uflra):
            self.assertEqual(module.REFERENCE_BINARIES["z3"], expected)
        with mock.patch.dict("os.environ", {"AXIOM_BENCH_Z3": "/explicit/z3"}):
            self.assertEqual(harness.default_reference_binaries(
                Path("/data"), {})["z3"], "/explicit/z3")


class QfUfHarnessTests(unittest.TestCase):
    SAT = """(set-logic QF_UF)
(declare-const a Bool)
(declare-const b Bool)
(assert (= a b))
(assert a)
(check-sat)
(exit)
"""
    UNSAT = """(set-logic QF_UF)
(declare-const a Bool)
(declare-const b Bool)
(assert (= a b))
(assert a)
(assert (not b))
(check-sat)
(exit)
"""

    def test_named_metamorphs_check_side_conditions_and_preserve_status(self):
        expected_names = set(qf_uf.METAMORPH_SIDE_CONDITIONS)
        for source in (self.SAT, self.UNSAT):
            with self.subTest(status=boolean_status(source.encode())):
                base = case(source)
                pairs = qf_uf.metamorphic_cases(base)
                self.assertEqual({pair.metamorph.name for pair in pairs}, expected_names)
                for pair in pairs:
                    parameters = json.loads(pair.metamorph.parameters_json)
                    if pair.metamorph.name == "alpha-renaming":
                        self.assertEqual(parameters["target"], "a")
                    self.assertEqual(
                        parameters["side_condition"],
                        qf_uf.METAMORPH_SIDE_CONDITIONS[pair.metamorph.name])
                    self.assertEqual(boolean_status(pair.derived_query), boolean_status(base.query))
                    replay = qf_uf.rederive_metamorph(base, pair.metamorph)
                    self.assertEqual(replay.derived_query, pair.derived_query)
                    clean = {"failures": [], "expected": [boolean_status(base.query)],
                             "observed": [boolean_status(base.query)]}
                    derived = {"failures": [], "expected": [boolean_status(pair.derived_query)],
                               "observed": [boolean_status(pair.derived_query)]}
                    self.assertEqual(
                        qf_uf.classify_metamorphic_outcomes(pair.metamorph, clean, derived),
                        "clean")

        base = case(self.SAT)
        alias = next(pair for pair in qf_uf.metamorphic_cases(base)
                     if pair.metamorph.name == "fresh-boolean-alias")
        parameters = json.loads(alias.metamorph.parameters_json)
        parameters["alias"] = "a"
        invalid = harness.MetamorphIdentity.create(
            alias.metamorph.name, alias.metamorph.version, parameters=parameters)
        with self.assertRaisesRegex(ValueError, "side condition"):
            qf_uf.rederive_metamorph(base, invalid)

    def test_strict_references_ignore_yices_diagnostic_and_reject_split(self):
        clean = ScriptedEvaluator(
            {"cvc5": "sat", "z3": "sat", "yices": "unsat", "axiom": run('sat\n((define-fun a () Bool true) (define-fun b () Bool true))\n')}).evaluate(
                self.SAT)
        self.assertEqual(clean["failures"], [])
        self.assertEqual(clean["models"], 1)
        self.assertEqual(clean["expected"], ["sat"])
        self.assertEqual(clean["observed"], ["sat"])
        self.assertEqual(clean["diagnostics"]["yices"]["answers"], ["unsat"])

        split_evaluator = ScriptedEvaluator(
            {"cvc5": "sat", "z3": "unsat", "yices": "sat", "axiom": "sat"})
        split = split_evaluator.evaluate(self.SAT)
        self.assertEqual(split["failures"][0]["signature"], "reference-disagreement")
        self.assertEqual([solver for solver, _ in split_evaluator.launched].count("axiom"), 1)
        self.assertEqual(split["expected"], [])
        self.assertEqual(split["observed"], [])
        self.assertEqual(split["candidate_answers"], ["sat"])
        self.assertEqual(split_evaluator.receipt(split)["candidate"]["answers"], ["sat"])

    def test_reference_failures_retain_candidate_without_credit_or_model_validation(self):
        script = self.SAT.replace("(check-sat)", "(check-sat)\n(get-model)")
        for reference in ("unknown", "garbage", run("", code=3),
                          run("", code=None, timeout=True)):
            with self.subTest(reference=reference):
                evaluator = ScriptedEvaluator(
                    {"cvc5": reference, "z3": "sat", "yices": "sat", "axiom": "unsat"})
                outcome = evaluator.evaluate(script)
                self.assertEqual(len(outcome["failures"]), 1)
                self.assertEqual(outcome["failures"][0]["category"], "reference")
                self.assertEqual(outcome["expected"], [])
                self.assertEqual(outcome["observed"], [])
                self.assertEqual(outcome["models"], 0)
                launches = [text for name, text in evaluator.launched if name == "axiom"]
                self.assertEqual(len(launches), 1)
                self.assertNotIn("(get-model)", launches[0])
                evaluation = qf_uf._campaign_evaluation(
                    evaluator, outcome, qf_uf._campaign_failure(outcome))
                self.assertIsNone(evaluation.expected)
                self.assertIsNone(evaluation.observed)
                self.assertEqual(evaluation.candidate.logical, "unsat")
                with tempfile.TemporaryDirectory() as root:
                    bundle = qf_uf.QfUfEvidenceStore(root, evaluator).failure(
                        case(script), evaluation, script.encode(), evaluation)
                    intake = json.loads((bundle / "p0-intake.json").read_text())
                    self.assertEqual(intake["priority"], "P3")
                    self.assertTrue(intake["title"].startswith("Adjudicate "))
                    self.assertEqual(intake["candidate"]["logical"], "unsat")

    def test_candidate_defects_keep_p0_repair_intakes(self):
        invalid_values = 'sat\n((define-fun a () Bool true) (define-fun b () Bool true))\n((a false))\n'
        cases = (
            (self.SAT, "unsat", "wrong-answer"),
            (self.SAT, run("("), "protocol"),
            (self.SAT, run("", code=3), "crash"),
            (self.SAT.replace("(check-sat)", "(check-sat)\n(get-value (a))"),
             run(invalid_values), "model-invalid"),
            (self.SAT.replace("(check-sat)", "(check-sat)\n(get-model)"),
             run("sat\n((define-fun a () Bool false) (define-fun b () Bool true))\n"),
             "model-invalid"),
            (self.SAT.replace("(check-sat)", "(check-sat)\n(get-model)"),
             run("sat\n()\n"), "model-malformed"),
        )
        for script, answer, kind in cases:
            with self.subTest(kind=kind):
                evaluator = ScriptedEvaluator(
                    {"cvc5": "sat", "z3": "sat", "yices": "sat", "axiom": answer})
                if kind in ("values-invalid", "model-invalid"):
                    evaluator.verdict = lambda *_: ("unsat", "unsat\n")
                outcome = evaluator.evaluate(script)
                self.assertEqual(outcome["failures"][0]["kind"], kind)
                evaluation = qf_uf._campaign_evaluation(
                    evaluator, outcome, qf_uf._campaign_failure(outcome))
                with tempfile.TemporaryDirectory() as root:
                    bundle = qf_uf.QfUfEvidenceStore(root, evaluator).failure(
                        case(script), evaluation, script.encode(), evaluation)
                    intake = json.loads((bundle / "p0-intake.json").read_text())
                    self.assertEqual(intake["priority"], "P0")
                    self.assertTrue(intake["title"].startswith("Repair "))

    def test_values_only_validation_keeps_invalid_artifact_failure(self):
        evaluator = ScriptedEvaluator({"cvc5": "sat", "z3": "sat", "axiom": "sat"})
        pending = {
            "check": 0,
            "scope": qf_uf.parse("(declare-const a Bool)\n(assert a)\n")[0],
            "assumptions": [], "model": None,
            "values": [(["a"], [["a", "false"]])],
        }
        outcome = {"failures": [], "models": 0, "references": ("cvc5", "z3")}
        with mock.patch.object(evaluator, "verdict", return_value=("unsat", "unsat\n")) as verdict:
            self.assertTrue(evaluator.validate(pending, outcome))
        self.assertEqual(outcome["models"], 1)
        self.assertEqual(outcome["failures"][0]["kind"], "values-invalid")
        self.assertEqual(outcome["failures"][0]["category"], "model")
        self.assertEqual({call.args[0] for call in verdict.call_args_list}, {"cvc5", "z3"})

    def test_malformed_candidate_output_retains_bytes_through_campaign(self):
        outputs = ("garbage\n", "", "unexpected\n", "(", "sat\n(",
                   'sat\n((define-fun a () Bool true) (define-fun b () Bool true))\nextra\n', ")\n", "()\n")
        for output in outputs:
            with self.subTest(output=output), tempfile.TemporaryDirectory() as root:
                evaluator = ScriptedEvaluator({
                    "cvc5": "sat", "z3": "sat", "yices": "sat", "axiom": run(output)})
                schedule = harness.CaseSchedule(
                    logic="QF_UF", generator=qf_uf.GENERATOR, seed=1,
                    profile="small", count=1)
                source = case(self.SAT)
                campaign = qf_uf.QfUfCampaign(
                    evaluator=evaluator, schedule=schedule, generator=lambda _: source,
                    runner=None, oracle=evaluator.oracle,
                    references=tuple(evaluator.specs[name]
                                     for name in harness.REQUIRED_REFERENCES),
                    candidate=evaluator.specs["axiom"], output=root)
                outcome = evaluator.evaluate(self.SAT)
                self.assertEqual(outcome["failures"][0]["kind"], "protocol")
                self.assertTrue(all(evaluation.classification != "clean"
                                    for evaluation in outcome["harness_evaluations"]))
                evaluation = campaign.evaluate(source)
                self.assertTrue(evaluation.classification.startswith("protocol "))
                self.assertEqual(evaluation.candidate.status, "malformed")
                self.assertIsNone(evaluation.candidate.logical)
                self.assertIsNone(evaluation.observed)
                self.assertEqual(evaluation.expected, "sat")
                self.assertEqual(evaluation.candidate.stdout, output.encode())
                result = campaign.run(jobs=1)
                self.assertEqual(result.completed, 1)
                self.assertEqual(result.counts, {evaluation.classification: 1})
                self.assertFalse(result.success)
                self.assertEqual(len(result.bundles), 1)
                bundle = result.bundles[0]
                receipt = json.loads((bundle / "receipt.json").read_text())
                intake = json.loads((bundle / "p0-intake.json").read_text())
                for key in ("original_evaluation", "minimized_evaluation"):
                    retained = receipt[key]
                    self.assertEqual(retained["classification"], evaluation.classification)
                    self.assertEqual(retained["candidate"]["status"], "malformed")
                    self.assertIsNone(retained["candidate"]["logical"])
                    self.assertEqual(base64.b64decode(
                        retained["candidate"]["stdout_base64"]), output.encode())
                self.assertEqual(intake["priority"], "P0")
                self.assertTrue(intake["title"].startswith("Repair "))
                self.assertEqual(intake["failure_class"], evaluation.classification)
                self.assertEqual(base64.b64decode(
                    intake["candidate"]["stdout_base64"]), output.encode())

    def test_candidate_unknown_remains_inconclusive(self):
        evaluator = ScriptedEvaluator({
            "cvc5": "sat", "z3": "sat", "yices": "sat", "axiom": "unknown"})
        outcome = evaluator.evaluate(self.SAT)
        evaluation = qf_uf._campaign_evaluation(
            evaluator, outcome, qf_uf._campaign_failure(outcome))
        self.assertEqual(evaluation.classification, "unknown")
        self.assertEqual(evaluation.candidate.status, "completed")
        self.assertEqual(evaluation.candidate.logical, "unknown")
        self.assertEqual(evaluation.candidate.stdout, b"unknown\n")

    def test_each_incremental_check_is_projected_to_one_active_query(self):
        script = """(set-logic QF_UF)
(declare-const a Bool)
(assert a)
(check-sat)
(push 1)
(declare-const b Bool)
(assert (not b))
(check-sat-assuming (a))
(pop 1)
(check-sat)
"""
        commands, _ = qf_uf.parse(script)
        queries = list(qf_uf.check_queries(commands))
        self.assertEqual(len(queries), 3)
        self.assertTrue(all(query.count("(check-sat") == 1 for query in queries))
        self.assertIn("(declare-const b Bool)", queries[1])
        self.assertNotIn("(declare-const b Bool)", queries[2])
        self.assertIn("(check-sat-assuming (a))", queries[1])

        reset_script = """(declare-const a Bool)
(assert a)
(reset-assertions)
(check-sat)
(reset)
(check-sat)
"""
        reset_queries = list(qf_uf.check_queries(qf_uf.parse(reset_script)[0]))
        self.assertNotIn("(declare-const a Bool)", reset_queries[0])
        self.assertNotIn("(assert a)", reset_queries[0])
        self.assertNotIn("(declare-const a Bool)", reset_queries[1])

        global_script = """(set-option :global-declarations true)
(declare-sort U 0)
(push 1)
(declare-const kept U)
(assert true)
(pop 1)
(reset-assertions)
(check-sat)
(reset)
(check-sat)
"""
        global_queries = list(qf_uf.check_queries(qf_uf.parse(global_script)[0]))
        self.assertIn("(declare-sort U 0)", global_queries[0])
        self.assertIn("(declare-const kept U)", global_queries[0])
        self.assertNotIn("(assert true)", global_queries[0])
        self.assertNotIn("(declare-sort U 0)", global_queries[1])
        self.assertNotIn("(declare-const kept U)", global_queries[1])

    def test_indeterminate_model_validator_is_a_failure(self):
        evaluator = ScriptedEvaluator(
            {"cvc5": "sat", "z3": "sat", "yices": "sat", "axiom": "sat"})
        pending = {
            "check": 0,
            "scope": qf_uf.parse("(declare-const a Bool)\n(assert a)\n")[0],
            "assumptions": [], "model": None,
            "values": [(["a"], [["a", "true"]])],
        }
        outcome = {"failures": [], "models": 0, "references": ("cvc5", "z3")}
        with mock.patch.object(evaluator, "verdict", return_value=("unknown", "unknown\n")):
            self.assertTrue(evaluator.validate(pending, outcome))
        self.assertEqual(outcome["failures"][0]["signature"], "model-unvalidated")

    def test_metamorphic_relation_failure_shrinks_and_replays_as_a_pair(self):
        class RelationEvaluator:
            argv = {}

            def evaluate(self, text):
                status = "unsat" if "(not (not" in text else "sat"
                return {
                    "failures": [], "slow": False, "undetermined": False,
                    "expected": [status], "observed": [status], "models": 0,
                    "axiom_script": None, "references": ("cvc5", "z3"),
                    "outvoted": [],
                }

            def receipt(self, outcome):
                return {"expected": outcome["expected"], "observed": outcome["observed"]}

        source = """(set-logic QF_UF)
(declare-const a Bool)
(assert a)
(check-sat)
(exit)
"""
        base = case(source)
        pair = next(pair for pair in qf_uf.metamorphic_cases(base)
                    if pair.metamorph.name == "double-negation")
        evaluator = RelationEvaluator()
        base_outcome = evaluator.evaluate(source)
        derived_outcome = evaluator.evaluate(pair.derived_query.decode())
        signature = qf_uf.classify_metamorphic_outcomes(
            pair.metamorph, base_outcome, derived_outcome)
        self.assertEqual(signature, "reference_metamorphic_split")
        derived_outcome["failures"].append(qf_uf.metamorphic_failure(
            pair.metamorph, signature, base_outcome, derived_outcome))

        with tempfile.TemporaryDirectory() as directory:
            args = argparse.Namespace(
                seed=1, profile="small", out=directory, no_minimize=False,
                minimize_per_signature=1, minimize_budget=1.0)
            fuzzer = qf_uf.Fuzzer(args, evaluator)
            with mock.patch("builtins.print"):
                fuzzer.record(
                    0, "small", pair.derived_query.decode(), derived_outcome,
                    pair, base_outcome)
            record_path = next(Path(directory).glob("*.json"))
            record = json.loads(record_path.read_text())
            retained = record["metamorphic_reproducer"]
            minimized_base = (Path(directory) / retained["base_minimized_path"]).read_bytes()
            minimized_derived = (
                Path(directory) / retained["derived_minimized_path"]).read_bytes()
            reduced_plan = harness.PlannedCase(
                "QF_UF", qf_uf.GENERATOR, 1, 0, "small")
            reduced_case = harness.FuzzCase.create(reduced_plan, minimized_base)
            rebuilt = qf_uf.rederive_metamorph(reduced_case, pair.metamorph)
            self.assertEqual(rebuilt.derived_query, minimized_derived)
            replayed, retained_signature = qf_uf.replay_metamorphic_record(
                Path(directory) / retained["derived_minimized_path"], evaluator)
            self.assertEqual(replayed, signature)
            self.assertEqual(retained_signature, signature)

    def test_fuzzer_runs_every_applicable_metamorph(self):
        class CleanEvaluator:
            def __init__(self):
                self.queries = []

            def evaluate(self, text):
                self.queries.append(text)
                status = boolean_status(text.encode())
                return {"failures": [], "slow": False, "undetermined": False,
                        "expected": [status], "observed": [status], "models": 0,
                        "references": ("cvc5", "z3"), "outvoted": []}

        args = argparse.Namespace(seed=1, profile="small", out="unused", no_minimize=True,
                                  minimize_per_signature=0, minimize_budget=0.0)
        evaluator = CleanEvaluator()
        fuzzer = qf_uf.Fuzzer(args, evaluator)
        with mock.patch.object(qf_uf, "generate", return_value=("small", self.SAT)):
            category, stats = fuzzer.run_case(0)
        self.assertEqual(category, "agree")
        self.assertEqual(stats["metamorphs"], len(qf_uf.METAMORPH_SIDE_CONDITIONS))
        self.assertEqual(len(evaluator.queries), 1 + stats["metamorphs"])

    def test_fixture_retains_identity_raw_outputs_and_shrinkable_bytes(self):
        expected = json.loads((FIXTURES / "injected-disagreement.expected.json").read_text())
        original = (FIXTURES / expected["reproducer"]["original_path"]).read_bytes()
        minimized = (FIXTURES / expected["reproducer"]["minimized_path"]).read_bytes()
        self.assertEqual(base64.b64decode(expected["case"]["query_base64"]), original)
        self.assertEqual(hashlib.sha256(original).hexdigest(), expected["original_sha256"])
        self.assertEqual(hashlib.sha256(minimized).hexdigest(), expected["minimized_sha256"])
        self.assertEqual(expected["case"]["generator"], qf_uf.GENERATOR.record())
        self.assertEqual(set(expected["references"]), set(harness.REQUIRED_REFERENCES))
        self.assertTrue(all(base64.b64decode(row["stdout_base64"]) == b"sat\n"
                            for row in expected["references"].values()))
        self.assertEqual(base64.b64decode(expected["candidate"]["stdout_base64"]), b"unsat\n")
        shrunk = qf_uf.shrink_bytes(
            original, lambda query: b"(assert (= a a))" in query, budget=2.0)
        self.assertLess(len(shrunk), len(original))
        self.assertIn(b"(assert (= a a))", shrunk)

    def test_gen_cli_bytes_are_unchanged(self):
        process = subprocess.run(
            [sys.executable, str(HERE / "fuzz_qf_uf.py"), "gen",
             "--seed", "7", "--index", "3", "--profile", "small"],
            capture_output=True, check=False)
        self.assertEqual(process.returncode, 0, process.stderr.decode())
        self.assertEqual(hashlib.sha256(process.stdout).hexdigest(), CLI_FIXTURE_SHA256)
        self.assertEqual(process.stderr, b"")

    def test_cli_subcommands_and_options_are_retained(self):
        surfaces = [
            ([], ("--axiom", "--cases", "--seed", "--profile", "--jobs", "--timeout",
                  "--out", "--batch", "--no-minimize", "--minimize-budget",
                  "--minimize-per-signature", "--yices", "--z3", "--cvc5")),
            (["replay"], ("--axiom", "--timeout", "--yices", "--z3", "--cvc5")),
            (["gen"], ("--seed", "--index", "--profile")),
            (["campaign"], ("--axiom", "--cases", "--seed", "--profile", "--jobs",
                            "--timeout", "--out", "--resume", "--audit-every",
                            "--no-minimize", "--minimize-budget",
                            "--minimize-per-signature", "--yices", "--z3", "--cvc5")),
        ]
        for command, options in surfaces:
            with self.subTest(command=command or ["fuzz"]):
                process = subprocess.run(
                    [sys.executable, str(HERE / "fuzz_qf_uf.py"), *command, "--help"],
                    capture_output=True, check=False, text=True)
                self.assertEqual(process.returncode, 0, process.stderr)
                for option in options:
                    self.assertIn(option, process.stdout)

    def test_campaign_interrupt_and_resume_preserve_case_identities(self):
        class CleanEvaluator:
            def __init__(self, specifications, stop=None):
                self.specs = specifications
                self.oracle = harness.StrictOracle({
                    name: specifications[name]
                    for name in harness.REQUIRED_REFERENCES})
                self.stop = stop
                self.indices = []
                self.lock = threading.Lock()

            def evaluate(self, text):
                index = int(text.split()[1])
                with self.lock:
                    self.indices.append(index)
                    if self.stop is not None and len(self.indices) == 3:
                        self.stop.set()
                references = {}
                reference_runs = {}
                for name in harness.REQUIRED_REFERENCES:
                    references[name] = ["sat"]
                    reference_runs[name] = [run("sat\n", solver=name)]
                return {
                    "failures": [], "slow": False, "undetermined": False,
                    "expected": ["sat"], "observed": ["sat"], "models": 0,
                    "references": harness.REQUIRED_REFERENCES, "outvoted": [],
                    "reference_answers": references, "reference_runs": reference_runs,
                    "candidate_run": run("sat\n", solver="axiom"),
                }

            def harness_outcome(self, solver, solver_run, logical, *, malformed=False):
                return harness.OutcomeRecord.fake(
                    self.specs[solver], logical=logical,
                    stdout=solver_run.stdout)

        def specifications():
            result = {}
            for name, role in (("cvc5", "reference"), ("z3", "reference"),
                               ("axiom", "candidate")):
                definition = {
                    "binary_sha256": hashlib.sha256(name.encode()).hexdigest(),
                    "arguments": ["{input}"], "source": "unit test"}
                result[name] = harness.SolverSpec.create(
                    name, role, f"/{name}", definition)
            return result

        def campaign(output, evaluator):
            specs = evaluator.specs
            schedule = harness.CaseSchedule(
                logic="QF_UF", generator=qf_uf.GENERATOR, seed=17,
                profile="small", count=12, shard_size=4)

            def generate_case(plan):
                return harness.FuzzCase.create(plan, f"; {plan.index}\n(check-sat)\n".encode())

            return qf_uf.QfUfCampaign(
                schedule=schedule, generator=generate_case, runner=None,
                oracle=evaluator.oracle,
                references=tuple(specs[name] for name in harness.REQUIRED_REFERENCES),
                candidate=specs["axiom"], output=output,
                retention=harness.RetentionPolicy(audit_every=4),
                evaluator=evaluator)

        with tempfile.TemporaryDirectory() as interrupted_dir, \
                tempfile.TemporaryDirectory() as complete_dir, \
                mock.patch.object(qf_uf, "metamorphic_cases", return_value=()):
            stop = threading.Event()
            first_evaluator = CleanEvaluator(specifications(), stop)
            first = campaign(interrupted_dir, first_evaluator).run(
                jobs=3, stop_requested=stop.is_set)
            self.assertLess(first.next_index, 12)
            second_evaluator = CleanEvaluator(first_evaluator.specs)
            second = campaign(interrupted_dir, second_evaluator).run(jobs=3)
            complete_evaluator = CleanEvaluator(specifications())
            complete = campaign(complete_dir, complete_evaluator).run(jobs=3)

            interrupted_rows = [json.loads(line) for line in
                                (Path(interrupted_dir) / "cases.jsonl").read_text().splitlines()]
            complete_rows = [json.loads(line) for line in
                             (Path(complete_dir) / "cases.jsonl").read_text().splitlines()]
            self.assertTrue(second.success)
            self.assertTrue(complete.success)
            self.assertEqual([row["index"] for row in interrupted_rows], list(range(12)))
            self.assertEqual(interrupted_rows, complete_rows)
            self.assertEqual(
                sorted(first_evaluator.indices + second_evaluator.indices), list(range(12)))
            self.assertEqual(len(first_evaluator.indices + second_evaluator.indices), 12)
            self.assertEqual(
                [row["retained"] for row in interrupted_rows],
                ["audit" if index % 4 == 0 else None for index in range(12)])

    def test_campaign_metamorphic_retention_keeps_pair_and_intake(self):
        base = case(self.SAT)
        pair = next(pair for pair in qf_uf.metamorphic_cases(base)
                    if pair.metamorph.name == "double-negation")
        definition = {
            "binary_sha256": hashlib.sha256(b"axiom").hexdigest(),
            "arguments": ["{input}"], "source": "unit test"}
        candidate_spec = harness.SolverSpec.create(
            "axiom", "candidate", "/axiom", definition)
        candidate = harness.OutcomeRecord.fake(candidate_spec, logical="unsat")
        evidence = {"expected": ["sat"], "observed": ["unsat"]}
        evaluation = qf_uf.QfUfCampaignEvaluation(
            "double-negation:metamorphic-disagreement", "sat", "unsat", (), candidate,
            reproducer_query=pair.derived_query, base_query=base.query,
            metamorph=pair.metamorph, variants=((pair, evidence),))

        class ReceiptEvaluator:
            @staticmethod
            def receipt(outcome):
                return outcome

        with tempfile.TemporaryDirectory() as directory:
            store = qf_uf.QfUfEvidenceStore(directory, ReceiptEvaluator())
            bundle = store.failure(base, evaluation, base.query, evaluation)
            self.assertEqual((bundle / "original.smt2").read_bytes(), pair.derived_query)
            self.assertEqual((bundle / "base.original.smt2").read_bytes(), base.query)
            intake = json.loads((bundle / "p0-intake.json").read_text())
            self.assertEqual(intake["priority"], "P0")
            self.assertEqual(intake["regression"]["base_path"], "base.minimized.smt2")
            self.assertEqual(
                intake["regression"]["metamorph"]["name"], "double-negation")
            receipt = json.loads((bundle / "receipt.json").read_text())
            self.assertEqual(receipt["metamorphs"][0]["evidence"], evidence)

            audit = store.audit(base, qf_uf.QfUfCampaignEvaluation(
                "clean", "sat", "sat", (), candidate, variants=((pair, evidence),)))
            audit_receipt = json.loads((audit / "receipt.json").read_text())
            self.assertEqual(len(audit_receipt["metamorphs"]), 1)


class ReplayListTests(unittest.TestCase):
    QUERY = "(set-logic QF_UF)\n(declare-const p Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n"

    def record(self, *, retained=False, seed=1):
        source = case(self.QUERY, seed=seed)
        return dict(source.record(retained), case_id=source.case_id,
                    classifications=["clean", "unknown:0"])

    def write_list(self, directory, records):
        path = Path(directory) / "list.jsonl"
        path.write_text("".join(json.dumps(record) + "\n" for record in records))
        return path

    def arguments(self, directory, path):
        return argparse.Namespace(
            list=path, out=Path(directory) / "replay", paths=[], jobs=2, timeout=1.0)

    def test_list_regenerates_originals_and_preserves_retained_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            records = [self.record(), self.record(retained=True, seed=2)]
            path = self.write_list(directory, records)
            with mock.patch.object(qf_uf, "generate", return_value=("small", self.QUERY)) as generate:
                loaded = qf_uf.load_replay_list(path)
            generate.assert_called_once_with(1, 0, "small")
            self.assertEqual([source.case_id for source in loaded],
                             [record["case_id"] for record in records])
            self.assertEqual([source.query for source in loaded], [self.QUERY.encode()] * 2)

    def test_list_refuses_changed_identity_or_bytes_before_solver_launch(self):
        corruptions = [
            {"logic": "QF_LIA"}, {"generator": {"name": "qf_uf", "version": "2"}},
            {"schema": "other"}, {"seed": -1}, {"case_id": "0" * 64},
            {"query_size": 0}, {"query_sha256": "0" * 64}, {"query_base64": "!"},
            {"query_base64": base64.b64encode(b"(check-sat)\n").decode()},
        ]
        with tempfile.TemporaryDirectory() as directory:
            for corruption in corruptions:
                with self.subTest(corruption=corruption):
                    path = self.write_list(directory, [self.record(retained=True) | corruption])
                    with self.assertRaisesRegex(ValueError, r"list.jsonl:1:"):
                        qf_uf.load_replay_list(path)
            path = self.write_list(directory, [{"logic": "QF_UF"}])
            with self.assertRaisesRegex(ValueError, r"list.jsonl:1:"):
                qf_uf.load_replay_list(path)

    def test_list_refuses_empty_duplicate_or_invalid_json(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.write_list(directory, [])
            with self.assertRaisesRegex(ValueError, "empty"):
                qf_uf.load_replay_list(path)
            record = self.record(retained=True)
            path = self.write_list(directory, [record, record])
            with self.assertRaisesRegex(ValueError, "duplicate"):
                qf_uf.load_replay_list(path)
            path.write_text("{\n")
            with self.assertRaisesRegex(ValueError, r"list.jsonl:1:"):
                qf_uf.load_replay_list(path)
            with mock.patch.object(qf_uf, "make_evaluator") as evaluator:
                with self.assertRaisesRegex(SystemExit, "invalid replay list"):
                    qf_uf.cmd_replay_list(self.arguments(directory, path), directory)
            evaluator.assert_not_called()

    def test_clean_replay_writes_campaign_rows_and_checks_metamorphs(self):
        evaluator = ScriptedEvaluator(
            {"cvc5": "unsat", "z3": "unsat", "yices": "unsat", "axiom": "unsat"})
        with tempfile.TemporaryDirectory() as directory:
            records = [self.record(retained=True), self.record(retained=True, seed=2)]
            path = self.write_list(directory, records)
            args = self.arguments(directory, path)
            with mock.patch.object(qf_uf, "make_evaluator", return_value=evaluator), \
                    mock.patch("builtins.print"):
                self.assertEqual(qf_uf.cmd_replay(args, directory), 0)
            rows = [json.loads(line) for line in (args.out / "cases.jsonl").read_text().splitlines()]
            self.assertEqual([row["case_id"] for row in rows], [r["case_id"] for r in records])
            self.assertEqual([row["classification"] for row in rows], ["clean", "clean"])
            self.assertEqual({row["schema"] for row in rows}, {harness.LEDGER_SCHEMA})
            self.assertGreater(len([name for name, _ in evaluator.launched if name == "axiom"]), 2)
            for row in rows:
                digest = row.pop("row_sha256")
                self.assertEqual(digest, harness.sha256_bytes(harness.canonical_json(row)))
                self.assertEqual({outcome["solver_id"] for outcome in row["outcomes"]},
                                 {"axiom", "z3", "cvc5"})
                self.assertIsNone(row["retained"])

    def test_every_nonclean_replay_fails_and_retains_failure_bundle(self):
        answers = ["sat", "unknown", run("", timeout=True, solver="axiom")]
        for answer in answers:
            with self.subTest(answer=answer), tempfile.TemporaryDirectory() as directory:
                path = self.write_list(directory, [self.record(retained=True) | {"expected": "sat"}])
                args = self.arguments(directory, path)
                evaluator = ScriptedEvaluator(
                    {"cvc5": "unsat", "z3": "unsat", "yices": "unsat", "axiom": answer})
                with mock.patch.object(qf_uf, "make_evaluator", return_value=evaluator), \
                        mock.patch("builtins.print"):
                    self.assertEqual(qf_uf.cmd_replay_list(args, directory), 1)
                row = json.loads((args.out / "cases.jsonl").read_text())
                self.assertNotEqual(row["classification"], "clean")
                self.assertNotEqual(row["classification"], "replay-expected-disagreement")
                self.assertEqual(row["retained"], "failure")
                bundle = args.out / row["evidence_path"]
                self.assertTrue((bundle / "receipt.json").is_file())
                self.assertEqual((bundle / "minimized.smt2").read_bytes(), self.QUERY.encode())

    def test_recorded_expected_status_is_checked_against_current_references(self):
        for expected, status, classification in (
                ("unsat", 0, "clean"), ("sat", 1, "replay-expected-disagreement")):
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as directory:
                record = self.record(retained=True) | {"expected": expected}
                path = self.write_list(directory, [record])
                args = self.arguments(directory, path)
                evaluator = ScriptedEvaluator(
                    {"cvc5": "unsat", "z3": "unsat", "yices": "unsat", "axiom": "unsat"})
                with mock.patch.object(qf_uf, "make_evaluator", return_value=evaluator), \
                        mock.patch("builtins.print"):
                    self.assertEqual(qf_uf.cmd_replay_list(args, directory), status)
                row = json.loads((args.out / "cases.jsonl").read_text())
                self.assertEqual(row["classification"], classification)
                self.assertEqual(row["expected"], expected)
                self.assertEqual(row["observed"], "unsat")
                self.assertEqual({outcome["logical"] for outcome in row["outcomes"]}, {"unsat"})

    def test_retained_no_check_query_uses_existing_evaluation_path(self):
        source = case("(declare-sort U0 0)\n")
        record = dict(source.record(True), case_id=source.case_id)
        evaluator = ScriptedEvaluator({"cvc5": "", "z3": "", "axiom": ""})
        with tempfile.TemporaryDirectory() as directory:
            path = self.write_list(directory, [record])
            args = self.arguments(directory, path)
            with mock.patch.object(qf_uf, "make_evaluator", return_value=evaluator), \
                    mock.patch("builtins.print"):
                self.assertEqual(qf_uf.cmd_replay_list(args, directory), 0)
            row = json.loads((args.out / "cases.jsonl").read_text())
            self.assertEqual(row["classification"], "clean")
            self.assertIsNone(row["expected"])
            self.assertIn(
                ("axiom", "(set-option :produce-models true)\n" + source.query.decode()), evaluator.launched)
            self.assertTrue(all(name == "axiom" for name, _ in evaluator.launched))

    def test_file_replay_is_retained(self):
        evaluator = ScriptedEvaluator(
            {"cvc5": "unsat", "z3": "unsat", "yices": "unsat", "axiom": "unsat"})
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "source.smt2"
            path.write_text(self.QUERY)
            args = self.arguments(directory, None)
            args.paths = [path]
            with mock.patch.object(qf_uf, "make_evaluator", return_value=evaluator), \
                    mock.patch("builtins.print"):
                self.assertEqual(qf_uf.cmd_replay(args, directory), 0)
            self.assertIn(("axiom", "(set-option :produce-models true)\n" + self.QUERY), evaluator.launched)

    def test_replay_refuses_invalid_options_and_existing_ledger(self):
        with tempfile.TemporaryDirectory() as directory:
            path = self.write_list(directory, [self.record(retained=True)])
            for changes in ({"paths": ["/case.smt2"]}, {"out": None}, {"jobs": 0}, {"timeout": 0}):
                with self.subTest(changes=changes):
                    args = self.arguments(directory, path)
                    vars(args).update(changes)
                    with self.assertRaisesRegex(SystemExit, "list replay needs"), \
                            mock.patch.object(qf_uf, "make_evaluator") as evaluator:
                        qf_uf.cmd_replay_list(args, directory)
                    evaluator.assert_not_called()
            args = self.arguments(directory, path)
            args.out.mkdir()
            ledger = args.out / "cases.jsonl"
            ledger.write_text("retained\n")
            scripted = ScriptedEvaluator(
                {"cvc5": "unsat", "z3": "unsat", "yices": "unsat", "axiom": "unsat"})
            with mock.patch.object(qf_uf, "make_evaluator", return_value=scripted), \
                    mock.patch("builtins.print"), \
                    self.assertRaisesRegex(SystemExit, "ledger already exists"):
                qf_uf.cmd_replay_list(args, directory)
            self.assertEqual(ledger.read_text(), "retained\n")
            args.list = None
            with self.assertRaisesRegex(SystemExit, "replay needs paths or --list"):
                qf_uf.cmd_replay(args, directory)

    def test_list_cli_dispatch(self):
        with mock.patch.object(qf_uf, "cmd_replay_list", return_value=7) as replay:
            self.assertEqual(qf_uf.main([
                "replay", "--list", "/slice.jsonl", "--out", "/results", "--jobs", "3"]), 7)
        args = replay.call_args.args[0]
        self.assertEqual(args.list, Path("/slice.jsonl"))
        self.assertEqual(args.out, Path("/results"))
        self.assertEqual(args.jobs, 3)

    def test_fold_slice_retains_pre_fix_unknowns_and_distinct_minimized_queries(self):
        path = HERE / "fuzz_qf_uf_fold_slice.jsonl"
        records = [json.loads(line) for line in path.read_text().splitlines()]
        loaded = qf_uf.load_replay_list(path)
        self.assertEqual([source.case_id for source in loaded], [row["case_id"] for row in records])
        self.assertEqual(len(records), 392)
        self.assertTrue(all("expected" in row for row in records))
        unknowns = [row for row in records if row["kind"] == "generated"
                    and any(value.endswith("unknown") for value in row["historical_classifications"])]
        self.assertEqual(len(unknowns), 184)
        self.assertTrue(all(row["seed"] == 8461 and row["profile"] == "fold-args" for row in unknowns))
        self.assertTrue(all("clean" in row["historical_classifications"] for row in unknowns))
        minimized = [source for row, source in zip(records, loaded) if row["kind"] == "minimized"]
        self.assertEqual(len(minimized), 187)
        self.assertEqual(len({source.query for source in minimized}), 187)


class FoldProfileTests(unittest.TestCase):
    SEED = 846

    def scripts(self, profile, count):
        cases = [qf_uf.generate(self.SEED, index, profile) for index in range(count)]
        return [(drawn, qf_uf.parse(text)[0]) for drawn, text in cases]

    def test_earlier_profiles_keep_their_case_streams(self):
        for profile, expected in EARLIER_STREAM_SHA256.items():
            with self.subTest(profile=profile):
                texts = [qf_uf.generate(self.SEED, index, profile)[1] for index in range(100)]
                hashes = [hashlib.sha256(text.encode()).hexdigest() for text in texts]
                self.assertEqual(hashlib.sha256("".join(hashes).encode()).hexdigest(), expected)

    def test_fold_cases_replay_from_profile_seed_and_index(self):
        first = [qf_uf.generate(self.SEED, index, "fold-args") for index in range(40)]
        again = [qf_uf.generate(self.SEED, index, "fold-args") for index in range(40)]
        self.assertEqual(first, again)
        self.assertEqual(first, [qf_uf.generate(self.SEED, index, drawn)
                                 for index, (drawn, _) in enumerate(first)])
        self.assertEqual({drawn for drawn, _ in first}, {"fold-core", "fold-full"})
        other = [qf_uf.generate(self.SEED + 1, index, "fold-args") for index in range(40)]
        self.assertNotEqual(first, other)
        drawn, script = first[5]
        process = subprocess.run(
            [sys.executable, str(HERE / "fuzz_qf_uf.py"), "gen",
             "--seed", str(self.SEED), "--index", "5", "--profile", "fold-args"],
            capture_output=True, check=False, text=True)
        self.assertEqual(process.returncode, 0, process.stderr)
        self.assertEqual(process.stdout, f"; profile {drawn}\n{script}")

    def test_fold_cases_put_a_term_beside_its_fold_spellings(self):
        scripts = self.scripts("fold-args", 300)
        spellings = [set(folded_arguments(commands)) for _, commands in scripts]
        for profile in ("fold-core", "fold-full"):
            with self.subTest(profile=profile):
                folded = [bool(seen) for (drawn, _), seen in zip(scripts, spellings)
                          if drawn == profile]
                self.assertGreater(sum(folded), len(folded) // 2)
        self.assertLessEqual(
            {"(= {x} true)", "(= true {x})", "(= {x} false)", "(not (not {x}))", "(and {x} true)",
             "(distinct {x} false)", "(distinct {x} true)", "define-fun"},
            set().union(*spellings))
        ranged = sum(orbit_ranges(commands) > 0 for _, commands in scripts)
        self.assertGreater(ranged, len(scripts) // 5)
        self.assertGreater(len(scripts) - ranged, len(scripts) // 5)
        checks = [sum(qf_uf.head(c) in qf_uf.CHECKS for c in commands) for _, commands in scripts]
        scoped = [any(qf_uf.head(c) in ("push", "pop") for c in commands)
                  for _, commands in scripts]
        self.assertGreater(checks.count(1), len(scripts) // 5)
        self.assertGreater(sum(scoped), len(scripts) // 5)

    def test_fold_core_keeps_to_the_operators_of_checked_symmetry(self):
        for _, commands in self.scripts("fold-core", 300):
            for command in commands:
                for node in qf_uf._walk(command):
                    self.assertNotIn(qf_uf.head(node), ("xor", "=>", "ite"))
                    if qf_uf.head(node) == "=":
                        self.assertEqual(len(node), 3)

    def test_single_check_profiles_exclude_every_profile_with_steps(self):
        self.assertEqual(set(qf_uf.SINGLE_CHECK_PROFILES),
                         set(qf_uf.PROFILES) - {"incremental", "fold-core", "fold-full"})
        for profile in qf_uf.SINGLE_CHECK_PROFILES:
            for _, commands in self.scripts(profile, 40):
                self.assertEqual(sum(qf_uf.head(c) in qf_uf.CHECKS for c in commands), 1)


if __name__ == "__main__":
    unittest.main()
