import copy
import csv
import hashlib
import json
import os
from pathlib import Path
from types import SimpleNamespace
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import build
import participations as p


def response(text, rc=0):
    return dict(text=text, rc=rc, answers=p.response_statuses(text), malformed=False,
                stdout="/unused/stdout", stderr="/unused/stderr")


class ParticipationTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"])
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def test_statuses_follow_commands_and_ignore_comments_strings_and_quoted_symbols(self):
        raw = b'''; (set-info :status unsat)
        (set-info :status sat)(check-sat)(push 1)
        (echo "(set-info :status unsat)")
        (declare-fun |check-sat| () Bool)(check-sat-assuming ())
        (set-info :status unsat)(check-sat)(reset)(check-sat)'''
        self.assertEqual(p.statuses(raw), ["sat", "sat", "unsat", "unknown"])

    def test_response_statuses_ignore_model_strings_and_success(self):
        self.assertEqual(p.response_statuses('success\nsat\n((define-fun p () String "line\nsat\n"))\n'), ["sat"])
        with self.assertRaises(ValueError):
            p.response_statuses("sat\n(")

    def test_status_and_name_scans_skip_terms_above_the_proof_expression_node_cap(self):
        raw = b'(set-info :status sat)(assert (! (and ' + b'true ' * 250001 + b') :named |large term|))(check-sat)'
        self.assertEqual(p.statuses(raw), ["sat"])
        self.assertEqual(p.named_terms(raw), {"large term"})
        self.assertEqual(p.response_statuses('sat\n((define-fun p () Bool (and ' + 'true ' * 250001 + ')))'), ["sat"])
        for raw in (b')', b'(assert (and true)', b'(echo "unclosed)'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                p.statuses(raw)

    def test_named_terms_and_core_names_preserve_symbol_identity(self):
        raw = b'(assert (! true :named a))(assert (! false :named |two names|)); :named fake\n'
        self.assertEqual(p.named_terms(raw), {"a", "two names"})
        self.assertEqual(p.core_names("unsat\n(a |two names|)\n"), {"a", "two names"})
        self.assertEqual(p.core_names("unsat\n()\n"), set())

    def test_core_rejects_duplicates_foreign_shapes_and_errors(self):
        for output in ["sat\n()", "unsat\n(a |a|)", "unsat\n((a))", 'unsat\n(error "no core")', "unsat\n(a)(b)"]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                p.core_names(output)

    def test_official_pairs_use_each_track_union_without_a_logic_list(self):
        divisions = {t: {"one": ["FRESH", "UF"], "two": ["UF"]} for t in build.TRACKS}
        result = p.official_pairs(divisions)
        self.assertEqual(len(result), 10)
        self.assertEqual({logic for _, logic in result}, {"FRESH", "UF"})

    def test_configuration_and_delta_follow_validated_cells(self):
        before = {"participations": [{"track": "SingleQuery", "logics": ["OLD"]}]}
        cells = [dict(track=t, logic="UF", entered=True, reasons=[]) for t in build.TRACKS]
        cells.append(dict(track="SingleQuery", logic="OLD", entered=False, reasons=["fixture failed"]))
        config = p.configuration(cells)
        self.assertTrue(config["provisional"])
        self.assertEqual(p.pairs(config), {(t, "UF") for t in build.TRACKS})
        self.assertEqual(p.delta(before, config, cells)["removed"],
                         [dict(track="SingleQuery", logic="OLD", reason="fixture failed")])
        self.assertEqual({row["reason"] for row in p.delta(before, config, cells)["added"]},
                         {"binary admission; no disqualifying findings"})
        for row in config["participations"]:
            self.assertEqual((row["competition"], row["build"]), build.TRACKS[row["track"]])

    def test_wrong_and_extra_answers_are_failures_but_unknown_and_timeout_are_not_wrong(self):
        wrong, reasons = p.answer_findings(response("sat\n"), ["unsat"], "SingleQuery")
        self.assertEqual(wrong, 1)
        self.assertIn("wrong answer", reasons)
        self.assertIn("extra status responses", p.answer_findings(response("sat\nsat\n"), ["sat"], "SingleQuery")[1])
        self.assertEqual(p.answer_findings(response("unknown\n"), ["sat"], "SingleQuery"), (0, []))
        self.assertEqual(p.answer_findings(response("", 137), ["sat"], "SingleQuery"), (0, []))

    def test_artifact_refusal_after_unknown_is_not_a_bad_core_or_model(self):
        result = response('unknown\n(error "command failed")\n', 1)
        for track in ("UnsatCore", "ModelValidation"):
            self.assertEqual(p.answer_findings(result, ["unsat"], track), (0, []))
        self.assertIn("protocol error", p.answer_findings(result, ["sat"], "SingleQuery")[1])

    def test_success_with_no_answer_and_malformed_response_fail(self):
        self.assertIn("missing status responses", p.answer_findings(response(""), ["sat"], "SingleQuery")[1])
        result = dict(response("sat\n"), malformed=True)
        self.assertIn("malformed response", p.answer_findings(result, ["sat"], "SingleQuery")[1])

    def test_selection_is_per_track_logic_sorted_by_size_and_capped_at_ten(self):
        rows = [dict(id=f"non-incremental/UF/{i:02}.smt2", input={"bytes": 20-i},
                     tracks={"SingleQuery": {}}) for i in range(15)]
        rows.append(dict(id="non-incremental/OTHER/x", input={"bytes": 0}, tracks={"SingleQuery": {}}))
        selected = p.selection_rows({"benchmarks": rows}, "SingleQuery", "UF")
        self.assertEqual(len(selected), 10)
        self.assertEqual(selected[0]["input"]["bytes"], 6)
        self.assertEqual(p.selection_rows({"benchmarks": rows}, "Parallel", "UF"), [])

    def test_probe_uses_profile_and_native_diagnostic_only_for_masked_error(self):
        calls = []
        def solver(*args, **kwargs):
            calls.append((args, kwargs))
            return response('(error "UnsupportedLogic(NEW)")\nunknown\n', 1) if kwargs else response('(error "command failed")\n', 1)
        runner = SimpleNamespace(solver=solver)
        admitted, _, diagnostic = p.probe(runner, self.root, "Parallel", "NEW")
        self.assertFalse(admitted)
        self.assertIsNotNone(diagnostic)
        self.assertEqual(len(calls), 2)
        self.assertTrue(calls[1][1]["native"])
        runner.solver = lambda *args, **kwargs: response("unknown\n")
        self.assertTrue(p.probe(runner, self.root, "SingleQuery", "UF")[0])

    def runner(self):
        runner = object.__new__(p.Runner)
        runner.args = SimpleNamespace(cores="4", output=self.root)
        runner.identity = {"binaries": {"certify": "same"}}
        return runner

    def test_cached_runs_require_matching_input_identity_and_untruncated_logs(self):
        runner = self.runner()
        def execute(command, **kwargs):
            kwargs["stdout"].write(b"sat\n")
            return subprocess.CompletedProcess(command, 0)
        with patch.object(p.subprocess, "run", side_effect=execute) as run:
            first = runner.run(self.root, "run", ["fake"], fingerprint=b"one")
            self.assertEqual(runner.run(self.root, "run", ["fake"], fingerprint=b"one"), first)
            self.assertEqual(run.call_count, 1)
            self.assertEqual(runner.run(self.root, "run", ["fake"], fingerprint=b"one", interpret=False)["text"], "")
            self.assertEqual(runner.run(self.root, "run", ["fake"], fingerprint=b"one")["answers"], ["sat"])
            self.assertEqual(run.call_count, 1)
            record = self.root / "run.json"
            saved = json.loads(record.read_text())
            saved.update(text="stale", answers=[], malformed=True)
            build.write_json(record, saved)
            self.assertEqual(runner.run(self.root, "run", ["fake"], fingerprint=b"one")["answers"], ["sat"])
            self.assertEqual(run.call_count, 1)
            Path(first["stdout"]).write_bytes(b"")
            runner.run(self.root, "run", ["fake"], fingerprint=b"one")
            self.assertEqual(run.call_count, 2)
            runner.run(self.root, "run", ["fake"], fingerprint=b"two")
            self.assertEqual(run.call_count, 3)
            runner.identity = {"binaries": {"certify": "changed"}}
            runner.run(self.root, "run", ["fake"], fingerprint=b"two")
            self.assertEqual(run.call_count, 4)

    def test_solver_uses_packaged_profile_and_keeps_each_input(self):
        runner = self.runner()
        runner.inputs = self.root / "inputs"
        calls = []
        runner.container = lambda *args, **kwargs: calls.append((args, kwargs)) or response("sat\n")
        for index, track in enumerate(build.TRACKS):
            directory = self.root / "cells" / track / "UF" / f"selection-{index}"
            result = runner.solver(directory, "solver", track, "UF", b"(check-sat)")
            self.assertEqual(Path(result["input"]).read_bytes(), b"(check-sat)")
            self.assertEqual(calls[-1][0][-1][0], "/submission/run-" + build.TRACKS[track][0])
        self.assertEqual(len(list(runner.inputs.rglob("*.smt2"))), 5)
        runner.solver(self.root / "cells/SingleQuery/UF", "native", "SingleQuery", "UF", b"", native=True)
        self.assertIn("/submission/bin/axiom-smt-certify", calls[-1][0][-1])

    def test_container_has_private_readonly_mounts_no_network_and_a_deadline(self):
        runner = self.runner()
        runner.podman = ["podman"]
        runner.package, runner.inputs, runner.image = self.root / "package", self.root / "inputs", "image"
        with patch.object(runner, "run", return_value=response("sat\n")) as run:
            runner.container(self.root, "solver", ["/submission/run-incremental"])
        command = run.call_args.args[2]
        self.assertIn("--network=none", command)
        self.assertIn("--read-only", command)
        self.assertEqual(command[command.index("--timeout")+1], "22")
        self.assertEqual(command[-9:], ["/bin/sh", "-c", 'ulimit -v 16000000 && exec "$@"', "sh",
                                       "/usr/bin/timeout", "-s", "9", "20", "/submission/run-incremental"])
        self.assertIn(str(runner.package) + ":/submission:ro", command)
        with patch.object(runner, "run", return_value=response("", 125)), self.assertRaises(RuntimeError):
            runner.container(self.root, "solver", [])

    def test_core_validation_rejects_foreign_names_without_reference_and_checks_empty_core(self):
        source = self.root / "core.smt2"
        source.write_text('(assert (! false :named a))(check-sat)(get-unsat-core)')
        runner = SimpleNamespace(args=SimpleNamespace(scrambler="scrambler", reference="cvc5"))
        runner.run = lambda *args, **kwargs: self.fail("foreign name reached a tool")
        self.assertFalse(p.validate_core(runner, self.root, source, response("unsat\n(b)"))[0])
        reduced = self.root / "reduced.smt2"
        reduced.write_text("(assert false)(check-sat)")
        runner.run = lambda directory, label, *args, **kwargs: (dict(response(""), stdout=str(reduced))
                     if label == "core-reduction" else response("unsat\n"))
        self.assertTrue(p.validate_core(runner, self.root, source, response("unsat\n(a)"))[0])
        runner.run = lambda directory, label, *args, **kwargs: (dict(response(""), stdout=str(reduced))
                     if label == "core-reduction" else response("sat\n"))
        self.assertFalse(p.validate_core(runner, self.root, source, response("unsat\n(a)"))[0])

    def test_model_validation_requires_judge_success_and_uses_the_solver_response(self):
        output = self.root / "model.out"
        output.write_text("sat\n()\n")
        runner = SimpleNamespace(args=SimpleNamespace(dolmen="dolmen"))
        runner.run = lambda *args, **kwargs: response("", 1)
        self.assertFalse(p.validate_model(runner, self.root, self.root / "input", {"stdout": str(output)})[0])
        calls = []
        runner.run = lambda *args, **kwargs: calls.append(kwargs) or response("")
        self.assertTrue(p.validate_model(runner, self.root, self.root / "input", {"stdout": str(output)})[0])
        self.assertEqual(calls[0]["data"], b"sat\n()\n")

    def test_core_reference_uses_single_query_mode_and_retries_only_undecided_results(self):
        source, reduced = self.root / "source.smt2", self.root / "reduced.smt2"
        source.write_text('(assert (! false :named a))(check-sat)(get-unsat-core)')
        reduced.write_text('(assert false)(check-sat)')
        for first, retries in (("", 1), ("unknown\n", 1), ("sat\n", 0), ("unsat\n", 0)):
            calls = []
            def run(directory, label, command, **kwargs):
                calls.append((label, command, kwargs))
                if label == "core-reduction":
                    return dict(response(""), stdout=str(reduced))
                return response("unsat\n" if label == "core-reference-long" else first)
            runner = SimpleNamespace(args=SimpleNamespace(scrambler="scrambler", reference="cvc5"), run=run)
            valid, _ = p.validate_core(runner, self.root, source, response("unsat\n(a)"))
            self.assertEqual(valid, first != "sat\n")
            self.assertEqual(len(calls), 2 + retries)
            self.assertIn("--no-incremental", calls[1][1])
            self.assertNotIn("--incremental", calls[1][1])
            if retries:
                self.assertEqual(calls[-1][2]["seconds"], p.REFERENCE_SECONDS)
    def test_evidence_table_records_exact_entries_and_failure_reasons(self):
        cell = dict(track="SingleQuery", logic="UF", admitted=True, entered=False, fixtures=[], selections=[],
                    reasons=["wrong answer"], evidence=str(self.root / "cell.json"))
        path = self.root / "table.tsv"
        p.write_table(path, [cell])
        with path.open() as stream:
            row = next(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual((row["admitted"], row["entered"], row["reason"]), ("yes", "no", "wrong answer"))

    def selection_runner(self, raw, answer, reference="sat\n", prepared=None):
        source = self.root / "inputs/non-incremental/UF/test.smt2"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(raw)
        prepared_path = self.root / "prepared.smt2"
        prepared_path.write_bytes(raw if prepared is None else prepared)
        reduced = self.root / "reduced.smt2"
        reduced.write_text("(assert false)(check-sat)")
        runner = SimpleNamespace(args=SimpleNamespace(selection_manifest=self.root / "manifest.json",
                                 scrambler="scrambler", reference="cvc5", dolmen="dolmen", z3=None), calls=[])
        def run(directory, label, command, **kwargs):
            runner.calls.append((label, command, kwargs))
            if label == "prepare":
                return dict(response(""), stdout=str(prepared_path))
            if label == "core-reduction":
                return dict(response(""), stdout=str(reduced))
            if label == "core-reference":
                return response("unsat\n")
            return response(reference) if label == "reference" else response("")
        def solver(directory, label, track, logic, data, **kwargs):
            directory.mkdir(parents=True, exist_ok=True)
            path, output = directory / "input.smt2", directory / "solver.out"
            path.write_bytes(data)
            output.write_text(answer)
            return dict(response(answer), input=str(path), stdout=str(output))
        runner.run, runner.solver = run, solver
        row = dict(id="non-incremental/UF/test.smt2", input={"sha256": build.digest(source)})
        return runner, row

    def core_reference_cell(self, judgment, answer="unsat\n(a)\n", declared=True):
        raw = b"(assert (! false :named a))(check-sat)"
        if declared:
            raw = b"(set-info :status unsat)" + raw
        runner, row = self.selection_runner(raw, answer, reference="unknown\n")
        runner.args.output, runner.args.prior_evidence = self.root, self.root
        run = runner.run
        runner.run = lambda directory, label, *args, **kwargs: (
            judgment if label in ("core-reference", "core-reference-long")
            else run(directory, label, *args, **kwargs))
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)), \
             patch.object(p, "selection_rows", return_value=[row]):
            return p.validate_pair(runner, "UnsatCore", "UF", [], {})

    def assert_unconfirmed_core(self, judgment):
        cell = self.core_reference_cell(judgment)
        self.assertTrue(cell["entered"])
        sample = cell["selections"][0]
        self.assertIsNone(sample["core_valid"])
        self.assertEqual(sample["unconfirmed"], 1)
        self.assertEqual(sample["reasons"], [])
        self.assertEqual(sample["warnings"], ["core unconfirmed by reference"])
        cell["evidence"] = "cells/UnsatCore/UF/result.json"
        table = self.root / "core-evidence.tsv"
        p.write_table(table, [cell])
        with table.open() as stream:
            row = next(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual((row["entered"], row["cores_valid"], row["cores_total"], row["unconfirmed"]),
                         ("yes", "0", "1", "1"))

    def test_unknown_core_reference_is_an_unconfirmed_warning(self):
        self.assert_unconfirmed_core(response("unknown\n"))

    def test_timed_out_core_reference_is_an_unconfirmed_warning(self):
        self.assert_unconfirmed_core(response("", -9))

    def test_failed_core_reference_is_an_unconfirmed_warning(self):
        self.assert_unconfirmed_core(response('(error "reference failed")\n', 1))

    def test_unconfirmed_core_does_not_count_its_unconfirmed_answer_twice(self):
        cell = self.core_reference_cell(response("unknown\n"), declared=False)
        self.assertTrue(cell["entered"])
        sample = cell["selections"][0]
        self.assertEqual(sample["unconfirmed"], 1)
        self.assertEqual(sample["warnings"], ["reference undetermined (1 responses)",
                                             "core unconfirmed by reference"])

    def test_satisfiable_core_reference_blocks_entry(self):
        cell = self.core_reference_cell(response("sat\n"))
        self.assertFalse(cell["entered"])
        sample = cell["selections"][0]
        self.assertIs(sample["core_valid"], False)
        self.assertEqual(sample["unconfirmed"], 0)
        self.assertIn("core validation failed", sample["reasons"])

    def test_malformed_core_blocks_entry_without_unconfirmed_warning(self):
        cell = self.core_reference_cell(response("unknown\n"), "unsat\n((a))\n")
        self.assertFalse(cell["entered"])
        sample = cell["selections"][0]
        self.assertIs(sample["core_valid"], False)
        self.assertEqual(sample["unconfirmed"], 0)
        self.assertEqual(sample["warnings"], [])
        self.assertIn("core validation failed", sample["reasons"])

    def test_foreign_core_name_blocks_entry_without_unconfirmed_warning(self):
        cell = self.core_reference_cell(response("unknown\n"), "unsat\n(b)\n")
        self.assertFalse(cell["entered"])
        sample = cell["selections"][0]
        self.assertIs(sample["core_valid"], False)
        self.assertEqual(sample["unconfirmed"], 0)
        self.assertEqual(sample["warnings"], [])
        self.assertIn("core validation failed", sample["reasons"])

    def test_selection_uses_reference_only_for_missing_status_and_records_wrong_answers(self):
        runner, row = self.selection_runner(b"(set-logic UF)(check-sat)", "unsat\n", reference="sat\n")
        result = p.validate_selection(runner, self.root / "case", "SingleQuery", "UF", row)
        self.assertEqual(result["wrong"], 1)
        self.assertIn("wrong answer", result["reasons"])
        self.assertIn("reference", [label for label, _, _ in runner.calls])
        self.assertIn("--fp-exp", next(command for label, command, _ in runner.calls if label == "reference"))
        runner, row = self.selection_runner(b"(set-info :status sat)(check-sat)", "sat\n")
        self.assertEqual(p.validate_selection(runner, self.root / "known", "Parallel", "UF", row)["reasons"], [])
        self.assertNotIn("reference", [label for label, _, _ in runner.calls])

    def test_unresolved_reference_is_reported_and_source_hashes_are_checked(self):
        runner, row = self.selection_runner(b"(check-sat)", "sat\n", reference="unknown\n")
        result = p.validate_selection(runner, self.root / "case", "SingleQuery", "UF", row)
        self.assertEqual(result["reasons"], [])
        self.assertEqual(result["warnings"], ["reference undetermined (1 responses)"])
        self.assertEqual(result["unconfirmed"], 1)
        row["input"]["sha256"] = "wrong"
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            p.validate_selection(runner, self.root / "bad", "SingleQuery", "UF", row)

    def test_unknown_candidate_needs_no_decided_reference_vote(self):
        runner, row = self.selection_runner(b"(check-sat)", "unknown\n", reference="unknown\n")
        result = p.validate_selection(runner, self.root / "case", "SingleQuery", "UF", row)
        self.assertEqual(result["reasons"], [])
        self.assertIn("reference", [label for label, _, _ in runner.calls])

    def test_long_reference_confirms_or_contradicts_a_previously_unconfirmed_answer(self):
        for verdict, wrong in [("sat\n", 0), ("unsat\n", 1)]:
            with self.subTest(verdict=verdict):
                runner, row = self.selection_runner(b"(check-sat)", "sat\n", reference="unknown\n")
                run = runner.run
                runner.run = lambda directory, label, *args, **kwargs: (response(verdict) if label == "reference-300"
                                                                       else run(directory, label, *args, **kwargs))
                result = p.validate_selection(runner, self.root / "long", "SingleQuery", "UF", row)
                self.assertEqual(result["wrong"], wrong)
                self.assertEqual(result["unconfirmed"], 0)
                self.assertEqual(result["reasons"], ["wrong answer"] if wrong else [])
                self.assertEqual(len(result["reference_followups"]), 1)

    def test_reference_fallback_preserves_declared_statuses_and_incremental_positions(self):
        runner = SimpleNamespace(args=SimpleNamespace(reference="cvc5", z3="z3"), calls=[])
        def run(directory, label, command, **kwargs):
            runner.calls.append((label, command, kwargs))
            return response("unknown\nunsat\n" if label == "reference-300" else "unsat\nsat\nunsat\n")
        runner.run = run
        expected, followups = p.complete_reference(runner, self.root, self.root / "input.smt2",
                                                   ["sat", "unknown", "unknown"], ["sat", "unsat", "sat"])
        self.assertEqual(expected, ["sat", "unsat", "unsat"])
        self.assertEqual(p.answer_findings(response("sat\nunsat\nsat\n"), expected, "Incremental")[0], 1)
        self.assertEqual(len(followups), 2)
        self.assertEqual([call[0] for call in runner.calls], ["reference-300", "z3-300"])
        self.assertTrue(all(call[2]["seconds"] == 300 for call in runner.calls))
        self.assertEqual(runner.calls[1][1], ["z3", "-smt2", self.root / "input.smt2"])

    def test_confirmed_or_unknown_solver_responses_do_not_trigger_long_references(self):
        runner = SimpleNamespace(args=SimpleNamespace(reference="cvc5", z3="z3"),
                                 run=lambda *a, **kw: self.fail("unnecessary reference run"))
        for expected, answers in [(["sat"], ["sat"]), (["unknown"], ["unknown"]), (["unknown"], [])]:
            with self.subTest(expected=expected, answers=answers):
                self.assertEqual(p.complete_reference(runner, self.root, self.root / "input", expected, answers),
                                 (expected, []))

    def test_undecided_fallbacks_leave_a_count_without_exclusion(self):
        runner, row = self.selection_runner(b"(check-sat)", "sat\n", reference="unknown\n")
        runner.args.z3 = "z3"
        run = runner.run
        runner.run = lambda directory, label, *args, **kwargs: (response("unknown\n") if label in ("reference-300", "z3-300")
                                                               else run(directory, label, *args, **kwargs))
        result = p.validate_selection(runner, self.root / "both", "SingleQuery", "UF", row)
        self.assertEqual((result["unconfirmed"], result["wrong"], result["reasons"]), (1, 0, []))
        self.assertEqual(len(result["reference_followups"]), 2)

    def test_harness_faults_and_unconfirmed_responses_are_nonfatal_pair_warnings(self):
        directory = self.root / "cells/Incremental/UF"
        directory.mkdir(parents=True)
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root))
        for warning in ["preparation failed (exit -11)", "reference undetermined (1 responses)"]:
            sample = dict(reasons=[], warnings=[warning])
            with self.subTest(warning=warning), \
                 patch.object(p, "probe", return_value=(True, response("sat\n"), None)), \
                 patch.object(p, "selection_rows", return_value=[{"id": "incremental/UF/example.smt2"}]), \
                 patch.object(p, "validate_selection", return_value=sample):
                cell = p.validate_pair(runner, "Incremental", "UF", [], {})
            self.assertTrue(cell["entered"])
            self.assertEqual(cell["warnings"], ["incremental/UF/example.smt2: " + warning])

    def test_unknown_is_an_official_fixture_failure_even_without_a_wrong_answer(self):
        directory = self.root / "cells/SingleQuery/FP"
        directory.mkdir(parents=True)
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root, prior_evidence=self.root),
                                 solver=lambda *a, **kw: response("unknown\n"))
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)):
            cell = p.validate_pair(runner, "SingleQuery", "FP", [dict(track="SingleQuery", logic="UF", expected="unsat")],
                                   {"benchmarks": []})
        self.assertFalse(cell["entered"])
        self.assertEqual(cell["fixtures"][0]["wrong"], 0)
        self.assertEqual(cell["reasons"], ["official fixture failed: unsat"])

    def test_unsat_requires_a_core_despite_the_nonfatal_reference_policy(self):
        raw = b"(set-info :status unsat)(assert (! false :named a))(check-sat)"
        for text, rc in [('unsat\n(error "no core")\n', 1), ("unsat\n", 137)]:
            with self.subTest(text=text, rc=rc):
                runner, row = self.selection_runner(raw, text)
                solver, run = runner.solver, runner.run
                runner.solver = lambda *args, **kwargs: dict(solver(*args, **kwargs), rc=rc)
                runner.run = lambda directory, label, *args, **kwargs: (response("unknown\n") if label == "core-reference"
                                                                       else run(directory, label, *args, **kwargs))
                result = p.validate_selection(runner, self.root / "core", "UnsatCore", "UF", row)
                self.assertIs(result["core_valid"], False)
                self.assertIn("core validation failed", result["reasons"])

    def test_fixture_protocol_error_fails_even_when_its_status_matches(self):
        directory = self.root / "cells/SingleQuery/UF"
        directory.mkdir(parents=True)
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root, prior_evidence=self.root),
                                 solver=lambda *a, **kw: response('sat\n(error "failed")\n'))
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)):
            cell = p.validate_pair(runner, "SingleQuery", "UF", [dict(track="SingleQuery", logic="OTHER", expected="sat")],
                                   {"benchmarks": []})
        self.assertFalse(cell["entered"])
        self.assertEqual(cell["reasons"], ["official fixture failed: sat"])

    def test_partial_refresh_requires_complete_matching_official_evidence(self):
        division_path = self.root / "divisions.json"
        division_path.write_text("{}")
        manifest = self.root / "manifest.json"
        manifest.write_text("{}")
        pin = self.root / "logs/official-ci-source-pins.json"
        pin.parent.mkdir()
        pin.write_text("{}")
        args = SimpleNamespace(only=[], output=self.root, commit="cae672790", selection_manifest=manifest,
                               prior_evidence=self.root, resume=True)
        runner = SimpleNamespace(identity={"binaries": "frozen"})
        requested = [("SingleQuery", "UF"), ("Incremental", "UF")]
        self.assertEqual(p.refresh_pairs(args, runner, division_path, requested), (requested, {}))
        evidence = dict(commit=args.commit, identity=runner.identity, divisions_sha256=build.digest(division_path),
                        manifest_sha256=build.digest(manifest), ci_source_pins_sha256=build.digest(pin),
                        cells=[dict(track=t, logic=l) for t, l in requested])
        path = self.root / "evidence.json"
        build.write_json(path, evidence)
        args.only = ["Incremental:UF"]
        selected, retained = p.refresh_pairs(args, runner, division_path, requested)
        self.assertEqual(selected, [("Incremental", "UF")])
        self.assertEqual(set(retained), set(requested))
        for field in ["commit", "identity", "divisions_sha256", "manifest_sha256", "ci_source_pins_sha256"]:
            changed = dict(evidence, **{field: "changed"})
            build.write_json(path, changed)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "matching"):
                p.refresh_pairs(args, runner, division_path, requested)
        build.write_json(path, evidence)
        args.resume = False
        with self.assertRaisesRegex(ValueError, "matching"):
            p.refresh_pairs(args, runner, division_path, requested)
        args.resume, args.only = True, ["SingleQuery:FRESH"]
        with self.assertRaisesRegex(ValueError, "unofficial"):
            p.refresh_pairs(args, runner, division_path, requested)
        args.only = ["Incremental:UF"]
        evidence["cells"].pop()
        build.write_json(path, evidence)
        with self.assertRaisesRegex(ValueError, "every official"):
            p.refresh_pairs(args, runner, division_path, requested)

    def test_preparation_failure_is_recorded_without_a_solver_run(self):
        runner, row = self.selection_runner(b"(check-sat)", "sat\n")
        run = runner.run
        runner.run = lambda directory, label, *args, **kwargs: (response("", -11) if label == "prepare"
                                                               else run(directory, label, *args, **kwargs))
        runner.solver = lambda *args, **kwargs: self.fail("failed preparation reached the solver")
        (self.root / "failed").mkdir()
        result = p.validate_selection(runner, self.root / "failed", "Incremental", "UF", row)
        self.assertEqual(result["reasons"], [])
        self.assertEqual(result["warnings"], ["preparation failed (exit -11)"])
        self.assertIsNone(result["result"])
        self.assertIsNotNone(result["reference"])
        cell = dict(track="Incremental", logic="UF", admitted=True, entered=False, fixtures=[],
                    selections=[result], reasons=result["reasons"], evidence=str(self.root / "failed/result.json"))
        p.write_table(self.root / "table.tsv", [cell])
        with (self.root / "table.tsv").open() as stream:
            evidence = next(csv.DictReader(stream, delimiter="\t"))
        self.assertEqual((evidence["selected"], evidence["executed"], evidence["decided"]), ("1", "0", "0"))

    def test_revision_refresh_preserves_environment_fixture_coverage_and_cell_identity(self):
        division_path, manifest = self.root / "divisions.json", self.root / "manifest.json"
        division_path.write_text("{}")
        manifest.write_text("{}")
        logs = self.root / "logs"
        logs.mkdir()
        pin = logs / "official-ci-source-pins.json"
        pin.write_text("{}")
        fixtures = [dict(track="SingleQuery", expected="sat")]
        build.write_json(logs / "official-ci-replay.json", dict(cases=fixtures))
        original = dict(track="SingleQuery", logic="UF", admitted=True,
                        fixtures=[dict(result=dict(input_sha256=hashlib.sha256(p.fixture_input("UF", "sat")).hexdigest(),
                                                   identity={"binaries": "old"}))])
        evidence = dict(commit="cae672790", identity=dict(rootfs="same", binaries="old", payload="old"),
                        divisions_sha256=build.digest(division_path), manifest_sha256=build.digest(manifest),
                        ci_source_pins_sha256=build.digest(pin), cells=[original])
        build.write_json(self.root / "evidence.json", evidence)
        args = SimpleNamespace(only=["SingleQuery:UF"], output=self.root, commit="80aa8c6f9", refresh=True,
                               selection_manifest=manifest, prior_evidence=self.root, resume=True)
        runner = SimpleNamespace(identity=dict(rootfs="same", binaries="new", payload="new"))
        requested = [("SingleQuery", "UF")]
        selected, retained = p.refresh_pairs(args, runner, division_path, requested)
        self.assertEqual(selected, requested)
        self.assertEqual(retained[requested[0]], original)
        changed = SimpleNamespace(identity=dict(rootfs="different", binaries="new"))
        with self.assertRaisesRegex(ValueError, "rootfs"):
            p.refresh_pairs(args, changed, division_path, requested)
        fixtures.append(dict(track="SingleQuery", expected="unsat"))
        build.write_json(logs / "official-ci-replay.json", dict(cases=fixtures))
        with self.assertRaisesRegex(ValueError, "fixture coverage"):
            p.refresh_pairs(args, runner, division_path, requested)
        for key, value in (("only", []), ("resume", False)):
            changed = SimpleNamespace(**dict(vars(args), **{key: value}))
            with self.assertRaisesRegex(ValueError, "requires --only and --resume"):
                p.refresh_pairs(changed, runner, division_path, requested)

    def test_final_package_reuse_requires_the_current_binary_receipt(self):
        config, receipt = dict(provisional=True), dict(binaries={"certify": "new"})
        with tarfile.open(self.root / "axiom-smt.tar.gz", "w:gz") as archive:
            for name, value in (("participations.json", config), ("build-receipt.json", receipt)):
                path = self.root / name
                build.write_json(path, value)
                archive.add(path, arcname="axiom-smt/" + name)
        p.verify_final_package(self.root, config, receipt)
        for changed_config, changed_receipt in (({}, receipt), (config, dict(binaries={"certify": "old"}))):
            with self.assertRaisesRegex(ValueError, "final package differs"):
                p.verify_final_package(self.root, changed_config, changed_receipt)

    def test_preparation_cannot_add_checks_and_incremental_gets_its_header(self):
        runner, row = self.selection_runner(b"(set-info :status sat)(check-sat)", "sat\n")
        result = p.validate_selection(runner, self.root / "case", "Incremental", "UF", row)
        self.assertTrue(Path(result["result"]["input"]).read_bytes().startswith(b"(set-option :print-success true)"))
        runner, row = self.selection_runner(b"(check-sat)", "sat\n", prepared=b"(check-sat)(check-sat)")
        with self.assertRaisesRegex(ValueError, "number of checks"):
            p.validate_selection(runner, self.root / "bad", "SingleQuery", "UF", row)

    def test_model_and_core_selection_judges_are_required_for_published_artifacts(self):
        for track, raw, answer, key in [
            ("ModelValidation", b"(set-info :status sat)(check-sat)", "sat\n()\n", "model_valid"),
            ("UnsatCore", b"(set-info :status unsat)(assert (! false :named a))(check-sat)", "unsat\n(a)\n", "core_valid"),
        ]:
            runner, row = self.selection_runner(raw, answer)
            with self.subTest(track=track):
                result = p.validate_selection(runner, self.root / track, track, "UF", row)
                self.assertIs(result[key], True)
                self.assertEqual(result["reasons"], [])

    def test_pair_entry_requires_fixtures_and_selection_checks_and_skips_unsupported(self):
        directory = self.root / "cells/SingleQuery/UF"
        directory.mkdir(parents=True)
        fixture = self.root / "benchmarks/official-ci/SingleQuery-UF-sat.smt2"
        fixture.parent.mkdir(parents=True)
        fixture.write_bytes(b"(set-logic UF)(check-sat)")
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root, prior_evidence=self.root),
                                 solver=lambda *a, **kw: response("sat\n"))
        fixtures = [dict(track="SingleQuery", logic="UF", expected="sat", input_sha256=build.digest(fixture))]
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)):
            cell = p.validate_pair(runner, "SingleQuery", "UF", fixtures, {"benchmarks": []})
            self.assertTrue(cell["entered"])
            runner.solver = lambda *a, **kw: response("unsat\n")
            cell = p.validate_pair(runner, "SingleQuery", "UF", fixtures, {"benchmarks": []})
            self.assertFalse(cell["entered"])
            self.assertEqual(cell["fixtures"][0]["wrong"], 1)
        with patch.object(p, "probe", return_value=(False, response(""), None)):
            cell = p.validate_pair(runner, "SingleQuery", "UF", fixtures, {"benchmarks": []})
            self.assertFalse(cell["admitted"])
            self.assertEqual(cell["selections"], [])

    def test_package_reuse_checks_revision_source_payload_and_archive_identity(self):
        source = self.root / "source"
        source.mkdir()
        (source / "solver.rs").write_bytes(b"solver source")
        package = self.root / "run/unpacked/axiom-smt"
        package.mkdir(parents=True)
        (package / "solver").write_bytes(b"binary")
        receipt = dict(commit="cae672790", source_sha256={"solver.rs": build.digest(source / "solver.rs")})
        build.write_json(package / "build-receipt.json", receipt)
        build.write_json(package / "hashes.json", {"solver": build.digest(package / "solver")})
        archive = self.root / "package.tar.gz"
        with tarfile.open(archive, "w:gz") as packed:
            packed.add(package, arcname="axiom-smt")
        args = SimpleNamespace(package=archive, output=self.root / "run", source_dir=source, commit="cae672790")
        with patch.object(p.tarfile.TarFile, "extractall", side_effect=AssertionError("rewrote reused executables")):
            self.assertEqual(p.prepare_package(args), (package, receipt))
        args.commit = "000000000"
        with self.assertRaisesRegex(ValueError, "revision"):
            p.prepare_package(args)
        args.commit = "cae672790"
        (source / "solver.rs").write_bytes(b"changed source")
        with self.assertRaisesRegex(ValueError, "solver source"):
            p.prepare_package(args)
        (source / "solver.rs").write_bytes(b"solver source")
        (package / "solver").write_bytes(b"changed binary")
        with self.assertRaisesRegex(ValueError, "payload hash"):
            p.prepare_package(args)
        (package / "hashes.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "differs from archive"):
            p.prepare_package(args)

    def test_selection_validation_failure_excludes_an_admitted_pair(self):
        directory = self.root / "cells/ModelValidation/UF"
        directory.mkdir(parents=True)
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root))
        sample = dict(reasons=["model validation failed"], warnings=[])
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)), \
             patch.object(p, "selection_rows", return_value=[{"id": "non-incremental/UF/example.smt2"}]), \
             patch.object(p, "validate_selection", return_value=sample):
            cell = p.validate_pair(runner, "ModelValidation", "UF", [], {})
        self.assertFalse(cell["entered"])
        self.assertEqual(cell["reasons"], ["non-incremental/UF/example.smt2: model validation failed"])

    def test_ci_templates_extend_to_new_logics_and_verify_original_bytes(self):
        fixtures = []
        for expected in ("sat", "unsat"):
            fixture = dict(track="SingleQuery", logic="UF", expected=expected)
            path = p.fixture_path(self.root, fixture)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(p.fixture_input("UF", expected))
            fixture["input_sha256"] = build.digest(path)
            fixtures.append(fixture)
        p.validate_ci_fixtures(self.root, fixtures)
        directory = self.root / "cells/SingleQuery/FRESH"
        directory.mkdir(parents=True)
        calls = []
        def solver(directory, label, track, logic, raw):
            calls.append(raw)
            return response("unsat\n" if b"(assert false)" in raw else "sat\n")
        runner = SimpleNamespace(args=SimpleNamespace(output=self.root, prior_evidence=self.root), solver=solver)
        with patch.object(p, "probe", return_value=(True, response("sat\n"), None)):
            cell = p.validate_pair(runner, "SingleQuery", "FRESH", fixtures, {"benchmarks": []})
        self.assertTrue(cell["entered"])
        self.assertEqual(calls, [b"(set-logic FRESH)(check-sat)", b"(set-logic FRESH)(assert false)(check-sat)"])
        path.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            p.validate_ci_fixtures(self.root, fixtures)
        fixtures[-1]["input_sha256"] = build.digest(path)
        with self.assertRaisesRegex(ValueError, "template differs"):
            p.validate_ci_fixtures(self.root, fixtures)
        with self.assertRaisesRegex(ValueError, "fixture status"):
            p.fixture_input("UF", "unknown")


if __name__ == "__main__":
    unittest.main()
