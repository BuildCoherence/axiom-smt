"""Pilot runner behaviour on fixture receipts and stand-in solvers; none of these inputs is pilot evidence."""

import json
import os
import re
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import division_pilot as pilot  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

AFTER = "2026-10-02T00:00:00+00:00"


def population():
    rows = []
    for family in range(6):
        for index, status in enumerate(("sat", "unsat", "unknown")):
            rows.append({"id": f"non-incremental/QF_UF/f{family}/{index}.smt2", "logic": "QF_UF", "status": status,
                         "profile": "fits", "selected": False})
    for index in range(3, 23):
        rows.append({"id": f"non-incremental/QF_UF/f0/{index}.smt2", "logic": "QF_UF",
                     "status": gate.KNOWN[index % 2], "profile": "fits", "selected": False})
    rows.append({"id": "non-incremental/QF_AX/a/0.smt2", "logic": "QF_AX", "status": "unsat", "profile": "fits",
                 "selected": False})
    return rows


def stand_in(directory, name, body):
    path = directory / name
    path.write_text(f"#!/bin/sh\n{body}\n")
    path.chmod(0o755)
    return path


class SplitTest(unittest.TestCase):
    def test_commands_skip_strings_symbols_and_comments(self):
        data = b'; (assert c)\n(set-info :source "a ) (b")\n(declare-fun |x)| () Bool)(assert |x)|)\n(check-sat)'
        self.assertEqual(pilot.top_level_commands(data),
                         [b'(set-info :source "a ) (b")', b"(declare-fun |x)| () Bool)", b"(assert |x)|)",
                          b"(check-sat)"])

    def test_core_keeps_background_and_named_assertions_only(self):
        data = b"(declare-fun p () Bool)(assert p)(assert (not p))(assert true)(check-sat)"
        self.assertEqual(pilot.core_script(data, {0, 2}),
                         b"(declare-fun p () Bool)\n(assert p)\n(assert true)\n(check-sat)\n")
        self.assertEqual(pilot.core_script(data, set()), b"(declare-fun p () Bool)\n(check-sat)\n")


class ChooseTest(unittest.TestCase):
    def test_four_by_status_from_distinct_families_in_label_order(self):
        rows = population()
        chosen = pilot.choose_originals(rows, lambda identity: True)
        self.assertEqual(sorted(row["status"] for row in chosen), ["sat"] * 4 + ["unsat"] * 4)
        for status in gate.KNOWN:
            families = [row["id"].split("/")[2] for row in chosen if row["status"] == status]
            self.assertEqual(len(set(families)), 4)
        self.assertEqual(chosen, pilot.choose_originals(list(reversed(rows)), lambda identity: True))

    def test_rows_absent_from_a_seed_or_outside_the_profile_are_not_chosen(self):
        rows = population()
        for row in rows:
            if "/f0/" in row["id"]:
                row["profile"] = "outside"
        chosen = pilot.choose_originals(rows, lambda identity: "/f5/" not in identity)
        self.assertFalse(any("/f0/" in row["id"] for row in chosen))
        self.assertFalse(any("/f5/" in row["id"] for row in chosen))
        with self.assertRaises(ValueError):
            pilot.choose_originals(rows, lambda identity: not any(f"/f{n}/" in identity for n in (3, 4, 5)))


class RunTest(unittest.TestCase):
    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.root = Path(self.scratch.name)
        self.input = self.root / "a.smt2"
        self.input.write_bytes(b"(check-sat)\n")
        entry = {"id": "non-incremental/QF_UF/f0/1.smt2", "seed": gate.SEEDS[0], "status": "unsat",
                 "input": str(self.input), "input_sha256": selection.digest(self.input)}
        self.protocol = {"limit_seconds": 5, "schedule": [entry]}
        self.key = pilot.key(entry)

    def tearDown(self):
        self.scratch.cleanup()

    def test_pin_mismatch_is_refused_durably_without_a_receipt(self):
        binary = stand_in(self.root, "solver", "echo unsat")
        altered = self.root / "altered.smt2"
        altered.write_bytes(b"(check-sat)\n; planted\n")
        pilot.run_sweep(self.protocol, self.root / "out", binary, None, None, {self.key: altered})
        pilot.run_sweep(self.protocol, self.root / "wrong-binary", binary, "0" * 64)
        for directory in ("out", "wrong-binary"):
            events = [json.loads(line) for line in (self.root / directory / "ledger.jsonl").read_bytes().splitlines()]
            self.assertEqual([event["event"] for event in events], ["refused"])
            self.assertFalse((self.root / directory / "sweep").exists())

    def test_answers_parse_only_a_single_legal_status_line(self):
        cases = {"echo unsat": ("unsat", "complete"), "printf 'sat\\nsat\\n'": (None, "complete"),
                 "echo maybe": (None, "complete"), "kill -9 $$": (None, "crash")}
        for body, expected in cases.items():
            with self.subTest(body=body):
                result = pilot.solve(stand_in(self.root, "solver", body), self.input, 5)
                self.assertEqual((result["answer"], result["execution"]), expected)

    def test_runs_are_pinned_to_the_given_core(self):
        core = sorted(os.sched_getaffinity(0))[-1]
        result = pilot.solve(stand_in(self.root, "solver", "grep Cpus_allowed_list /proc/$$/status"), self.input, 5,
                             (core,))
        self.assertEqual(result["stdout"].split()[-1], str(core))

    def test_timeout_kills_the_group_and_records_no_answer(self):
        result = pilot.solve(stand_in(self.root, "solver", "echo sat; sleep 30"), self.input, 1)
        self.assertEqual((result["answer"], result["execution"]), (None, "timeout"))
        self.assertLess(result["wall_seconds"], 10)


class AssembleTest(unittest.TestCase):
    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.output = Path(self.scratch.name)
        self.rows = population()
        chosen = pilot.choose_originals(self.rows, lambda identity: True)
        self.schedule = [{"id": row["id"], "seed": seed, "status": row["status"]} for row in chosen
                         for seed in gate.SEEDS]
        declaration = {"p": "0.01", "event": gate.RISK_EVENT, "method": "per-query-binomial-union",
                       "confidence": "0.95", "future_events": len(self.rows), "declared_at": "2026-10-01T00:00:00+00:00",
                       "population": "fixture rows", "assumptions": ["fixture"]}
        protocol = {"track": "SingleQuery", "division": "QF_Equality", "inventory": "unused", "schedule": self.schedule,
                    "binaries": {"default": {"sha256": "d" * 64}}, "declaration": declaration,
                    "declaration_sha256": pilot.sha(pilot.canonical(declaration))}
        pilot.write_new(self.output / "protocol.json", protocol)
        for entry in self.schedule:
            self.receipt(pilot.evidence_dir(self.output), entry, entry["status"])
        patcher = mock.patch.object(gate, "inventory_population", lambda output, track: self.rows)
        patcher.start()
        self.addCleanup(patcher.stop)

    def tearDown(self):
        self.scratch.cleanup()

    def receipt(self, directory, entry, answer, stage="sweep", **changes):
        pilot.write_new(directory / stage / pilot.receipt_name(entry),
                        {"id": entry["id"], "seed": entry["seed"], "limit_seconds": gate.SWEEP_SECONDS,
                         "answer": answer, "execution": "complete", "stderr_bytes": 0, "memory_overrun": False,
                         "observed_at": AFTER, **changes})

    def test_refused_entry_stays_in_the_denominator_as_missing(self):
        entry = self.schedule[0]
        pilot.append_event(pilot.evidence_dir(self.output, "missing") / "ledger.jsonl",
                           {"event": "refused", "entry": pilot.key(entry)})
        base = gate.evaluate(pilot.assemble(self.output))
        result = gate.evaluate(pilot.assemble(self.output, ["missing"]))
        sweep = result["conditions"]["known_status_sweep"]
        self.assertIn(pilot.key(entry), sweep["evidence_ids"])
        self.assertEqual(sweep["required"], base["conditions"]["known_status_sweep"]["required"])
        self.assertEqual(result["pilot"]["outcomes"]["missing"], 1)
        admission = {run["seed"] for run in pilot.assemble(self.output)["runs"] if run["stage"] == "admission"}
        self.assertEqual(admission, {gate.SEEDS[0]})
        self.assertTrue(base["pilot"]["passed"])
        self.assertFalse(result["pilot"]["passed"])

    def test_fault_receipt_replaces_the_base_receipt(self):
        entry = next(entry for entry in self.schedule if entry["status"] == "unsat")
        self.receipt(pilot.evidence_dir(self.output, "wrong"), entry, "sat")
        result = gate.evaluate(pilot.assemble(self.output, ["wrong"]))
        self.assertEqual(result["conditions"]["known_status_sweep"]["status"], gate.FAIL)
        self.assertIn(pilot.key(entry), result["conditions"]["known_status_sweep"]["evidence_ids"])
        self.assertEqual(result["pilot"]["outcomes"]["wrong"], 1)

    def test_certify_answers_audit_or_veto_unsat_answers(self):
        unsat = [entry for entry in self.schedule if entry["status"] == "unsat"]
        vetoed, timed_out = unsat[0]["id"], unsat[-1]["id"]
        directory = pilot.evidence_dir(self.output)
        for entry in unsat:
            if entry["id"] == vetoed:
                self.receipt(directory, entry, "unknown", "certify")
            elif entry["id"] == timed_out:
                self.receipt(directory, entry, None, "certify", execution="timeout")
            else:
                self.receipt(directory, entry, "unsat", "certify")
        certificates = pilot.assemble(self.output)["certificates"]
        self.assertEqual(certificates["rejected"], sorted(pilot.key(e) for e in unsat if e["id"] == vetoed))
        self.assertEqual(set(certificates["audited_ids"]), {e["id"] for e in unsat} - {vetoed, timed_out})
        self.assertEqual(gate.evaluate(pilot.assemble(self.output))["conditions"]["certificates"]["status"], gate.FAIL)

    def test_only_unsat_runs_with_a_certify_rerun_are_audited(self):
        directory = pilot.evidence_dir(self.output)
        entry = next(entry for entry in self.schedule if entry["status"] == "sat")
        self.receipt(directory, entry, "unsat", "certify")
        self.assertEqual(pilot.assemble(self.output)["certificates"], {"strength": "lemma", "sat_lrat": False,
                                                                       "audited_ids": [], "rejected": []})

    def test_replay_reproduces_retained_verdicts_and_names_a_tampered_one(self):
        pilot.report(self.output, "base")
        self.assertEqual(pilot.replay(self.output), {})
        path = self.output / "reports" / "base.json"
        retained = json.loads(path.read_bytes())
        retained["conditions"]["admission"]["status"] = gate.PASS
        path.write_bytes(json.dumps(retained).encode())
        self.assertEqual(list(pilot.replay(self.output)), ["base.json"])

    def test_pilot_report_never_enters_the_division(self):
        result = pilot.report(self.output, "base")
        self.assertTrue(result["pilot"]["passed"])
        self.assertFalse(result["division_entered"])
        self.assertIn("never enters a division", result["pilot_note"])
        self.assertEqual(result["expected_value"]["independent_originals"], gate.PILOT_SIZE)
        self.assertEqual(result["expected_value"]["strata"][0]["population"], len(self.rows))
        self.assertEqual(result["conditions"]["fuzzing"]["status"], gate.INCOMPLETE)

    def test_each_model_attempt_takes_a_fresh_job_identity(self):
        entry = self.schedule[0] | {"input": "a.smt2", "input_sha256": "0" * 64}
        protocol = {"schedule": [entry]}
        binary = stand_in(self.output, "binary", "echo sat")
        identities = []

        def validate(argv, **_):
            identities.append(argv[3])
            Path(argv[-1]).write_text("{}")

        with mock.patch.object(pilot.subprocess, "run", validate):
            for _ in range(2):
                for path in (self.output / "models").glob("*"):
                    path.unlink()
                pilot.run_models(protocol, self.output, binary, [pilot.key(entry)])
        self.assertEqual(len(set(identities)), 2)
        self.assertTrue(all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", identity) for identity in identities))

    def test_bound_fuzz_ledgers_reach_the_gate_input(self):
        ledger = self.output / "cases.jsonl"
        ledger.write_bytes(b"")
        pilot.bind_fuzz(pilot.evidence_dir(self.output), ledger, "d" * 64)
        pilot.bind_fuzz(pilot.evidence_dir(self.output, "planted"), ledger, "e" * 64)
        self.assertEqual([c["binary_sha256"] for c in pilot.assemble(self.output, ["planted"])["fuzz"]],
                         ["d" * 64, "e" * 64])
        self.assertEqual(pilot.assemble(self.output)["fuzz"][0]["sha256"], selection.digest(ledger))

    def test_certify_reruns_only_unsat_answers_on_the_pinned_build(self):
        for entry in self.schedule:
            entry["input"] = str(self.output / "protocol.json")
        build = stand_in(self.output, "certify", "echo unsat")
        protocol = {"limit_seconds": 5, "schedule": self.schedule,
                    "binaries": {"certify": {"path": str(build), "sha256": selection.digest(build)}}}
        pilot.run_certify(protocol, pilot.evidence_dir(self.output))
        rerun = {pilot.key(receipt) for receipt in pilot.load_receipts(self.output / "receipts" / "certify").values()}
        self.assertEqual(rerun, {pilot.key(entry) for entry in self.schedule if entry["status"] == "unsat"})
        protocol["binaries"]["certify"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            pilot.run_certify(protocol, pilot.evidence_dir(self.output))


class CoreTest(unittest.TestCase):
    SCRIPT = b"(set-option :print-success false)(set-logic QF_UF)(declare-fun p () Bool)(assert p)(assert (not p))" \
             b"(check-sat)(exit)"

    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.root = Path(self.scratch.name)
        self.input = self.root / "a.smt2"
        self.input.write_bytes(self.SCRIPT)
        entry = {"id": "non-incremental/QF_UF/f0/1.smt2", "seed": gate.SEEDS[0], "status": "unsat",
                 "input": str(self.input), "input_sha256": selection.digest(self.input)}
        self.key = pilot.key(entry)
        self.protocol = {"limit_seconds": 5, "schedule": [entry], "binaries": {}}
        references = {name: str(stand_in(self.root, name, "echo unsat")) for name in pilot.REFERENCE_ARGS}
        patcher = mock.patch.dict(pilot.qbench.REFERENCE_BINARIES, references)
        patcher.start()
        self.addCleanup(patcher.stop)

    def tearDown(self):
        self.scratch.cleanup()

    def build(self, body):
        binary = stand_in(self.root, "uc", body)
        self.protocol["binaries"]["unsat-core"] = {"path": str(binary), "sha256": selection.digest(binary)}

    def receipts(self):
        return [json.loads(path.read_bytes()) for path in sorted((self.root / "out" / "cores").glob("*.receipt"))]

    def test_track_form_names_every_assertion_after_the_core_option(self):
        named, names = pilot.unsat_core_input(self.SCRIPT)
        self.assertEqual(named, b"(set-option :print-success false)\n(set-option :produce-unsat-cores true)\n"
                                b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert (! p :named smtcomp1))\n"
                                b"(assert (! (not p) :named smtcomp2))\n(check-sat)\n(get-unsat-core)\n(exit)\n")
        self.assertEqual(names, ["smtcomp1", "smtcomp2"])

    def test_returned_core_maps_to_ordinals_or_is_refused(self):
        names = ["smtcomp1", "smtcomp2", "smtcomp3"]
        self.assertEqual(pilot.parse_core(b"unsat\n(smtcomp3 |smtcomp1|)\n", names), ([0, 2], None))
        for response in (b"sat\n", b"unsat\n", b"unsat\n(smtcomp4)\n", b"unsat\n(smtcomp1 smtcomp1)\n",
                         b"unknown\n(smtcomp1)\n"):
            with self.subTest(response=response):
                keep, problem = pilot.parse_core(response, names)
                self.assertIsNone(keep)
                self.assertTrue(problem)

    def test_candidate_core_is_resolved_by_both_references(self):
        self.build("printf 'unsat\\n(smtcomp2)\\n'")
        pilot.run_candidate_core(self.protocol, self.root / "out", self.key)
        (receipt,) = self.receipts()
        self.assertEqual((receipt["producer"], receipt["kept_assertions"]), ("candidate", [1]))
        self.assertEqual(receipt["resolve"], {"cvc5": "unsat", "z3": "unsat"})
        self.assertEqual(receipt["candidate"]["assertions"], 2)
        (core,) = [path for path in (self.root / "out" / "cores").glob("*.smt2") if ".named." not in path.name]
        self.assertEqual(core.read_bytes(), b"(set-option :print-success false)\n(set-logic QF_UF)\n"
                                            b"(declare-fun p () Bool)\n(assert (not p))\n(check-sat)\n(exit)\n")

    def test_a_response_that_is_no_core_is_receipted_as_an_error(self):
        self.build("echo sat")
        pilot.run_candidate_core(self.protocol, self.root / "out", self.key)
        (receipt,) = self.receipts()
        self.assertEqual(receipt["resolve"], {"candidate": "error"})
        self.assertIn("not UNSAT", receipt["candidate"]["problem"])
        self.build("echo unsat; sleep 30")
        self.protocol["limit_seconds"] = 1
        pilot.run_candidate_core(self.protocol, self.root / "slow", self.key)
        (slow,) = [json.loads(p.read_bytes()) for p in (self.root / "slow" / "cores").glob("*.receipt")]
        self.assertEqual((slow["resolve"], slow["candidate"]["problem"]), ({"candidate": "error"}, "timeout"))
        self.build("echo unsat")
        self.protocol["binaries"]["unsat-core"]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            pilot.run_candidate_core(self.protocol, self.root / "other", self.key)

    def test_an_explicit_limit_replaces_the_run_limit_for_the_core_run(self):
        self.build("sleep 2; printf 'unsat\\n(smtcomp2)\\n'")
        self.protocol["limit_seconds"] = 1
        bounded, limits = pilot.bounded, []

        def recorded(argv, seconds, cores=None):
            limits.append((Path(argv[0]).name, seconds))
            return bounded(argv, seconds, cores)

        with mock.patch.object(pilot, "bounded", side_effect=recorded):
            pilot.run_candidate_core(self.protocol, self.root / "out", self.key, 10)
        (receipt,) = self.receipts()
        self.assertEqual((receipt["candidate"]["problem"], receipt["kept_assertions"]), (None, [1]))
        self.assertEqual([seconds for _, seconds in limits], [10, 10, 10])


if __name__ == "__main__":
    unittest.main()
