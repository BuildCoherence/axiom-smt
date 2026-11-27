"""Sweep runner behaviour on fixture inputs and stand-in solvers; none of these inputs is sweep evidence."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import division_pilot as pilot  # noqa: E402
import division_scramble as scramble  # noqa: E402
import division_sweep as sweep  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

CORE = sorted(os.sched_getaffinity(0))[:1]


def stand_in(directory, name, body):
    path = directory / name
    path.write_text(f"#!/bin/sh\n{body}\n")
    path.chmod(0o755)
    return path


def row(identity, status, selected, logic="QF_UF"):
    return {"id": identity, "logic": logic, "status": status, "profile": "fits", "selected": selected}


class ScheduleTest(unittest.TestCase):
    def test_every_original_runs_and_only_selected_rows_run_at_each_seed(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            rows = [row("non-incremental/QF_UF/f/a.smt2", "sat", True), row("non-incremental/QF_UF/f/b.smt2", "unsat",
                    False), row("non-incremental/QF_AX/f/c.smt2", "sat", True, "QF_AX")]
            scrambled = {seed: root / f"s{seed}" for seed in gate.SEEDS}
            for base in [root / "orig", *scrambled.values()]:
                (base / "non-incremental/QF_UF/f").mkdir(parents=True)
                (base / "non-incremental/QF_UF/f/a.smt2").write_bytes(b"(check-sat)\n")
            entries = sweep.schedule_for(rows, root / "orig", scrambled)
            self.assertEqual([(e["id"][-6:], e["seed"]) for e in entries],
                             [("a.smt2", sweep.ORIGINAL)] + [("a.smt2", seed) for seed in gate.SEEDS]
                             + [("b.smt2", sweep.ORIGINAL)])
            self.assertIsNone(entries[-1]["input_sha256"])
            self.assertEqual(sweep.arguments(entries[0]), ("--competition",))
            self.assertEqual(sweep.arguments(entries[1]), pilot.COMPETITION_ARGS)


class SweepFixture(unittest.TestCase):
    """Stand-in solvers, a fixture schedule, and the evidence directory of one sweep."""

    ANSWER = 'grep -q ":status sat" "$2" && echo sat || echo unsat'

    def setUp(self):
        self.scratch = tempfile.TemporaryDirectory()
        self.root = Path(self.scratch.name)
        inputs = {}
        for status in gate.KNOWN:
            inputs[status] = self.root / f"{status}.smt2"
            inputs[status].write_bytes(f"(set-info :status {status})(check-sat)\n".encode())
        plan = (("unsat", "unsat"), ("sat", "sat"), ("unsat", "sat"), ("unsat", "unsat"))
        self.schedule = [{"id": f"non-incremental/QF_UF/f/{index}.smt2", "seed": sweep.ORIGINAL, "status": status,
                          "input": str(inputs[kind]), "input_sha256": selection.digest(inputs[kind])}
                         for index, (kind, status) in enumerate(plan)]
        self.schedule.insert(0, {**self.schedule[0], "id": "non-incremental/QF_UF/f/missing.smt2",
                                 "input": str(self.root / "missing.smt2"), "input_sha256": None})
        self.directory = self.root / "out"

    def tearDown(self):
        self.scratch.cleanup()

    def protocol(self, default, certify="echo unsat"):
        binaries = {}
        for name, body in (("default", default), ("certify", certify)):
            path = stand_in(self.root, name, body)
            binaries[name] = {"path": str(path), "sha256": selection.digest(path)}
        return {"limit_seconds": 5, "schedule": self.schedule, "binaries": binaries}

    def launcher(self):
        return sweep.Launcher(CORE, self.directory / "ledger.jsonl")

    def events(self):
        return [json.loads(line)["event"] for line in (self.directory / "ledger.jsonl").read_bytes().splitlines()]

    def names(self, stage):
        return sorted(name.split("/")[-1] for name in pilot.load_receipts(self.directory / stage))


class RunTest(SweepFixture):
    def test_missing_input_is_refused_and_the_first_wrong_answer_stops_launches(self):
        self.assertFalse(sweep.run_sweep(self.protocol(self.ANSWER), self.directory, self.launcher()))
        self.assertEqual(self.events(), ["refused", "wrong"])
        self.assertEqual(self.names("sweep"), ["0.smt2@original", "1.smt2@original", "2.smt2@original"])

    def test_an_input_changed_after_the_schedule_is_frozen_is_refused(self):
        del self.schedule[0]
        changed = self.root / "changed.smt2"
        changed.write_bytes(b"(set-info :status unsat)(check-sat)\n")
        self.schedule[0] = {**self.schedule[0], "input": str(changed), "input_sha256": selection.digest(changed)}
        changed.write_bytes(b"(set-info :status unsat)(assert false)(check-sat)\n")
        del self.schedule[2:]
        self.assertTrue(sweep.run_sweep(self.protocol(self.ANSWER), self.directory, self.launcher()))
        self.assertEqual(self.events(), ["refused"])
        self.assertEqual(self.names("sweep"), ["1.smt2@original"])

    def test_originals_run_in_plain_competition_mode(self):
        protocol = self.protocol('echo "$1" | grep -qx -- --competition && echo unsat || echo unknown')
        del self.schedule[2:4]
        self.assertTrue(sweep.run_sweep(protocol, self.directory, self.launcher()))
        answers = {receipt["answer"] for receipt in pilot.load_receipts(self.directory / "sweep").values()}
        self.assertEqual(answers, {"unsat"})

    def test_each_model_validation_takes_one_core_of_the_sweep(self):
        protocol = self.protocol(self.ANSWER)
        del self.schedule[0]
        self.assertFalse(sweep.run_sweep(protocol, self.directory, self.launcher()))
        seen = []
        with mock.patch.object(pilot, "run_models", lambda *args: seen.append((args[3], args[4]))):
            sweep.run_models(protocol, self.directory, [20, 21, 36])
        self.assertTrue(seen)
        self.assertTrue(all(len(group) == 1 and group[0] in (20, 21, 36) for _, group in seen), seen)
        self.assertEqual(sorted(name for names, _ in seen for name in names), sorted(
            name for name, receipt in pilot.load_receipts(self.directory / "sweep").items()
            if receipt["answer"] == "sat"))

    def test_a_failed_model_launch_is_logged_with_its_last_error_line(self):
        protocol = self.protocol(self.ANSWER)
        del self.schedule[0]
        sweep.run_sweep(protocol, self.directory, self.launcher())

        def failed(*args):
            raise subprocess.CalledProcessError(1, ["validate"], stderr=b"Traceback\nRuntimeError: preflight\n")

        with mock.patch.object(pilot, "run_models", failed):
            sweep.run_models(protocol, self.directory, [20])
        events = [json.loads(line) for line in (self.directory / "ledger.jsonl").read_bytes().splitlines()]
        self.assertEqual({(e["event"], e["exit"], e["stderr"]) for e in events if e["event"] != "wrong"},
                         {("model-harness-failure", 1, "RuntimeError: preflight")})
        with mock.patch.object(pilot.subprocess, "run") as run:
            pilot.run_models(protocol, self.directory, Path(protocol["binaries"]["default"]["path"]),
                             [pilot.key(self.schedule[1])])
        self.assertEqual(run.call_args.kwargs["stderr"], subprocess.PIPE)

    def test_certify_reruns_only_unsat_answers_and_stops_on_a_wrong_one(self):
        del self.schedule[3]
        protocol = self.protocol(self.ANSWER)
        self.assertTrue(sweep.run_sweep(protocol, self.directory, self.launcher()))
        self.assertTrue(sweep.run_certify(protocol, self.directory, self.launcher()))
        self.assertEqual(self.names("certify"), ["0.smt2@original", "3.smt2@original"])
        self.directory = self.root / "again"
        protocol = self.protocol(self.ANSWER, "echo sat")
        sweep.run_sweep(protocol, self.directory, self.launcher())
        self.assertFalse(sweep.run_certify(protocol, self.directory, self.launcher()))
        self.assertEqual(self.names("certify"), ["0.smt2@original"])
        self.assertEqual(self.events()[-1], "wrong")


class AssembleTest(unittest.TestCase):
    def test_forecast_samples_each_logic_and_the_input_carries_no_pilot(self):
        rows = [row(f"non-incremental/QF_UF/f/{i}.smt2", "unsat", i < 2) for i in range(5)]
        rows += [row(f"non-incremental/QF_AX/f/{i}.smt2", "sat", False, "QF_AX") for i in range(3)]
        declaration = {"p": "0.01", "event": gate.RISK_EVENT, "method": "per-query-binomial-union",
                       "confidence": "0.95", "future_events": len(rows), "declared_at": "2026-10-01T00:00:00+00:00",
                       "population": "fixture rows", "assumptions": ["fixture"]}
        with tempfile.TemporaryDirectory() as scratch, \
                mock.patch.object(gate, "inventory_population", lambda output, track: rows):
            output = Path(scratch)
            pilot.write_new(output / "protocol.json", {
                "track": "SingleQuery", "division": "QF_Equality", "inventory": "unused", "schedule": [],
                "binaries": {"default": {"sha256": "d" * 64}}, "declaration": declaration,
                "declaration_sha256": pilot.sha(pilot.canonical(declaration))})
            result = sweep.assemble(output)
        self.assertNotIn("pilot", result)
        self.assertEqual(result["forecast"], {"population": 8, "strata": [
            {"name": "QF_AX", "population": 3, "ids": [r["id"] for r in rows[5:]]},
            {"name": "QF_UF", "population": 5, "ids": [r["id"] for r in rows[:2]]}]})


class StageTest(SweepFixture):
    """The selection-limit runs, the declared core sample, adopted model reports and bound fuzz ledgers."""

    def test_selection_limit_runs_take_the_long_schedule_and_stop_on_a_wrong_answer(self):
        del self.schedule[0]
        protocol = {**self.protocol(self.ANSWER), "long_schedule": self.schedule[:2], "long_limit_seconds": 7}
        self.assertTrue(sweep.run_sweep(protocol, self.directory, self.launcher(), sweep.LONG_STAGE))
        long_runs = pilot.load_receipts(self.directory / "long")
        self.assertEqual(sorted(name.split("/")[-1] for name in long_runs), ["0.smt2@original", "1.smt2@original"])
        self.assertEqual({(r["stage"], r["limit_seconds"]) for r in long_runs.values()}, {(sweep.LONG_STAGE, 7)})
        self.assertFalse((self.directory / "sweep").exists())
        protocol["long_schedule"] = self.schedule[2:]
        self.assertFalse(sweep.run_sweep(protocol, self.directory, self.launcher(), sweep.LONG_STAGE))
        self.assertEqual(self.events(), ["wrong"])

    def test_assembly_reports_selection_limit_runs_under_their_own_stage(self):
        del self.schedule[0]
        protocol = {**self.protocol(self.ANSWER), "long_schedule": self.schedule[:1], "long_limit_seconds": 7}
        sweep.run_sweep(protocol, self.directory, self.launcher(), sweep.LONG_STAGE)
        base = {"pilot": {}, "population": [], "track": "SingleQuery", "division": "QF_Equality", "runs": []}
        with mock.patch.object(pilot, "assemble", lambda output: json.loads(json.dumps(base))), \
                mock.patch.object(pilot, "evidence_dir", lambda output: self.directory):
            result = sweep.assemble(self.root)
        self.assertEqual([(run["stage"], run["limit_seconds"], run["answer"]) for run in result["runs"]],
                         [(sweep.LONG_STAGE, 7, "unsat")])

    def test_the_core_sample_and_the_selection_limit_runs_are_declared_at_freeze(self):
        rows = [{**row(f"non-incremental/QF_UF/f/{i}.smt2", "unsat" if i % 2 else "sat", i < 6)} for i in range(8)]
        schedule = [{"id": r["id"], "seed": seed, "status": r["status"]} for r in rows
                    for seed in (sweep.ORIGINAL, *gate.SEEDS)]
        long = sweep.long_schedule(rows, schedule)
        self.assertEqual([(e["id"][-6:], e["seed"]) for e in long], [(f"{i}.smt2", gate.SEEDS[0]) for i in range(6)])
        sample = sweep.core_sample(rows, schedule, 2)
        ordered = sorted((f"non-incremental/QF_UF/f/{i}.smt2" for i in (1, 3, 5)),
                         key=lambda identity: pilot.sha(identity.encode()))
        self.assertEqual(sample["names"], [f"{identity}@{gate.SEEDS[0]}" for identity in ordered[:2]])
        with self.assertRaisesRegex(ValueError, "only 3 selected UNSAT rows"):
            sweep.core_sample(rows, schedule, 4)
        with self.assertRaisesRegex(ValueError, "needs the unsat-core build"):
            sweep.freeze(self.root, self.root, {}, {"default": self.root}, self.root / "out", {}, cores=2)

    def core_protocol(self, resolve):
        names = [pilot.key(entry) for entry in self.schedule[1:3]]
        calls = []

        def candidate(protocol, directory, name, limit):
            calls.append((name, limit))
            stem = pilot.receipt_name(self.entry(name))[:-len(".json")]
            pilot.write_new(directory / "cores" / f"{stem}.abc.receipt", {"resolve": resolve})

        protocol = {**self.protocol(self.ANSWER), "core_sample": {"names": names}, "long_limit_seconds": 1200}
        return protocol, calls, candidate

    def entry(self, name):
        return {pilot.key(entry): entry for entry in self.schedule}[name]

    def test_a_core_a_reference_calls_sat_stops_the_core_sample(self):
        protocol, calls, candidate = self.core_protocol({"cvc5": "unsat", "z3": "unsat"})
        with mock.patch.object(pilot, "run_candidate_core", candidate):
            self.assertTrue(sweep.run_cores(protocol, self.directory, self.launcher()))
            self.assertTrue(sweep.run_cores(protocol, self.directory, self.launcher()))
        self.assertEqual(sorted(calls), sorted((name, 1200) for name in protocol["core_sample"]["names"]))
        self.directory = self.root / "again"
        protocol, calls, candidate = self.core_protocol({"cvc5": "unsat", "z3": "sat"})
        with mock.patch.object(pilot, "run_candidate_core", candidate):
            self.assertFalse(sweep.run_cores(protocol, self.directory, self.launcher()))
        self.assertEqual((len(calls), self.events()), (1, ["invalid-core"]))

    def test_adopted_model_reports_pin_the_build_the_input_and_the_dolmen_closure(self):
        sat_input = self.schedule[2]
        self.assertEqual((sat_input["status"], Path(sat_input["input"]).name), ("sat", "sat.smt2"))
        self.schedule[:] = [{**sat_input, "id": f"non-incremental/QF_UF/f/s{i}.smt2"} for i in range(5)]
        protocol = self.protocol(self.ANSWER)
        sweep.run_sweep(protocol, self.directory, self.launcher())
        source = self.root / "source"
        sat = [entry for entry in self.schedule if entry["status"] == "sat"]
        default = protocol["binaries"]["default"]["sha256"]
        toolchain = scramble.selection.digest(sweep.TOOLCHAIN)
        good = {"state": "valid", "candidate": {"sha256": default}, "original": {"sha256": sat[0]["input_sha256"]},
                "toolchain_sha256": toolchain}
        variants = [good, {**good, "candidate": {"sha256": "0" * 64}}, {**good, "state": "harness_failure"},
                    {**good, "original": {"sha256": "0" * 64}}, {**good, "toolchain_sha256": "0" * 64}]
        answered = [e for e in sat if pilot.key(e) in pilot.load_receipts(self.directory / "sweep")]
        self.assertEqual(len(answered), 5)
        for entry, report in zip(answered, variants):
            pilot.write_new(source / "models" / pilot.receipt_name(entry),
                            {**report, "original": {"sha256": entry["input_sha256"]}}
                            if report is good else report)
        self.assertEqual(sweep.adopt_models(protocol, self.directory, source),
                         {"adopted": 1, "left": len(answered) - 1})
        binding = self.directory / "models" / pilot.receipt_name(answered[0])
        self.assertEqual(json.loads(binding.with_suffix(".binding").read_bytes()),
                         {"id": answered[0]["id"], "seed": answered[0]["seed"]})
        self.assertEqual(sweep.adopt_models(protocol, self.directory, source), {"adopted": 0, "left": len(answered)})

    def test_a_fuzz_ledger_binds_only_when_every_candidate_run_used_the_default_build(self):
        protocol = self.protocol(self.ANSWER)
        default = protocol["binaries"]["default"]["sha256"]
        ledger = self.root / "cases.jsonl"
        rows = [{"outcomes": [{"role": "reference", "binary_sha256": "r" * 64},
                              {"role": "candidate", "binary_sha256": default}]}] * 2
        ledger.write_text("".join(json.dumps(r) + "\n" for r in rows))
        sweep.bind_fuzz(protocol, self.directory, [ledger])
        bound = json.loads((self.directory / "fuzz.json").read_bytes())
        self.assertEqual(bound, [{"path": str(ledger), "sha256": scramble.selection.digest(ledger), "logic": "QF_UF",
                                  "binary_sha256": default}])
        rows[1] = {"outcomes": [{"role": "candidate", "binary_sha256": "0" * 64}]}
        ledger.write_text("".join(json.dumps(r) + "\n" for r in rows))
        with self.assertRaisesRegex(ValueError, "other than the default build"):
            sweep.bind_fuzz(protocol, self.root / "other", [ledger])


if __name__ == "__main__":
    unittest.main()
