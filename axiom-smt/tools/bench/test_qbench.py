import contextlib
import importlib.util
import io
import json
import os
import subprocess
import tempfile
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
from types import SimpleNamespace


MODULE_PATH = Path(__file__).with_name("qbench.py")
spec = importlib.util.spec_from_file_location("qbench", MODULE_PATH)
qbench = importlib.util.module_from_spec(spec)
spec.loader.exec_module(qbench)


def row(result, wall, cpu):
    return {"result": result, "wall": wall, "cpu": cpu}


class FakeRunner:
    def __init__(self, responses):
        self.responses = {key: list(values) for key, values in responses.items()}
        self.calls = []

    def __call__(self, key, binary, instance, variant, timeout, cpu):
        self.calls.append((key, binary, instance, variant, timeout, cpu))
        return self.responses[(key, instance, timeout)].pop(0)


class SetInputTests(unittest.TestCase):
    def test_read_set_closes_input_and_preserves_filtering_and_order(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "set.txt"
            path.write_text("# comment\n\n  \n second.smt2 \nfirst.smt2\nsecond.smt2\n # indented\nlast.smt2")
            source = open(path)
            self.addCleanup(source.close)
            with patch.object(qbench, "open", return_value=source, create=True):
                instances = qbench.read_set(path)
            self.assertTrue(source.closed)
            self.assertEqual(instances, [
                "second.smt2", "first.smt2", "second.smt2", "# indented", "last.smt2",
            ])


class AbComparisonTests(unittest.TestCase):
    def test_real_mismatch_is_reported_inside_the_limit(self):
        runner = FakeRunner({
            ("base", "mismatch.smt2", 60.0): [row("sat", 1.0, 0.8)],
            ("candidate", "mismatch.smt2", 60.0): [row("unsat", 1.1, 0.9)],
        })

        comparisons = qbench.run_ab_comparison(
            ["mismatch.smt2"], sys.executable, sys.executable, "orig", 60.0, 120.0,
            [7], runner=runner,
        )
        report = qbench.format_ab_report(comparisons, "orig", 60.0, 120.0)

        self.assertIn("real status mismatches: 1", report)
        self.assertIn("boundary deltas: 0", report)
        self.assertIn("total solved-time delta excluding boundary instances: paired=0", report)
        self.assertEqual([call[0] for call in runner.calls], ["base", "candidate"])
        self.assertEqual({call[-1] for call in runner.calls}, {7})

    def test_boundary_flip_is_remeasured_with_paired_medians(self):
        runner = FakeRunner({
            ("base", "boundary.smt2", 60.0): [row("sat", 59.4, 58.0)],
            ("candidate", "boundary.smt2", 60.0): [row("timeout", 60.0, 59.8)],
            ("base", "boundary.smt2", 120.0): [
                row("sat", 61.25, 60.5), row("sat", 62.25, 61.5),
            ],
            ("candidate", "boundary.smt2", 120.0): [
                row("sat", 62.75, 62.0), row("sat", 63.75, 63.0),
            ],
        })

        comparisons = qbench.run_ab_comparison(
            ["boundary.smt2"], sys.executable, sys.executable, "orig", 60.0, 120.0,
            [11], runner=runner,
        )
        report = qbench.format_ab_report(comparisons, "orig", 60.0, 120.0)

        self.assertIn("real status mismatches: 0", report)
        self.assertIn("boundary deltas: 1", report)
        self.assertIn("cpu_delta=+1.5000s", report)
        self.assertIn("wall_delta=+1.5000s", report)
        self.assertNotIn("unresolved", report)
        self.assertEqual(
            [call[0] for call in runner.calls],
            ["base", "candidate", "candidate", "base", "base", "candidate"],
        )
        self.assertEqual({call[-1] for call in runner.calls}, {11})

    def test_all_clean_run_has_zero_mismatches_and_aggregate_delta(self):
        runner = FakeRunner({
            ("base", "one.smt2", 60.0): [row("sat", 1.1, 1.0)],
            ("candidate", "one.smt2", 60.0): [row("sat", 1.0, 0.9)],
            ("base", "two.smt2", 60.0): [row("unsat", 2.1, 2.0)],
            ("candidate", "two.smt2", 60.0): [row("unsat", 1.7, 1.6)],
        })

        comparisons = qbench.run_ab_comparison(
            ["one.smt2", "two.smt2"], sys.executable, sys.executable, "orig", 60.0,
            120.0, [5], runner=runner,
        )
        report = qbench.format_ab_report(comparisons, "orig", 60.0, 120.0)

        self.assertIn("real status mismatches: 0", report)
        self.assertIn("boundary deltas: 0", report)
        self.assertIn("total solved-time delta excluding boundary instances: paired=2", report)
        self.assertIn("cpu base=3.0000s candidate=2.5000s delta=-0.5000s percent=-16.67%", report)
        self.assertEqual(
            [(call[0], call[2]) for call in runner.calls],
            [("base", "one.smt2"), ("candidate", "one.smt2"),
             ("candidate", "two.smt2"), ("base", "two.smt2")],
        )

    def test_ab_help_records_the_development_protocol(self):
        stdout = io.StringIO()
        with patch.object(sys, "argv", ["qbench.py", "ab", "--help"]), \
                contextlib.redirect_stdout(stdout), self.assertRaises(SystemExit) as raised:
            qbench.main()
        self.assertEqual(raised.exception.code, 0)
        self.assertIn("sets/dev.txt", stdout.getvalue())
        self.assertIn("sets/comp2026.txt", stdout.getvalue())
        self.assertIn("matched BenchExec runs", stdout.getvalue())

    def test_start_order_inverts_pairs_without_changing_cpu_mapping(self):
        instances = [f"case-{index}.smt2" for index in range(5)]
        mappings = []
        for start_order in (0, 1):
            runner = FakeRunner({(key, instance, 60.0): [row("sat", 1.0, 0.8)]
                                 for key in ("base", "candidate") for instance in instances})
            comparisons = qbench.run_ab_comparison(
                instances, sys.executable, sys.executable, "orig", 60.0, 120.0, [7, 11],
                runner=runner, start_order=start_order,
            )
            mappings.append([comparison["pinned_cpu"] for comparison in comparisons])
            for index, comparison in enumerate(comparisons):
                self.assertEqual(comparison["initial_order"],
                                 list(qbench.ab_order(index, start_order)))
                calls = [call[0] for call in runner.calls if call[2] == comparison["instance"]]
                self.assertEqual(calls, comparison["initial_order"])
        self.assertEqual(mappings, [[7, 11, 7, 11, 7]] * 2)


    def test_metrics_recompute_known_wrong_answers_losses_and_fixed_population(self):
        def comparison(instance, base, candidate, expected="sat"):
            return {"instance": instance, "initial": {"base": base, "candidate": candidate},
                    "boundary": False, "extended": [], "expected": expected}

        first = [comparison("fast.smt2", row("sat", 4.0, 3.0), row("sat", 1.0, 0.8)),
                 comparison("slow.smt2", row("unsat", 1.0, 0.8),
                            row("unsat", 4.0, 3.0), "unsat"),
                 comparison("lost.smt2", row("sat", 1.0, 0.8), row("unknown", 2.0, 1.5)),
                 comparison("wrong.smt2", row("unsat", 1.0, 0.8), row("unsat", 1.0, 0.8))]
        summary = qbench.ab_summary(first, 60.0)
        self.assertEqual(summary["common_instances"], ["fast.smt2", "slow.smt2"])
        self.assertAlmostEqual(summary["geomean_wall_speedup"], 1.0)
        self.assertEqual(summary["arms"]["base"]["solved"], 3)
        self.assertEqual(summary["arms"]["base"]["wrong"], 1)
        self.assertEqual(summary["arms"]["candidate"]["solved"], 2)
        self.assertEqual(summary["arms"]["candidate"]["sat"], 1)
        self.assertEqual(summary["arms"]["candidate"]["unsat"], 1)
        self.assertEqual(summary["lost_solves"], ["lost.smt2"])
        self.assertEqual(summary["real_status_mismatches"], ["lost.smt2", "wrong.smt2"])
        self.assertEqual(len(summary["per_instance_deltas"]), 4)
        slow = next(delta for delta in summary["per_instance_deltas"]
                    if delta["instance"] == "slow.smt2")
        self.assertEqual(slow["wall_delta"], 3.0)
        second = [first[0], comparison("slow.smt2", row("unsat", 1.0, 0.8),
                                       row("unknown", 4.0, 3.0), "unsat")]
        metrics = qbench.fixed_population_metrics([first, second, first])
        self.assertEqual(metrics["instances"], ["fast.smt2"])
        self.assertEqual(metrics["geomeans"], [4.0, 4.0, 4.0])
        self.assertEqual(metrics["median_geomean"], 4.0)


    def test_unresolved_and_substantive_boundary_losses_are_not_noise(self):
        for base_wall, extended_result, noise in ((59.4, "timeout", False),
                                                   (20.0, "sat", False),
                                                   (59.4, "sat", True)):
            runner = FakeRunner({
                ("base", "edge.smt2", 60.0): [row("sat", base_wall, base_wall)],
                ("candidate", "edge.smt2", 60.0): [row("timeout", 60.0, 60.0)],
                ("base", "edge.smt2", 120.0): [row("sat", 61.0, 61.0)] * 3,
                ("candidate", "edge.smt2", 120.0): [row(extended_result, 62.0, 62.0)] * 3,
            })
            comparisons = qbench.run_ab_comparison(
                ["edge.smt2"], sys.executable, sys.executable, "orig", 60.0, 120.0,
                [7], boundary_repetitions=3, runner=runner,
            )
            summary = qbench.ab_summary(comparisons, 60.0)
            self.assertEqual(summary["lost_solves"], ["edge.smt2"])
            self.assertEqual(summary["per_instance_deltas"][0]["budget_edge_noise"], noise)
            self.assertEqual(summary["real_status_mismatches"], [] if noise else ["edge.smt2"])
            if extended_result == "timeout":
                self.assertIn("edge.smt2 unresolved", qbench.format_ab_report(
                    comparisons, "orig", 60.0, 120.0))
                self.assertEqual(summary["unresolved_boundaries"], ["edge.smt2"])


    def test_persisted_evidence_retains_every_pair_and_recomputes_summary(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            dataset = root / "extracted/non-incremental/QF_UF"
            dataset.mkdir(parents=True)
            (dataset / "edge.smt2").write_text("(set-info :status sat)\n(check-sat)\n")
            set_path, base_path, candidate_path = root / "set.txt", root / "base", root / "candidate"
            set_path.write_text("edge.smt2\n")
            base_path.write_bytes(b"base binary")
            candidate_path.write_bytes(b"candidate binary")
            base_path.chmod(0o755)
            candidate_path.chmod(0o755)
            runner = FakeRunner({
                ("base", "edge.smt2", 60.0): [row("sat", 59.5, 59.0)],
                ("candidate", "edge.smt2", 60.0): [row("timeout", 60.0, 60.0)],
                ("base", "edge.smt2", 120.0): [row("sat", 62.0, 61.0)] * 3,
                ("candidate", "edge.smt2", 120.0): [row("sat", 63.0, 62.0)] * 3,
            })
            output = root / "pairs.json"
            args = SimpleNamespace(set=str(set_path), base_bin=str(base_path),
                                   candidate_bin=str(candidate_path), variant="orig", timeout=60.0,
                                   extended_timeout=120.0, boundary_repetitions=3, cpus="7",
                                   start_order=1, out=str(output))
            original_run = qbench.run_ab_comparison

            def run(*values, **kwargs):
                return original_run(*values, runner=runner, **kwargs)

            with patch.dict(os.environ, {"AXIOM_SMT_DATA": str(root)}), \
                    patch.object(qbench, "run_ab_comparison", side_effect=run), \
                    patch.object(qbench, "_status_cache", {}), contextlib.redirect_stdout(io.StringIO()):
                qbench.cmd_ab(args)
            evidence = json.loads(output.read_text())
            self.assertEqual(evidence["schema"], qbench.AB_EVIDENCE_SCHEMA)
            self.assertEqual(evidence["config_sha256"],
                             qbench.digest_bytes(qbench.canonical(evidence["configuration"])))
            self.assertEqual(evidence["binaries"]["base"]["sha256"], qbench.digest_file(base_path))
            self.assertEqual(evidence["inputs"]["edge.smt2"]["sha256"],
                             qbench.digest_file(dataset / "edge.smt2"))
            comparisons = evidence["comparisons"]
            self.assertEqual(comparisons[0]["initial_order"], ["candidate", "base"])
            self.assertEqual(len(comparisons[0]["extended"]), 3)
            self.assertEqual(len(comparisons[0]["extended_orders"]), 3)
            self.assertEqual(evidence["summary"], qbench.ab_summary(comparisons, 60.0))
            with patch.dict(os.environ, {"AXIOM_SMT_DATA": str(root)}), \
                    patch.object(qbench, "_status_cache", {}), self.assertRaises(FileExistsError):
                qbench.cmd_ab(args)


    def test_strict_runner_keeps_raw_output_and_rejects_trailing_errors_and_nonzero_exit(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            dataset = root / "extracted/non-incremental/QF_UF"
            dataset.mkdir(parents=True)
            (dataset / "case.smt2").write_text("(check-sat)\n")
            binary = root / "solver"
            cpu = min(os.sched_getaffinity(0))
            for body, result in (("print('sat')", "sat"),
                                 ("print('sat'); print('(error bad)')", "malformed"),
                                 ("print('sat'); print('unsat')", "malformed"),
                                 ("print('sat'); sys.exit(1)", "crash")):
                binary.write_text(f"#!{sys.executable}\nimport sys\n{body}\nprint('diagnostic', file=sys.stderr)\n")
                binary.chmod(0o755)
                with patch.dict(os.environ, {"AXIOM_SMT_DATA": str(root)}):
                    measured = qbench.run_ab_one("candidate", str(binary), "case.smt2", "orig", 5.0, cpu)
                self.assertEqual(measured["result"], result)
                self.assertIn("sat", measured["stdout"])
                if result != "crash":
                    self.assertEqual(measured["stderr"], "diagnostic\n")
                self.assertEqual(measured["stdout_sha256"], qbench.digest_bytes(measured["stdout"].encode()))
                self.assertEqual(measured["pinned_cpu"], cpu)
                self.assertEqual(measured["command"],
                                 [str(binary), "--competition", str(dataset / "case.smt2")])
                self.assertEqual(measured["exit_code"], 1 if result == "crash" else 0)
                self.assertEqual(measured["answer"], "sat" if result == "sat" else None)


    def test_geomean_uses_fixed_wall_floor_and_empty_population_is_explicit(self):
        comparisons = [{"instance": "tiny.smt2", "initial": {
            "base": row("sat", 0.001, 0.001), "candidate": row("sat", 0.010, 0.010)},
                        "boundary": False, "extended": []}]
        self.assertAlmostEqual(qbench.ab_summary(comparisons, 60.0)["geomean_wall_speedup"], 0.5)
        self.assertIsNone(qbench.ab_geomean(comparisons, []))
        self.assertEqual(qbench.fixed_population_metrics([]),
                         {"instances": [], "count": 0, "geomeans": [], "median_geomean": None})


    def _status_evidence(self, initial, extended, expected):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            instance = "edge.smt2"
            (root / instance).write_text(
                f"(set-info :status {expected})\n(check-sat)\n")
            set_path, output = root / "set.txt", root / "pairs.json"
            set_path.write_text(instance + "\n")
            responses = {}
            for index, key in enumerate(("base", "candidate")):
                responses[(key, instance, 60.0)] = [
                    row(initial[index], 60.0 if extended else 1.0, 1.0)]
                responses[(key, instance, 120.0)] = [
                    row(pair[index], 65.0, 64.0) for pair in extended]
            runner = FakeRunner(responses)
            original_run = qbench.run_ab_comparison

            def run(*values, **kwargs):
                return original_run(*values, runner=runner, **kwargs)

            args = SimpleNamespace(set=str(set_path), base_bin=sys.executable,
                                   candidate_bin=sys.executable, variant="orig", timeout=60.0,
                                   extended_timeout=120.0,
                                   boundary_repetitions=max(1, len(extended)), cpus="7",
                                   start_order=0, out=str(output))
            stdout = io.StringIO()
            with patch.object(qbench, "variant_root", return_value=root), \
                    patch.object(qbench, "run_ab_comparison", side_effect=run), \
                    patch.object(qbench, "_status_cache", {}), \
                    contextlib.redirect_stdout(stdout):
                qbench.cmd_ab(args)
            return json.loads(output.read_text()), stdout.getvalue()

    def test_definitive_contradictions_are_mismatches_in_report_and_evidence(self):
        cases = (
            ("initial arms", ("sat", "unsat"), []),
            ("initial versus extended", ("sat", "timeout"),
             [("unsat", "unsat"), ("unsat", "unsat")]),
            ("extended arms reviewer case", ("timeout", "timeout"),
             [("sat", "unsat"), ("sat", "unsat")]),
            ("extended repetitions", ("timeout", "timeout"),
             [("sat", "sat"), ("unsat", "unsat")]),
            ("one arm repetitions", ("timeout", "timeout"),
             [("sat", "timeout"), ("unsat", "timeout")]),
        )
        for name, initial, extended in cases:
            for expected in ("unknown", "sat", "unsat"):
                for reverse in (False, True):
                    with self.subTest(shape=name, expected=expected, reverse=reverse):
                        first = initial[::-1] if reverse else initial
                        later = [pair[::-1] if reverse else pair for pair in extended]
                        evidence, report = self._status_evidence(first, later, expected)
                        summary = evidence["summary"]
                        self.assertEqual(summary["real_status_mismatches"], ["edge.smt2"])
                        self.assertIn("real status mismatches: 1\n  edge.smt2 base=", report)
                        self.assertEqual(evidence["comparisons"][0]["expected"], expected)
                        for index, key in enumerate(("base", "candidate")):
                            statuses = [first[index], *[pair[index] for pair in later]]
                            wrong = sum(result in qbench.SOLVED and
                                        expected in qbench.SOLVED and result != expected
                                        for result in statuses)
                            self.assertEqual(summary["arms"][key]["all_wrong"], wrong)

    def test_timeout_and_unknown_only_boundaries_are_not_mismatches(self):
        for expected in ("unknown", "sat", "unsat"):
            for initial, extended in (
                (("timeout", "timeout"), [("timeout", "timeout")] * 2),
                (("timeout", "unknown"), [("unknown", "timeout")] * 2),
            ):
                with self.subTest(expected=expected, initial=initial):
                    evidence, report = self._status_evidence(initial, extended, expected)
                    summary = evidence["summary"]
                    self.assertEqual(summary["real_status_mismatches"], [])
                    self.assertEqual(summary["unresolved_boundaries"], ["edge.smt2"])
                    self.assertIn("real status mismatches: 0", report)
                    self.assertIn("edge.smt2 unresolved", report)
                    self.assertEqual([summary["arms"][key]["all_wrong"]
                                      for key in ("base", "candidate")], [0, 0])


    def test_extended_wrong_answer_remains_a_mismatch(self):
        comparison = {"instance": "edge.smt2", "expected": "sat", "boundary": True,
                      "initial": {"base": row("timeout", 60.0, 60.0),
                                  "candidate": row("timeout", 60.0, 60.0)},
                      "extended": [{"base": row("unsat", 65.0, 64.0),
                                    "candidate": row("unsat", 66.0, 65.0)}]}
        summary = qbench.ab_summary([comparison], 60.0)
        self.assertEqual(summary["real_status_mismatches"], ["edge.smt2"])
        self.assertEqual(summary["unresolved_boundaries"], ["edge.smt2"])
        self.assertEqual(summary["arms"]["base"]["all_wrong"], 1)
        self.assertEqual(summary["arms"]["base"]["all_wall"], 125.0)
        self.assertEqual(summary["arms"]["base"]["initial_wall"], 60.0)




class BinaryLaunchTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.binary = self.root / "solver"
        self.binary.write_text(f"#!{sys.executable}\nprint('sat')\n")
        self.binary.chmod(0o755)
        self.instances = ["first.smt2", "second.smt2"]
        for instance in self.instances:
            (self.root / instance).write_text("(set-info :status sat)\n(check-sat)\n")
        self.set_file = self.root / "set.txt"
        self.set_file.write_text("\n".join(self.instances) + "\n")
        self.cpu = min(os.sched_getaffinity(0))
        self.argv = [
            "qbench.py", "ab", "--set", str(self.set_file),
            "--base-bin", str(self.binary), "--candidate-bin", str(self.binary),
            "--cpus", str(self.cpu), "--timeout", "5",
        ]

    def test_invalid_binaries_are_rejected_before_scheduling(self):
        missing = self.root / "missing"
        non_executable = self.root / "non-executable"
        non_executable.write_text("print('sat')\n")
        for invalid in (missing, non_executable, self.root):
            for command in ("ab-base", "ab-candidate", "run-axiom", "run-cvc5",
                            "run-z3", "run-yices", "scramble"):
                with self.subTest(binary=invalid, command=command):
                    references = dict(qbench.REFERENCE_BINARIES)
                    if command.startswith("ab-"):
                        argv = self.argv.copy()
                        option = "--base-bin" if command == "ab-base" else "--candidate-bin"
                        argv[argv.index(option) + 1] = str(invalid)
                    elif command.startswith("run-"):
                        solver = command.removeprefix("run-")
                        argv = [
                            "qbench.py", "run", "--set", str(self.set_file),
                            "--solvers", solver, "--axiom-bin", str(invalid),
                            "--out", str(self.root / "rows.tsv"), "--cpus", str(self.cpu),
                        ]
                        if solver != "axiom":
                            references[solver] = str(invalid)
                    else:
                        argv = [
                            "qbench.py", "scramble", "--set", str(self.set_file),
                            "--seed", "1", "--scrambler", str(invalid),
                        ]
                    with patch.object(sys, "argv", argv), \
                            patch.object(qbench, "REFERENCE_BINARIES", references), \
                            patch.object(qbench, "ThreadPoolExecutor") as pool, \
                            self.assertRaises(SystemExit) as raised:
                        qbench.main()
                    self.assertNotEqual(raised.exception.code, 0)
                    self.assertIn(str(invalid), str(raised.exception))
                    pool.assert_not_called()
                    self.assertFalse((self.root / "rows.tsv").exists())

    def test_executable_found_on_path_is_accepted(self):
        with patch.dict(os.environ, {"PATH": str(self.root)}):
            qbench.require_binary(self.binary.name)

    def test_ab_evidence_accepts_binaries_found_on_path(self):
        output = self.root / "pairs.json"
        argv = self.argv.copy()
        for option in ("--base-bin", "--candidate-bin"):
            argv[argv.index(option) + 1] = self.binary.name
        argv.extend(["--out", str(output)])
        with patch.dict(os.environ, {"PATH": str(self.root)}), \
                patch.object(sys, "argv", argv), \
                patch.object(qbench, "variant_root", return_value=self.root), \
                patch.object(qbench, "_status_cache", {}), \
                contextlib.redirect_stdout(io.StringIO()):
            qbench.main()
        evidence = json.loads(output.read_text())
        self.assertEqual(evidence["binaries"]["base"]["path"], str(self.binary.resolve()))
        self.assertEqual(evidence["summary"]["common_count"], 2)
        self.assertEqual(evidence["summary"]["real_status_mismatches"], [])
        for comparison in evidence["comparisons"]:
            for measured in comparison["initial"].values():
                self.assertEqual(measured["command"][0], self.binary.name)
                self.assertEqual(measured["pinned_cpu"], self.cpu)

    def test_ab_launch_failure_mid_run_exits_without_a_comparison(self):
        original_affinity = os.sched_getaffinity(0)
        real_popen = subprocess.Popen
        launches = []

        def launch(*args, **kwargs):
            launches.append(args[0])
            if len(launches) == 3:
                self.binary.unlink()
            return real_popen(*args, **kwargs)

        stdout = io.StringIO()
        with patch.object(sys, "argv", self.argv), \
                patch.object(qbench, "variant_root", return_value=self.root), \
                patch.object(qbench.subprocess, "Popen", side_effect=launch), \
                contextlib.redirect_stdout(stdout), self.assertRaises(SystemExit) as raised:
            qbench.main()
        self.assertEqual(len(launches), 3)
        self.assertIn("launch error", str(raised.exception))
        self.assertIn(str(self.binary), str(raised.exception))
        self.assertIn("second.smt2", str(raised.exception))
        self.assertEqual(stdout.getvalue(), "")
        self.assertEqual(os.sched_getaffinity(0), original_affinity)

    def test_run_launch_failure_mid_run_exits_without_a_solver_result(self):
        output = self.root / "rows.tsv"
        argv = [
            "qbench.py", "run", "--set", str(self.set_file), "--axiom-bin", str(self.binary),
            "--cpus", str(self.cpu), "--out", str(output),
        ]
        real_popen = subprocess.Popen
        launches = []

        def launch(*args, **kwargs):
            launches.append(args[0])
            if len(launches) == 2:
                self.binary.chmod(0o644)
            return real_popen(*args, **kwargs)

        with patch.object(sys, "argv", argv), \
                patch.object(qbench, "variant_root", return_value=self.root), \
                patch.object(qbench.subprocess, "Popen", side_effect=launch), \
                contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as raised:
            qbench.main()
        self.assertEqual(len(launches), 2)
        self.assertIn("launch error", str(raised.exception))
        self.assertIn(str(self.binary), str(raised.exception))
        self.assertIn("second.smt2", str(raised.exception))
        rows = qbench.read_rows([output])
        self.assertEqual([(r["instance"], r["result"]) for r in rows], [("first.smt2", "sat")])

    def test_bad_executable_format_is_a_launch_error(self):
        self.binary.write_text("not an executable\n")
        with patch.object(sys, "argv", self.argv), \
                patch.object(qbench, "variant_root", return_value=self.root), \
                self.assertRaises(SystemExit) as raised:
            qbench.main()
        self.assertIn("launch error", str(raised.exception))
        self.assertIn(str(self.binary), str(raised.exception))
        self.assertIn("first.smt2", str(raised.exception))

    def test_solver_inherits_cpu_and_caller_affinity_is_restored(self):
        observed = self.root / "affinity.txt"
        self.binary.write_text(
            f"#!{sys.executable}\nimport os\nfrom pathlib import Path\n"
            f"Path({str(observed)!r}).write_text(str(sorted(os.sched_getaffinity(0))))\n"
            "print('sat')\n"
        )
        original_affinity = os.sched_getaffinity(0)
        with patch.object(qbench, "variant_root", return_value=self.root):
            result = qbench.run_on_cpu(
                "axiom", "candidate", str(self.binary), "first.smt2", "orig", 5, self.cpu,
            )
        self.assertEqual(result["result"], "sat")
        self.assertEqual(observed.read_text(), str([self.cpu]))
        self.assertEqual(os.sched_getaffinity(0), original_affinity)

    def test_launch_failure_restores_calling_thread_affinity(self):
        original_affinity = os.sched_getaffinity(0)
        self.binary.unlink()
        with patch.object(qbench, "variant_root", return_value=self.root), \
                self.assertRaises(qbench.LaunchError) as raised:
            qbench.run_on_cpu(
                "axiom", "candidate", str(self.binary), "first.smt2", "orig", 5, self.cpu,
            )
        self.assertIn("launch error", str(raised.exception))
        self.assertEqual(os.sched_getaffinity(0), original_affinity)

    def test_timeout_remains_distinct_from_a_launch_error(self):
        self.binary.write_text(f"#!{sys.executable}\nimport time\ntime.sleep(10)\n")
        with patch.object(qbench, "variant_root", return_value=self.root):
            result = qbench.run_on_cpu(
                "axiom", "candidate", str(self.binary), "first.smt2", "orig", 0.1, self.cpu,
            )
        self.assertEqual(result["result"], "timeout")


    def test_concurrent_pairs_inherit_their_own_cpu(self):
        self.binary.write_text(
            f"#!{sys.executable}\nimport os, sys\nfrom pathlib import Path\n"
            "with open(str(Path(sys.argv[-1])) + '.affinity', 'a') as out:\n"
            "    out.write(str(sorted(os.sched_getaffinity(0))) + '\\n')\n"
            "print('sat')\n"
        )
        original_affinity = os.sched_getaffinity(0)
        cpus = sorted(original_affinity)[:2]
        with patch.object(qbench, "variant_root", return_value=self.root):
            comparisons = qbench.run_ab_comparison(
                self.instances, str(self.binary), str(self.binary), "orig", 5, 10, cpus,
            )
        for comparison in comparisons:
            observed = (self.root / (comparison["instance"] + ".affinity")).read_text().splitlines()
            self.assertEqual(observed, [str([comparison["pinned_cpu"]])] * 2)
            self.assertEqual(
                [comparison["initial"][key]["result"] for key in ("base", "candidate")],
                ["sat", "sat"],
            )
        self.assertEqual(os.sched_getaffinity(0), original_affinity)

    def test_scrambler_launch_failure_is_reported(self):
        self.binary.write_text("not an executable\n")
        source = self.root / "source"
        target = self.root / "target"
        source.mkdir()
        for instance in self.instances:
            (source / instance).write_text("(check-sat)\n")
        argv = [
            "qbench.py", "scramble", "--set", str(self.set_file),
            "--seed", "1", "--scrambler", str(self.binary),
        ]
        with patch.object(sys, "argv", argv), \
                patch.object(qbench, "variant_root", side_effect=[target, source]), \
                self.assertRaises(SystemExit) as raised:
            qbench.main()
        self.assertIn("launch error: scrambler", str(raised.exception))
        self.assertIn(str(self.binary), str(raised.exception))
        self.assertTrue(any(instance in str(raised.exception) for instance in self.instances))

    def test_cli_missing_binary_has_nonzero_exit_and_names_path(self):
        missing = str(self.root / "missing")
        argv = self.argv.copy()
        argv[argv.index("--base-bin") + 1] = missing
        completed = subprocess.run(
            [sys.executable, str(MODULE_PATH), *argv[1:]],
            capture_output=True, text=True,
        )
        self.assertNotEqual(completed.returncode, 0)
        self.assertIn(missing, completed.stderr)
        self.assertEqual(completed.stdout, "")




class RequiredDataTests(unittest.TestCase):
    def test_variant_root_requires_nonempty_data(self):
        for value in (None, ""):
            with self.subTest(value=value), patch.dict(os.environ, {}, clear=True):
                if value is not None:
                    os.environ["AXIOM_SMT_DATA"] = value
                with self.assertRaisesRegex(SystemExit, "AXIOM_SMT_DATA is not set"):
                    qbench.variant_root("orig")

    def test_variant_root_reads_current_configuration(self):
        with tempfile.TemporaryDirectory() as temporary:
            with patch.dict(os.environ, {"AXIOM_SMT_DATA": temporary}):
                self.assertEqual(qbench.variant_root("orig"),
                                 Path(temporary) / "extracted/non-incremental/QF_UF")

    def test_help_and_report_do_not_need_data(self):
        env = {key: value for key, value in os.environ.items() if key != "AXIOM_SMT_DATA"}
        for name in ("fuzz_qf_uf.py", "fuzz_qf_uflra.py", "fuzz_certifier.py"):
            result = subprocess.run([sys.executable, str(MODULE_PATH.with_name(name)), "--help"],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
        for arguments in (["--help"], ["report", "--no-reference"]):
            result = subprocess.run([sys.executable, str(MODULE_PATH), *arguments],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
