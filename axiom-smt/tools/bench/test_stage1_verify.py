import json
import os
import subprocess
import sys
from pathlib import Path
import tempfile
from unittest import mock
import unittest

import stage1_verify as verify


class FakeRunner:
    def __init__(self, failure=None):
        self.failure = failure
        self.calls = []

    def run(self, lane):
        self.calls.append(lane.id)
        failed = lane.id == self.failure
        return {
            "id": lane.id,
            "category": lane.category,
            "state": "FAIL" if failed else "PASS",
            "failure": "injected" if failed else None,
            "diagnostic": f"lanes/{lane.id}/result.json",
            "features": list(lane.features),
        }


def catalog(output):
    tools = {
        "python": {"state": "available", "path": "/tools/python"},
        "cargo": {"state": "available", "path": "/tools/cargo"},
        "rustc": {"state": "available", "path": "/tools/rustc"},
        "rustfmt": {"state": "available", "path": "/tools/rustfmt"},
        "dolmen": {"state": "available", "path": "/tools/dolmen"},
        "trace_executor": {"state": "available", "path": "/tools/trace"},
    }
    return verify.lane_catalog(
        output,
        tools,
        verify.load_toolchain_manifest(),
        verify.load_fixture_pins(),
    )


class Stage1AggregationTests(unittest.TestCase):
    def test_source_inventory_covers_compiled_included_and_invoked_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
            paths = set(verify.source_files(lanes))
        expected = {
            verify.AXIOM / "tests/cli_smoke.rs",
            verify.AXIOM / "build.rs",
            verify.AXIOM / "hot-text.ld",
            verify.NATIVE / "tests/compiler.rs",
            verify.NATIVE / "tests/fixtures/sat_shape.smt2",
            verify.HERE / "run.py",
            verify.HERE / "exec_solver.py",
            verify.FIXTURES / "manifest.json",
        }
        self.assertLessEqual(expected, paths)

    def test_lane_source_outside_inventory_roots_is_rejected(self):
        lane = verify.Lane(
            "outside.source",
            "semantic",
            ("true",),
            verify.ROOT,
            inputs=(verify.InputPin("outside", verify.ROOT / "AGENTS.md"),),
        )
        with self.assertRaisesRegex(ValueError, "outside inventory roots"):
            verify.source_files([lane])

    def test_rustfmt_lane_requires_recorded_rustfmt_tool(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
        lane = next(lane for lane in lanes if lane.id == "rustfmt")
        self.assertEqual(lane.required_tools, ("cargo", "rustc", "rustfmt"))

    def test_all_fake_lanes_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
            runner = FakeRunner()
            results, passed = verify.collect_lanes(lanes, runner)
        self.assertTrue(passed)
        self.assertEqual(runner.calls, [lane.id for lane in lanes])
        self.assertEqual(len(results), len(lanes))

    def test_each_lane_failure_changes_overall_result_without_early_exit(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
            expected = [lane.id for lane in lanes]
            for failed_lane in expected:
                with self.subTest(lane=failed_lane):
                    runner = FakeRunner(failed_lane)
                    results, passed = verify.collect_lanes(lanes, runner)
                    self.assertFalse(passed)
                    self.assertEqual(runner.calls, expected)
                    self.assertEqual(
                        [row["id"] for row in results if row["state"] == "FAIL"],
                        [failed_lane],
                    )

    def test_runner_exception_is_collected_and_later_lane_runs(self):
        lanes = [
            verify.Lane("first", "test", ("true",), Path("/")),
            verify.Lane("second", "test", ("true",), Path("/")),
        ]

        class RaisingRunner(FakeRunner):
            def run(self, lane):
                self.calls.append(lane.id)
                if lane.id == "first":
                    raise RuntimeError("injected")
                return {
                    "id": lane.id,
                    "category": lane.category,
                    "state": "PASS",
                    "failure": None,
                    "diagnostic": f"lanes/{lane.id}/result.json",
                    "features": list(lane.features),
                }

        runner = RaisingRunner()
        results, passed = verify.collect_lanes(lanes, runner)
        self.assertFalse(passed)
        self.assertEqual(runner.calls, ["first", "second"])
        self.assertEqual(results[0]["failure"], "runner-RuntimeError")

    def test_unexecutable_lane_uses_path_only_summary_diagnostic(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "out"
            output.mkdir()
            runner = verify.CommandRunner(output, {}, "source-sha")
            lane = verify.Lane(
                "missing.tool",
                "semantic",
                ("missing",),
                Path(directory),
                required_tools=("missing",),
            )
            result = runner.run(lane)
            retained = json.loads((output / result["diagnostic"]).read_text())
        self.assertEqual(result["state"], "FAIL")
        self.assertEqual(result["failure"], "unexecutable")
        self.assertEqual(result["diagnostic"], "lanes/missing.tool/result.json")
        self.assertEqual(retained["build_source_sha256"], "source-sha")

    def test_output_must_be_new_and_absolute(self):
        with tempfile.TemporaryDirectory() as directory:
            existing = Path(directory)
            with self.assertRaisesRegex(ValueError, "new absolute path"):
                verify.run(existing, "dirty")


class Stage1BuildMatrixTests(unittest.TestCase):
    def lane(self, lanes, lane_id):
        matches = [lane for lane in lanes if lane.id == lane_id]
        self.assertEqual(len(matches), 1, lane_id)
        return matches[0]

    def test_catalog_contains_the_full_build_and_fault_matrix(self):
        with tempfile.TemporaryDirectory() as directory:
            ids = [lane.id for lane in catalog(Path(directory))]
        for lane_id in (
            "build.cli.default",
            "build.native.default",
            "build.cli.proofs",
            "build.native.proofs",
            "build.cli.certify",
            "build.native.certify",
            "build.cli.proofs-certify",
            "build.native.proofs-certify",
            "build.cli.injection",
            "build.cli.stale-injection",
            "test.cli.default",
            "test.native.default",
            "test.cli.proofs",
            "test.native.proofs",
            "test.cli.certify",
            "test.native.certify",
            "test.cli.proofs-certify",
            "test.native.proofs-certify",
            "fault.qf-uf-certificate",
            "fault.sat-model",
            "fault.caught-panic",
            "fault.stale-check-context",
            "receipt.cli.default",
            "receipt.cli.proofs",
            "receipt.cli.certify",
            "receipt.cli.proofs-certify",
            "receipt.native.default",
            "receipt.native.proofs",
            "receipt.native.certify",
            "receipt.native.proofs-certify",
        ):
            self.assertIn(lane_id, ids)

    def test_receipt_lanes_cover_every_build_mode_combination(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            lanes = catalog(output)
            receipts = [lane for lane in lanes if lane.id.startswith("receipt.")]
        self.assertEqual(len(receipts), 8)
        combinations = set()
        for lane in receipts:
            argv = list(lane.argv)
            self.assertEqual(argv[0], "/tools/python")
            self.assertEqual(argv[1], str(verify.RECEIPT))
            self.assertEqual(argv[2], "produce")
            interface = argv[argv.index("--interface") + 1]
            proofs = argv[argv.index("--proofs") + 1]
            certify = argv[argv.index("--certify") + 1]
            combinations.add((interface, proofs, certify))
            if proofs == "in" and certify == "in":
                expected_mode = "proofs-certify"
            elif proofs == "in":
                expected_mode = "proofs"
            elif certify == "in":
                expected_mode = "certify"
            else:
                expected_mode = "default"
            binary = argv[argv.index("--binary") + 1]
            self.assertEqual(
                binary,
                str(output / "artifacts/receipts" / f"{interface}-{expected_mode}"
                     / "release"
                     / ("axiom-smt" if interface == "cli" else "axiom-native-consumer")),
            )
            self.assertEqual(
                argv[argv.index("--receipt") + 1],
                str(output / "artifacts/receipts" / f"{interface}-{expected_mode}" / "receipt.json"),
            )
            self.assertEqual(lane.required_tools, ("python", "cargo", "rustc"))
            self.assertEqual(lane.artifact_tools, ())
        self.assertEqual(
            combinations,
            {(interface, proofs, certify)
             for interface in ("cli", "native")
             for proofs in ("out", "in")
             for certify in ("out", "in")},
        )

    def test_fault_rows_use_the_injection_binary_and_healthy_transcripts(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            lanes = catalog(output)
            certificate = self.lane(lanes, "fault.qf-uf-certificate")
            model = self.lane(lanes, "fault.sat-model")
            panic = self.lane(lanes, "fault.caught-panic")
        injection_binary = output / "artifacts/injection" / "debug" / "axiom-smt"
        for lane, expected in ((certificate, b"unsat\n"), (model, b"sat\n"), (panic, b"unsat\n")):
            self.assertEqual(lane.argv[0], str(injection_binary))
            self.assertEqual(lane.expected_stdout, expected)
            self.assertEqual(lane.expected_stderr, b"")
            self.assertEqual(lane.artifact_tools, (("axiom-smt", injection_binary),))
        self.assertIn("--competition", panic.argv)

    def test_fault_rows_forward_the_planted_environment_only(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
            for lane_id in (
                    "fault.qf-uf-certificate",
                    "fault.sat-model",
                    "fault.caught-panic",
                    "fault.stale-check-context",
            ):
                names = {name for name, _ in self.lane(lanes, lane_id).environment}
                self.assertNotIn("AXIOM_SMT_TEST_CERTIFICATE", names)
                self.assertNotIn("AXIOM_SMT_TEST_PANIC", names)
                self.assertNotIn("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", names)
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(os.environ, {"AXIOM_SMT_TEST_CERTIFICATE": "euf"}):
            lanes = catalog(Path(directory))
            for lane_id in ("fault.qf-uf-certificate", "fault.sat-model"):
                self.assertEqual(self.lane(lanes, lane_id).environment,
                                 (("AXIOM_SMT_TEST_CERTIFICATE", "euf"),))
            names = {name for name, _ in self.lane(lanes, "fault.caught-panic").environment}
            self.assertNotIn("AXIOM_SMT_TEST_PANIC", names)
            names = {
                name for name, _ in self.lane(lanes, "fault.stale-check-context").environment
            }
            self.assertNotIn("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", names)
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(os.environ, {"AXIOM_SMT_TEST_PANIC": "check"}):
            lanes = catalog(Path(directory))
            self.assertEqual(self.lane(lanes, "fault.caught-panic").environment,
                             (("AXIOM_SMT_TEST_PANIC", "check"),))
            names = {name for name, _ in self.lane(lanes, "fault.qf-uf-certificate").environment}
            self.assertNotIn("AXIOM_SMT_TEST_CERTIFICATE", names)
            names = {
                name for name, _ in self.lane(lanes, "fault.stale-check-context").environment
            }
            self.assertNotIn("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", names)
        with tempfile.TemporaryDirectory() as directory, \
                mock.patch.dict(
                        os.environ, {"AXIOM_SMT_TEST_STALE_UNSAT_DEPTH": "pop-invalid"}
                ):
            lanes = catalog(Path(directory))
            self.assertEqual(self.lane(lanes, "fault.stale-check-context").environment,
                             (("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", "pop-invalid"),))
            for lane_id in ("fault.qf-uf-certificate", "fault.sat-model",
                            "fault.caught-panic"):
                names = {name for name, _ in self.lane(lanes, lane_id).environment}
                self.assertNotIn("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", names)

    def test_stale_check_context_row_runs_the_comparison_on_the_stale_injection_binary(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            lanes = catalog(output)
            stale = self.lane(lanes, "fault.stale-check-context")
        stale_binary = output / "artifacts/stale-injection" / "debug" / "axiom-smt"
        self.assertEqual(stale.argv[0], "/tools/python")
        self.assertEqual(stale.argv[1], str(verify.HERE / "stale_compare.py"))
        self.assertEqual(stale.argv[2], str(stale_binary))
        self.assertEqual(stale.argv[3], str(verify.FIXTURES / "stale-check-context.smt2"))
        self.assertEqual(stale.environment, ())
        self.assertEqual(stale.required_tools, ("python",))
        self.assertEqual(stale.artifact_tools, (("axiom-smt", stale_binary),))
        self.assertEqual(stale.expected_stdout, b"PASS\n")
        self.assertEqual(stale.expected_stderr, b"")
        self.assertIsNone(stale.not_run_reason)
        self.assertEqual([item.label for item in stale.inputs],
                         ["manifest", "stale_check_context.trace"])

    def test_feature_coverage_tracks_the_lane_matrix(self):
        with tempfile.TemporaryDirectory() as directory:
            lanes = catalog(Path(directory))
        self.assertEqual(verify.load_features(lanes)["proofs"]["status"], "covered")
        self.assertEqual(verify.load_features(lanes)["certify"]["status"], "covered")
        without_certify = [lane for lane in lanes if "certify" not in lane.features]
        self.assertEqual(verify.load_features(without_certify)["certify"]["status"],
                         "available-uncovered")
        self.assertEqual(verify.load_features([])["proofs"]["status"], "available-uncovered")

class StaleCompareTests(unittest.TestCase):
    def comparison(self, directory: Path, planted: bool) -> subprocess.CompletedProcess:
        stub = directory / "stub-solver"
        stub.write_text(
            "#!/usr/bin/env python3\n"
            "import os, sys\n"
            "text = open(sys.argv[1]).read()\n"
            "k = sum(1 for line in text.splitlines()\n"
            "        if line.strip().startswith(\"(check-sat\"))\n"
            "planted = bool(os.environ.get(\"AXIOM_SMT_TEST_STALE_UNSAT_DEPTH\"))\n"
            "answers = [\"sat\", \"unsat\", \"unsat\" if planted else \"sat\"]\n"
            "print(\"\\n\".join(answers[:k]))\n"
        )
        stub.chmod(0o755)
        trace = directory / "trace.smt2"
        trace.write_text("(set-logic QF_UF)\n(check-sat)\n(check-sat)\n(check-sat)\n")
        env = os.environ.copy()
        if planted:
            env["AXIOM_SMT_TEST_STALE_UNSAT_DEPTH"] = "pop-invalid"
        else:
            env.pop("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH", None)
        return subprocess.run(
            [sys.executable, str(verify.HERE / "stale_compare.py"), str(stub), str(trace)],
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )

    def test_planted_divergence_is_named_and_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.comparison(Path(directory), True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("check 3", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_unplanted_environment_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.comparison(Path(directory), False)
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout.strip(), "PASS")

if __name__ == "__main__":
    unittest.main()
