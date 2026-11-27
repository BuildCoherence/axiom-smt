import base64
import copy
import gzip
import json
from pathlib import Path
import locations
import shlex
import sys
import tempfile
from types import SimpleNamespace
import unittest

import score


HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path.insert(0, str(BENCH))
import native_sidecar  # noqa: E402
import paired_preflight  # noqa: E402
import run as bench_run  # noqa: E402
from native_consumer import replay_pinned  # noqa: E402


ATTESTATION = locations.path("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-attestation-v19")
BUILDS = locations.path("${AXIOM_SMT_STATE}/toolchains/smt-selected-builds-v19")
CASES = (("checkpoint-001", "unsat", b"unsat\n"),
         ("checkpoint-002", "sat", b"sat\n"),
         ("checkpoint-038", "unsat", b"unsupported\n"))


sha = replay_pinned.sha


class NumericalExitDryRunTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not ATTESTATION.is_dir() or not BUILDS.is_dir():
            raise unittest.SkipTest("sealed final no-solve attestation or build fixture unavailable")
        cls.inventory, pin = replay_pinned.pinned_attestation(ATTESTATION)
        assert pin == replay_pinned.strict_json(
            (HERE / "selected-attestation-pin-v2.json").read_bytes())["inventory_sha256"]
        cls.selection = replay_pinned.strict_json((HERE / "selection.json").read_bytes())
        cls.exits = replay_pinned.strict_json((HERE / "numerical-exits-v1.json").read_bytes())
        manifest_bytes = (HERE / "traces-v2/manifest.json").read_bytes()
        assert sha(manifest_bytes) == cls.inventory["manifest_sha256"] == replay_pinned.MANIFEST_SHA256
        cls.manifest = replay_pinned.strict_json(manifest_bytes)
        cls.cases = {case["case_id"]: case for case in cls.selection["cases"]}
        cls.traces = {case["case_id"]: case for case in cls.manifest["cases"]}
        cls.rows = {(row["case_id"], row["mode"]): row for row in cls.inventory["rows"]}
        cls.inputs = Path(cls.selection["reference_job"]["root"]) / "payloads"

    def _bound_case(self, case_id, mode):
        selected = self.cases[case_id]
        trace = self.traces[case_id]
        row = self.rows[case_id, mode]
        self.assertEqual(row["category"], "matched")
        self.assertEqual(selected["sha256"], trace["original_sha256"])
        self.assertEqual(len([request for request in self.exits["candidate_schedule"]["requests"]
                              if request["case_id"] == case_id and
                              request["proof_mode"] == mode]), 4)
        original_path = self.inputs / selected["identity"]
        original = replay_pinned.read_pin(original_path, selected["bytes"], selected["sha256"],
                                          "dry-run original")
        packed = replay_pinned.read_pin(HERE / "traces-v2" / trace["trace_file"],
                                        trace["packed_bytes"], trace["packed_sha256"],
                                        "dry-run trace")
        plain = gzip.decompress(packed)
        self.assertEqual(sha(plain), trace["trace_sha256"])
        bundle_path = replay_pinned.attestation_file(ATTESTATION, row["bundle_file"])
        capture_path = replay_pinned.attestation_file(ATTESTATION, row["capture_file"])
        sidecar_path = replay_pinned.attestation_file(ATTESTATION, row["sidecar_file"])
        bundle = replay_pinned.strict_json(bundle_path.read_bytes())
        sidecar = replay_pinned.strict_json(sidecar_path.read_bytes())
        capture = capture_path.read_bytes()
        self.assertEqual((sha(bundle_path.read_bytes()), sha(capture), sha(sidecar_path.read_bytes())),
                         (row["bundle_sha256"], row["capture_sha256"], row["sidecar_sha256"]))
        self.assertEqual(bundle["original_sha256"], selected["sha256"])
        self.assertEqual(bundle["plain_trace_sha256"], sha(plain))
        prepared = paired_preflight.native_prepared(sidecar, trace, self.manifest, mode,
                                                     bundle, plain, self.inventory["manifest_sha256"])
        events, queries, state = paired_preflight.capture_rows(capture, original)
        operations, checks = paired_preflight.trace_rows(plain)
        self.assertEqual((state, len(queries), checks, len(prepared)), ("complete", 1, 1, 1))
        paired_preflight.compare_source(original, events, operations)
        paired_preflight.compare_queries(original, queries, operations, prepared,
                                         bundle["proof_mode"])
        if mode == "enabled":
            disabled = replay_pinned.attestation_file(
                ATTESTATION, f"compiled-in-disabled/{case_id}/capture/stdout.raw").read_bytes()
            replay_pinned.compare_enabled_capture(capture, disabled, original, 1)
        proofs = native_sidecar.SELECTED_MODES[mode][1]
        native_binary = BUILDS / f"native-{proofs}" / "axiom-native-consumer"
        native_receipt = BUILDS / f"native-{proofs}" / "receipt.json"
        cli_binary = BUILDS / f"cli-{proofs}" / "axiom-smt"
        self.assertEqual(sha(native_binary.read_bytes()), row["native_binary_sha256"])
        self.assertEqual(sha(native_receipt.read_bytes()), row["native_build_receipt_sha256"])
        self.assertEqual(sha(cli_binary.read_bytes()), row["cli_binary_sha256"])
        replay_args = SimpleNamespace(attestation_root=ATTESTATION, bundle=bundle_path,
                                      bundle_sha256=row["bundle_sha256"], capture=capture_path,
                                      disabled_capture=(ATTESTATION /
                                          f"compiled-in-disabled/{case_id}/capture/stdout.raw")
                                      if mode == "enabled" else None,
                                      build_receipt_sha256=row["native_build_receipt_sha256"])
        record = {"case_id": case_id, "identity": selected["identity"],
                  "selection_sha256": self.inventory["selection_sha256"],
                  "manifest_sha256": self.inventory["manifest_sha256"],
                  "original_sha256": sha(original), "plain_trace_sha256": sha(plain),
                  "binary_sha256": sha(native_binary.read_bytes())}
        self.assertEqual(replay_pinned.selected_solve_row(replay_args, record, bundle), row)
        return original_path, row, bundle, sidecar, cli_binary, native_binary, native_receipt

    @staticmethod
    def _synthetic_result(argv, body):
        return bench_run.parse_result(
            (b"returnvalue=" + (b"1" if body == b"unsupported\n" else b"0") +
             b"\ncputime=0.125s\nwalltime=0.25s\nmemory=4096B\n"),
            0, shlex.join(argv).encode() + bench_run.OUTPUT_SEPARATOR + body, argv)

    @staticmethod
    def _synthetic_final(prepared, row, answer):
        record = copy.deepcopy(prepared)
        record["mode"] = "solve"
        record["outcome"] = "solved"
        record["statuses"] = [f"status\t0\t{answer.capitalize()}"]
        stdout = ("axiom-smt-native-replay\t1\n" + row["prepared"][0] + "\n" +
                  record["statuses"][0] + "\nend\t1\n").encode()
        record["child_stdout_b64"] = base64.b64encode(stdout).decode()
        record["child_stdout_bytes"] = len(stdout)
        record["child_observed_bytes"] = len(stdout) + record["child_stderr_bytes"]
        for key in set(record) - native_sidecar.FIELDS:
            del record[key]
        return record

    def test_selected_original_schema_and_outcome_matrix_without_solver_launch(self):
        with tempfile.TemporaryDirectory(prefix="axiom-numerical-exits-dry-run-") as directory:
            archive = Path(directory)
            for case_id, expected, body in CASES:
                self.assertEqual(self.cases[case_id]["status"], expected)
                for mode in native_sidecar.SELECTED_MODES:
                    with self.subTest(case=case_id, mode=mode):
                        original, row, bundle, prepared, cli, native, receipt = self._bound_case(
                            case_id, mode)
                        for interface in ("cli", "native"):
                            with self.subTest(interface=interface):
                                run_id = f"dry-{case_id}-{mode}-{interface}"
                                self.assertEqual(len([row for row in self.exits["candidate_schedule"]
                                                      ["requests"] if row["case_id"] == case_id
                                                      and row["proof_mode"] == mode
                                                      and row["interface"] == interface]), 2)
                                job = archive / run_id
                                job.mkdir()
                                if interface == "cli":
                                    argv = [str(cli), "--competition"]
                                    if mode == "enabled":
                                        argv.append("--proofs")
                                    argv.append(str(original))
                                else:
                                    argv = [str(BENCH / "native_sidecar.py"), "selected-adapter",
                                            "--attestation-root", str(ATTESTATION),
                                            "--inputs", str(self.inputs), "--case", case_id,
                                            "--build-mode", mode, "--binary", str(native),
                                            "--build-receipt", str(receipt),
                                            "--output", str(job / "sidecar")]
                                    args = native_sidecar.parse_selected_adapter_args(argv[2:])
                                    self.assertEqual((args.case, args.build_mode, args.binary),
                                                     (case_id, mode, native))
                                limits = self.exits["candidate_schedule"]["per_invocation"]
                                request = {"run_id": run_id, "argv": argv, "cwd": str(job),
                                           "output_dir": str(archive), "env": {"LC_ALL": "C"},
                                           "physical_cores": limits["physical_cores"],
                                           "cpu_seconds": limits["cpu_seconds"],
                                           "wall_seconds": limits["wall_seconds"],
                                           "memory_bytes": limits["memory_bytes"],
                                           "supervisor_deadline_seconds": limits["outer_deadline_seconds"],
                                           "cleanup_seconds": limits["cleanup_seconds"]}
                                self.assertEqual(bench_run.validate_request(request), archive)
                                native_sidecar.selected_envelope(request)
                                result = self._synthetic_result(argv, body)
                                unsupported = body == b"unsupported\n"
                                self.assertEqual(result["execution_status"],
                                                 "protocol_error" if unsupported else "completed")
                                self.assertEqual(result["solver_response_kind"],
                                                 "unsupported" if unsupported else "status")
                                self.assertEqual(result["logical_result"],
                                                 None if unsupported else expected)
                                scored = score.score_attempt(result, expected)
                                self.assertEqual(scored["solved"], not unsupported)
                                self.assertEqual(scored["par2_wall_seconds"],
                                                 40 if unsupported else 0.25)
                                if interface == "native":
                                    final = self._synthetic_final(prepared, row,
                                                                  "unsupported" if unsupported else expected)
                                    replay_args = SimpleNamespace(proof_mode=bundle["proof_mode"])
                                    if unsupported:
                                        with self.assertRaisesRegex(ValueError, "status ordinal or value"):
                                            native_sidecar.validate_selected_sidecar(
                                                final, replay_args, row, bundle)
                                    else:
                                        self.assertEqual(native_sidecar.validate_selected_sidecar(
                                            final, replay_args, row, bundle), expected)
                                        final["original_sha256"] = "0" * 64
                                        with self.assertRaisesRegex(ValueError, "identity or pins"):
                                            native_sidecar.validate_selected_sidecar(
                                                final, replay_args, row, bundle)

    def test_source_and_query_tampering_and_nonstandard_original_remain_visible(self):
        original, row, bundle, prepared, _, _, _ = self._bound_case(
            "checkpoint-001", "enabled")
        with tempfile.TemporaryDirectory(prefix="axiom-original-drift-") as directory:
            changed = Path(directory) / "changed.smt2"
            changed.write_bytes(original.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "size or SHA256"):
                replay_pinned.read_pin(changed, self.cases["checkpoint-001"]["bytes"],
                                       self.cases["checkpoint-001"]["sha256"], "original")
        changed = copy.deepcopy(row["prepared"])
        changed[0] = changed[0].replace("\tEnabled", "\tDisabled")
        capture = replay_pinned.attestation_file(ATTESTATION, row["capture_file"]).read_bytes()
        packed = (HERE / "traces-v2" / self.traces["checkpoint-001"]["trace_file"]).read_bytes()
        events, queries, _ = paired_preflight.capture_rows(capture, original.read_bytes())
        operations, _ = paired_preflight.trace_rows(gzip.decompress(packed))
        with self.assertRaises(ValueError):
            paired_preflight.compare_queries(original.read_bytes(), queries, operations,
                                             changed, bundle["proof_mode"])
        self.assertEqual(prepared["statuses"], [])
        wrong = self._synthetic_result(["/tmp/dry-run-solver"], b"sat\n")
        with self.assertRaisesRegex(ValueError, "disagrees"):
            score.score_attempt(wrong, "unsat")
        self.assertEqual({self.rows["checkpoint-061", mode]["category"]
                          for mode in native_sidecar.SELECTED_MODES}, {"malformed"})


if __name__ == "__main__":
    unittest.main()
