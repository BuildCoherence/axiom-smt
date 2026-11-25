import copy
import hashlib
import json
import locations
import errno
import os
from pathlib import Path
import stat
import tempfile
import time
import unittest
from unittest.mock import patch

import proof_adjudication as gate
import proof_execution as execution
import proof_scratch_limit as scratch


FIXTURES = Path(__file__).resolve().parent / "proof_fixtures"


class ProofExecutionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="proof-execution-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.wrapper_sha = gate.digest(execution.__file__)
        self.closure = execution.source_closure()
        self.synthetic_sha = gate.digest(gate.SYNTHETIC_PACKET)
        self.synthetic_before = self.synthetic_artifacts()

    def synthetic_artifacts(self):
        root = gate.SYNTHETIC_JOB_ROOT
        report = execution.report_path(root)
        paths = [root, report]
        if root.is_dir():
            paths.extend(sorted(root.rglob("*")))
        observed = []
        for path in paths:
            if not os.path.lexists(path):
                observed.append((str(path), None))
                continue
            state = path.lstat()
            observed.append((str(path), state.st_dev, state.st_ino, state.st_mode,
                             state.st_size, state.st_mtime_ns,
                             gate.digest(path) if path.is_file() and not path.is_symlink()
                             else None))
        return tuple(observed)

    def assert_synthetic_artifacts_unchanged(self):
        self.assertEqual(self.synthetic_artifacts(), self.synthetic_before)

    def test_exact_external_source_and_packet_anchors_before_reservation(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('cvc5-static', 'AXIOM_BENCH_CVC5_STATIC'), ('ethos', 'AXIOM_BENCH_ETHOS')),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, actual = execution._verified_packet(
            gate.SYNTHETIC_PACKET, self.wrapper_sha, self.synthetic_sha, self.closure)
        self.assertEqual(packet["identity"], execution.SYNTHETIC_IDENTITY)
        self.assertEqual(actual, self.synthetic_sha)
        self.assertEqual(closure["manifest_sha256"], gate.EXPECTED_SIGNATURE_SHA256)
        for wrong_wrapper, wrong_packet, wrong_closure in (
                ("0" * 64, self.synthetic_sha, self.closure),
                (self.wrapper_sha, "0" * 64, self.closure),
                (self.wrapper_sha, self.synthetic_sha,
                 {**self.closure, str(Path(execution.__file__)): "0" * 64})):
            with self.subTest(anchors=(wrong_wrapper, wrong_packet)):
                with self.assertRaises(ValueError):
                    execution._verified_packet(gate.SYNTHETIC_PACKET, wrong_wrapper,
                                               wrong_packet, wrong_closure)
        self.assert_synthetic_artifacts_unchanged()

    def test_unreviewed_packet_path_refused_without_reservation(self):
        substitute = self.root / "packet.json"
        substitute.write_bytes(gate.SYNTHETIC_PACKET.read_bytes())
        with self.assertRaisesRegex(ValueError, "unreviewed proof packet path"):
            execution._verified_packet(substitute, self.wrapper_sha, self.synthetic_sha,
                                       self.closure)
        self.assert_synthetic_artifacts_unchanged()

    def test_producer_dispatch_binds_exact_frozen_binary_and_local_source(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('cvc5-static', 'AXIOM_BENCH_CVC5_STATIC'), ('ethos', 'AXIOM_BENCH_ETHOS')),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, _ = execution._verified_packet(
            gate.SYNTHETIC_PACKET, self.wrapper_sha, self.synthetic_sha, self.closure)
        packet = copy.deepcopy(packet)
        root = self.root / "unused-job"
        local = root / "original.smt2"
        packet["job_root"] = str(root)
        packet["producer_argv"][-1] = str(local)
        argv = execution._stage_argv(packet, closure, "producer", root, local)
        request = scratch.parse_stage_argv(argv)
        self.assertEqual(request.stage, "producer")
        self.assertEqual(request.tool_argv, packet["producer_argv"])
        self.assertEqual(request.inputs[0].sha256, packet["producer"]["sha256"])
        self.assertEqual(request.inputs[1].source, local)
        self.assertEqual(request.inputs[1].sha256, packet["original"]["sha256"])
        self.assertEqual(request.scratch_bytes, execution.SCRATCH_BYTES)
        self.assertFalse(root.exists())
        self.assert_synthetic_artifacts_unchanged()

    def test_retained_synthetic_certificate_is_read_only_if_present(self):
        missing = locations.missing_inputs(
            gate.SYNTHETIC_JOB_ROOT,
            "${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion",
            executables=(('cvc5-static', 'AXIOM_BENCH_CVC5_STATIC'), ('ethos', 'AXIOM_BENCH_ETHOS')),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        report_path = execution.report_path(gate.SYNTHETIC_JOB_ROOT)
        retained = locations.resolve_paths(json.loads(report_path.read_text()))
        observed = execution.audit_synthetic(self.wrapper_sha, self.synthetic_sha,
                                             self.closure)
        self.assertEqual(observed["state"], "checked-certificate")
        self.assertEqual(observed["identity"], execution.SYNTHETIC_IDENTITY)
        self.assertGreater(observed["proof"]["proof_steps"], 0)
        self.assertEqual(observed["checker_stdout_sha256"],
                         hashlib.sha256(b"correct\n").hexdigest())
        self.assertEqual(retained, {**observed, "audit_report": str(report_path)})
        self.assert_synthetic_artifacts_unchanged()

    def test_independent_read_only_proof_reconstructs_exact_commands(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, raw, proof, extracted = self.prepared_proof()
        observed = execution._read_only_proof(packet, closure, raw, proof)
        self.assertEqual(observed["raw_sha256"], extracted["raw_sha256"])
        self.assertEqual(observed["proof_sha256"], extracted["proof_sha256"])
        self.assertEqual(observed["proof_steps"], extracted["proof_steps"])
        proof.write_bytes(proof.read_bytes() + b"(echo \"correct\")\n")
        with self.assertRaisesRegex(ValueError, "trailing data"):
            execution._read_only_proof(packet, closure, raw, proof)

    def prepared_proof(self):
        packet = copy.deepcopy(locations.resolve_paths(json.loads(gate.PACKET.read_text())))
        source = FIXTURES / "synthetic-qf-uf-unsat.smt2"
        packet["original"] = {"path": str(source), "bytes": source.stat().st_size,
                              "sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
        proof = self.root / "checked-proof.cpc"
        packet["proof_path"] = str(proof)
        packet["producer_argv"][-1] = str(self.root / "original.smt2")
        packet["limits"]["raw_and_proof_bytes"] = 1024 * 1024
        gate.stage_original(packet, proof)
        raw = self.root / "producer.stdout"
        raw.write_bytes((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())
        closure = gate.signature_closure(packet)
        extracted = gate.extract_proof(raw, proof, packet, closure)
        return packet, closure, raw, proof, extracted

    def test_read_only_audit_rejects_raw_attacks_wrong_source_and_deadline(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, raw, proof, _ = self.prepared_proof()
        with self.assertRaises(TimeoutError):
            execution._read_only_proof(packet, closure, raw, proof,
                                       deadline=time.monotonic() - 1)
        for name in ("trust.raw", "forged-rule.raw", "echo-trust.raw"):
            with self.subTest(name=name):
                raw.write_bytes((FIXTURES / name).read_bytes())
                with self.assertRaises(ValueError):
                    execution._read_only_proof(packet, closure, raw, proof)
        for malformed in (b"unsat\n(\n", b"unsat\n(\n(step @x false :rule false\n)\n"):
            with self.subTest(malformed=malformed):
                raw.write_bytes(malformed)
                with self.assertRaises(ValueError):
                    execution._read_only_proof(packet, closure, raw, proof)
        raw.write_bytes((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())
        (self.root / "original.smt2").write_bytes(
            (FIXTURES / "synthetic-qf-uf-wrong.smt2").read_bytes())
        with self.assertRaisesRegex(ValueError, "pinned file drift"):
            execution._read_only_proof(packet, closure, raw, proof)

    def test_checker_evidence_refuses_ambiguous_stdout_or_nonzero_exit(self):
        clean = {"tool": {"exit": {"value": 0}}}
        execution._checker_evidence(clean, b"correct\n", b"")
        for record, stdout, stderr in (
                (clean, b"correct\nincomplete\n", b""),
                (clean, b"correct\ncorrect\n", b""),
                (clean, b"correct\n", b"warning"),
                ({"tool": {"exit": {"value": 1}}}, b"correct\n", b"")):
            with self.subTest(stdout=stdout, stderr=stderr):
                with self.assertRaisesRegex(ValueError, "not exact correct"):
                    execution._checker_evidence(record, stdout, stderr)

    def test_sibling_audit_report_is_exclusive_and_bounded(self):
        root = self.root / "job"
        target = execution._write_report(root, {"state": "inconclusive"})
        self.assertEqual(target, self.root / "job.audit.json")
        self.assertEqual(locations.resolve_paths(json.loads(target.read_text())), {"state": "inconclusive"})
        with self.assertRaises(FileExistsError):
            execution._write_report(root, {"state": "checked-certificate"})
        with self.assertRaisesRegex(ValueError, "fixed metadata cap"):
            execution._write_report(self.root / "other", {"detail": "x" * execution.REPORT_BYTES})
        self.assertFalse((self.root / "other.audit.json").exists())

    def test_positive_report_disappears_if_durable_publish_fails(self):
        actual_fsync = os.fsync
        for failed_kind in ("file", "directory"):
            with self.subTest(failed_kind=failed_kind):
                job = self.root / failed_kind
                failed = False

                def fail_once(fd):
                    nonlocal failed
                    kind = "directory" if stat.S_ISDIR(os.fstat(fd).st_mode) else "file"
                    if not failed and kind == failed_kind:
                        failed = True
                        raise OSError(errno.EIO, "injected durable write failure")
                    actual_fsync(fd)

                with patch.object(execution.os, "fsync", side_effect=fail_once):
                    with self.assertRaises(OSError):
                        execution._write_report(job, {"state": "checked-certificate"})
                self.assertTrue(failed)
                self.assertFalse(execution.report_path(job).exists())

    def test_malformed_retained_record_cannot_be_used_as_stage_evidence(self):
        record = self.root / "producer.record"
        record.write_bytes(b'{"failure_category":')
        with self.assertRaises(ValueError):
            execution._stage_record(self.root, "producer")
        record.write_bytes(b"x" * (execution.supervision.METADATA_FILE_BYTES + 1))
        with self.assertRaisesRegex(ValueError, "oversized"):
            execution._stage_record(self.root, "producer")

    def test_selected_preflight_rechecks_272_ids_and_four_timeout_bytes(self):
        selection = self.root / "selection.json"
        selection.write_bytes(execution.SELECTION_PATH.read_bytes())
        result_root = self.root / "reference"
        timeout_rows = {}
        for identity in execution.TIMEOUT_ROWS:
            path = result_root / "retained" / identity / "result.json"
            path.parent.mkdir(parents=True)
            path.write_text(json.dumps({"run_id": identity, "outcome": {
                "execution_status": "timeout", "logical_result": None,
                "termination_reason": "walltime", "accounting_valid": True}}))
            timeout_rows[identity] = ("retained", path.stat().st_size, gate.digest(path))
        with (patch.object(execution, "SELECTION_PATH", selection),
              patch.object(execution, "SELECTION_BYTES", selection.stat().st_size),
              patch.object(execution, "SELECTION_SHA256", gate.digest(selection)),
              patch.object(execution, "REFERENCE_ROOT", result_root),
              patch.object(execution, "TIMEOUT_ROWS", timeout_rows)):
            self.assertEqual(execution.selected_reference_evidence()["request_count"], 272)
            first = result_root / "retained" / "checkpoint-028-r1-cvc5" / "result.json"
            first.write_bytes(first.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "pinned file drift"):
                execution.selected_reference_evidence()


if __name__ == "__main__":
    unittest.main()
