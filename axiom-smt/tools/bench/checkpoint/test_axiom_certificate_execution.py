#!/usr/bin/env python3
"""Exercise certificate admission and retained stage outcomes."""

from contextlib import ExitStack
import copy
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import locations
import tempfile
import time
import unittest
from unittest.mock import patch

import alethe_gate as gate
import axiom_certificate_execution as execution
import proof_scratch_limit as scratch
import runtime_elf_closure as runtime


def sha(data):
    return hashlib.sha256(data).hexdigest()


class CertificateExecutionTest(unittest.TestCase):
    def packet(self, root, original):
        pin = {"path": str(original), "bytes": original.stat().st_size,
               "sha256": execution._sha(original)}
        return {"identity": root.name, "job_root": str(root), "original": pin,
                "producer": pin, "checker": pin}

    def test_exact_producer_and_independent_stage_requests(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "job"
            source = Path(directory) / "source.smt2"
            source.write_bytes(b"(assert false)\n(check-sat)\n")
            packet = self.packet(root, source)
            binding = scratch.WritableProof(root / "producer.proof",
                scratch.PROOF_DESTINATION, 1, 2, execution.PROOF_CAP + 1)
            producer = scratch.parse_stage_argv(execution._stage_argv(packet,
                "producer", root / "original.smt2", binding=binding))
            self.assertEqual(producer.stage, "producer")
            self.assertEqual(producer.writable_proof, binding)
            self.assertEqual(producer.tool_argv[1:3],
                ["--proofs", f"--proof-output={scratch.PROOF_DESTINATION}"])
            proof = {"path": str(root / "producer.proof"), "bytes": 4,
                     "sha256": sha(b"test")}
            gate_request = scratch.parse_stage_argv(execution._stage_argv(packet,
                "gate", root / "original.smt2", proof))
            checker = scratch.parse_stage_argv(execution._stage_argv(packet,
                "checker", root / "original.smt2", proof))
            self.assertIsNone(gate_request.writable_proof)
            self.assertIsNone(checker.writable_proof)
            self.assertEqual(checker.tool_argv[1:4], list(execution.CHECKER_FLAGS))
            self.assertEqual(gate_request.tool_argv[-4:],
                [proof["path"], str(root / "original.smt2"),
                 packet["original"]["sha256"], str(packet["original"]["bytes"])])

    def test_retained_producer_request_accepts_json_limits_and_existing_marker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "job"
            root.mkdir()
            (root / "work").mkdir()
            source = Path(directory) / "source.smt2"
            source.write_bytes(b"(assert false)\n(check-sat)\n")
            local = root / "original.smt2"
            local.write_bytes(source.read_bytes())
            proof = root / "producer.proof"
            proof.write_bytes(b"proof")
            info = proof.stat()
            packet = self.packet(root, source)
            binding = scratch.WritableProof(proof, scratch.PROOF_DESTINATION,
                info.st_dev, info.st_ino, execution.PROOF_CAP + 1)
            argv = execution._stage_argv(packet, "producer", local, binding=binding)
            (root / "producer.setup.json").write_bytes(b"{}")
            record = {"identity": root.name, "proof_stage": "producer",
                      "limits": json.loads(json.dumps(execution.LIMITS.__dict__)),
                      "local_original": str(local), "proof_path": str(proof),
                      "argv": argv, "env": execution.ENV,
                      "cwd": str(root / "work"), "output_cap": execution.RAW_CAP}
            pin = execution.supervision.fingerprint(proof)
            execution._stage_identity(packet, "producer", record, local)
            execution._stage_matches(packet, "producer", record, local, pin)
            tampered = copy.deepcopy(record)
            tampered["limits"]["physical_cores"] = [0, 1, 2]
            with self.assertRaisesRegex(ValueError, "retained request"):
                execution._stage_identity(packet, "producer", tampered, local)
            tampered = copy.deepcopy(record)
            tampered["argv"][-2] = "--proof-output=/var/tmp/other"
            with self.assertRaisesRegex(ValueError, "tool request"):
                execution._stage_matches(packet, "producer", tampered, local, pin)

    def test_source_and_proof_caps_and_tamper(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            proof = root / "producer.proof"
            source = root / "original.smt2"
            source.write_bytes(b"(assert false)\n")
            proof.write_bytes(b"proof")
            evidence = gate.FlatGateEvidence("axiom-verit-alethe-gate-v1",
                execution._sha(source), source.stat().st_size, execution._sha(proof),
                proof.stat().st_size, 1, 1, 0)
            (root / "gate.stdout").write_text(json.dumps(asdict(evidence)))
            (root / "gate.stderr").write_bytes(b"")
            self.assertEqual(execution._gate_evidence(root, source, proof), evidence)
            source.write_bytes(b"(assert true)\n")
            with self.assertRaisesRegex(ValueError, "does not bind"):
                execution._gate_evidence(root, source, proof)
            source.write_bytes(b"(assert false)\n")
            proof.write_bytes(b"tampered")
            with self.assertRaisesRegex(ValueError, "does not bind"):
                execution._gate_evidence(root, source, proof)

    def test_packet_rejects_source_tamper_and_overcap_before_reservation(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "original.smt2"
            source.write_bytes(b"(assert false)\n(check-sat)\n")
            receipt = root / "build.json"
            receipt.write_text(json.dumps({"schema": execution.build_receipt.SCHEMA,
                                           "interface": "cli", "proofs": "in", "certify": "out"}))
            manifest = locations.resolve_paths(json.loads(execution.CHECKER_MANIFEST.read_bytes()))
            checker = manifest["checker"]["binary"]
            readelf = runtime.readelf_tool()
            closure = runtime.inspect(Path(checker["path"]), {"LC_ALL": "C"}, readelf)
            def pin(path):
                return {"path": str(path), "bytes": path.stat().st_size,
                        "sha256": execution._sha(path)}
            packet = {"schema": "axiom-smt-certificate-v1", "identity": "test-admission",
                      "job_root": str(execution.locations.required_root("AXIOM_SMT_STATE") / "jobs/test-admission"),
                      "original": pin(source),
                      "producer": {key: checker[key] for key in ("path", "bytes", "sha256")},
                      "build_receipt": pin(receipt),
                      "source_root": str(execution.HERE.parents[3]),
                      "checker_manifest": pin(execution.CHECKER_MANIFEST),
                      "checker": {key: checker[key] for key in ("path", "bytes", "sha256")},
                      "readelf": pin(readelf),
                      "producer_runtime_closure": closure,
                      "checker_runtime_closure": closure,
                      "producer_flags": ["--proofs", "--proof-output"],
                      "producer_features": ["proofs"]}
            packet_path = root / "packet.json"
            def admit():
                packet_path.write_text(json.dumps(packet))
                return execution._packet(packet_path, execution._sha(packet_path),
                    execution._sha(execution.__file__), execution.source_closure())
            with patch.object(execution.build_receipt, "verify_runtime",
                              return_value={"schema": execution.build_receipt.SCHEMA, "interface": "cli",
                                            "proofs": "in", "certify": "out"}):
                self.assertEqual(admit()[0], packet)
                for interface in ("cli", "native"):
                    for proofs in ("out", "in"):
                        for certify in ("out", "in"):
                            record = {"schema": execution.build_receipt.SCHEMA,
                                      "interface": interface, "proofs": proofs, "certify": certify}
                            with self.subTest(interface=interface, proofs=proofs, certify=certify), \
                                    patch.object(execution.build_receipt, "verify_runtime", return_value=record):
                                if (interface, proofs, certify) == ("cli", "in", "out"):
                                    self.assertEqual(admit()[0], packet)
                                else:
                                    with self.assertRaisesRegex(ValueError, "certify-out CLI"):
                                        admit()
                source.write_bytes(b"(assert true)\n(check-sat)\n")
                with self.assertRaisesRegex((ValueError, RuntimeError), "mismatch"):
                    admit()
                packet["original"]["bytes"] = execution.SOURCE_CAP + 1
                with self.assertRaisesRegex(ValueError, "16,000,000"):
                    admit()
                packet["original"] = pin(source)
                mutable = root / "outputs/out/lib"
                mutable.mkdir(parents=True)
                with patch.object(runtime, "MUTABLE_RUNPATH", mutable):
                    with self.assertRaisesRegex(ValueError, "mutable runtime library"):
                        admit()

    def test_audit_rejects_report_identity_schema_root_and_deadline_tamper(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / "job"
            ledger = base / "ledger"
            ledger.mkdir()
            packet = {"identity": "job", "job_root": str(root)}
            packet_sha = "0" * 64
            closure = {"driver": "1" * 64}
            identities = [{"source": "pinned"}]
            created = time.monotonic()
            deadline = created + execution.LIMITS.total_seconds
            reservation = {"identity": "job", "job_root": str(root),
                           "limits": execution.LIMITS.__dict__,
                           "created_monotonic": created}
            report = {"schema": "axiom-smt-certificate-report-v1", "identity": "job",
                      "job_root": str(root), "state": "checked-certificate",
                      "packet_sha256": packet_sha, "source_closure": closure,
                      "input_identities": identities,
                      "adjudicated_monotonic": created + 1,
                      "deadline_monotonic": deadline}
            reservation_path = ledger / "job.json"
            report_path = base / "job.certificate.json"
            def write(value, path):
                path.write_text(json.dumps(value))
            with patch.object(execution.supervision, "LEDGER_ROOT", ledger), \
                    patch.object(execution, "_packet", return_value=(packet, identities)):
                write(reservation, reservation_path)
                write(report, report_path)
                self.assertEqual(execution._bound_report(
                    packet, packet_sha, closure, identities)[0], report)
                mutations = (
                    ("schema", "other-schema"), ("identity", "other-identity"),
                    ("job_root", str(base / "other")),
                    ("deadline_monotonic", deadline + 1),
                    ("deadline_monotonic", deadline - 1),
                )
                for field, value in mutations:
                    with self.subTest(field=field, value=value):
                        altered = copy.deepcopy(report)
                        altered[field] = value
                        write(altered, report_path)
                        with self.assertRaisesRegex(ValueError, "reservation-bound"):
                            execution.audit("packet", packet_sha, "driver", closure)
                write(report, report_path)
                reservation["created_monotonic"] = created + 1
                write(reservation, reservation_path)
                with self.assertRaisesRegex(ValueError, "reservation-bound"):
                    execution.audit("packet", packet_sha, "driver", closure)

    def test_missing_proof_timeout_cleanup_and_checker_failure_are_negative(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            for case in ("missing", "timeout", "cleanup", "checker"):
                with self.subTest(case=case):
                    root = base / case
                    source = base / f"{case}.smt2"
                    source.write_bytes(b"(assert false)\n(check-sat)\n")
                    packet = self.packet(root, source)
                    reservation = type("Reservation", (), {
                        "created_monotonic": time.monotonic(), "job_root": root})()
                    def stage_original(_reservation, source_path, target, *_):
                        target.write_bytes(Path(source_path).read_bytes())
                    def predeclare(_reservation, _limit):
                        proof_path = root / "producer.proof"
                        proof_path.write_bytes(b"")
                        info = proof_path.stat()
                        return scratch.WritableProof(proof_path, scratch.PROOF_DESTINATION,
                            info.st_dev, info.st_ino, execution.PROOF_CAP + 1)
                    stages = []
                    def run(_reservation, label, *_args, **_kwargs):
                        stages.append(label)
                        (root / f"{label}.stderr").write_bytes(b"")
                        if label == "producer":
                            (root / f"{label}.stdout").write_bytes(b"unsat\n")
                            if case != "missing":
                                (root / "producer.proof").write_bytes(b"proof")
                        elif label == "gate":
                            (root / f"{label}.stdout").write_bytes(b"{}")
                            if case == "timeout":
                                return {"failure_category": "walltime", "cleanup": {
                                    "failed": False, "state": {"pids": [], "populated": False}}}
                        else:
                            (root / f"{label}.stdout").write_bytes(
                                b"invalid\n" if case == "checker" else b"valid\n")
                        return {"failure_category": None, "cleanup": {
                            "failed": case == "cleanup" and label == "producer",
                            "state": {"pids": [], "populated": False}}}
                    evidence = gate.FlatGateEvidence("axiom-verit-alethe-gate-v1",
                        packet["original"]["sha256"], packet["original"]["bytes"],
                        sha(b"proof"), 5, 1, 1, 0)
                    with ExitStack() as stack:
                        stack.enter_context(patch.object(execution, "_packet",
                            return_value=(packet, [])))
                        stack.enter_context(patch.object(execution.supervision, "preflight"))
                        stack.enter_context(patch.object(execution.supervision, "reserve",
                            return_value=reservation))
                        stack.enter_context(patch.object(execution.supervision, "stage_original",
                            side_effect=stage_original))
                        stack.enter_context(patch.object(execution.supervision,
                            "predeclare_writable_proof", side_effect=predeclare))
                        stack.enter_context(patch.object(execution.supervision,
                            "execute_tool", side_effect=run))
                        stack.enter_context(patch.object(execution.supervision,
                            "proof_room", return_value=execution.PROOF_CAP))
                        stack.enter_context(patch.object(execution, "_stage_argv",
                            return_value=["/bin/true"]))
                        stack.enter_context(patch.object(execution, "_gate_evidence",
                            return_value=evidence))
                        if case == "timeout":
                            stack.enter_context(patch.object(execution, "_stage_clean",
                                side_effect=lambda _packet, label, record:
                                    (_ for _ in ()).throw(TimeoutError("gate timeout"))
                                    if label == "gate" else {"valid": True}))
                        else:
                            def clean(_packet, label, record):
                                if record["cleanup"]["failed"]:
                                    raise ValueError("owned-scope cleanup failed")
                                return {"valid": True}
                            stack.enter_context(patch.object(execution, "_stage_clean",
                                side_effect=clean))
                        report = execution.execute(source, "0" * 64, "1" * 64, {})
                    self.assertEqual(report["state"], "negative")
                    self.assertIn("reason", report)
                    self.assertEqual(stages, {"missing": ["producer"],
                        "timeout": ["producer", "gate"],
                        "cleanup": ["producer"],
                        "checker": ["producer", "gate", "checker"]}[case])
                    self.assertTrue((base / f"{case}.certificate.json").is_file())


if __name__ == "__main__":
    unittest.main()
