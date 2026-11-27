#!/usr/bin/env python3
"""Exercise certificate packet rejection and checker-only negative outcomes."""

import copy
import hashlib
import json
import locations
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import alethe_gate as gate
import certificate_execution as execution
import test_verit_gate as fixtures


def anchors(kind):
    return (execution._sha(execution.__file__),
            execution._sha(execution.PACKETS[kind]), execution.source_closure())


class CertificateExecutionTest(unittest.TestCase):
    def test_packet_pins_and_selected_cannot_launch_without_synthetic(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/jobs/checkpoint-028-verit-carcara-selected-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        manifest = execution.verit._manifest()
        for kind in execution.KINDS:
            with self.subTest(kind=kind):
                packet, _, _, _ = execution._checked(kind, anchors(kind),
                    require_proof=kind == "selected-certificate")
                self.assertEqual(packet, execution._expected_packet(kind, manifest))
                self.assertEqual(packet["limits"]["memory_bytes_each"], 30_000_000_000)
                self.assertEqual(packet["limits"]["physical_cores"], [0, 1, 2, 3])
                self.assertEqual(packet["checker_argv"][1:-2],
                                 list(execution.verit.CHECKER_FLAGS))
        with patch.object(execution.supervision, "reserve",
                          side_effect=AssertionError("selected reserved")):
            with self.assertRaisesRegex(ValueError, "synthetic qualification"):
                execution.execute("selected-certificate", anchors("selected-certificate"))

    def test_spent_identity_packet_change_and_parsed_stage(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet = locations.resolve_paths(json.loads(execution.PACKETS["synthetic-producer"].read_text()))
        with tempfile.TemporaryDirectory() as directory:
            changed = copy.deepcopy(packet)
            changed["checker_argv"][-1] = str(Path(directory) / "other.smt2")
            other = Path(directory) / "packet.json"
            other.write_text(json.dumps(changed))
            with patch.dict(execution.PACKETS, {"synthetic-producer": other}):
                with self.assertRaisesRegex(ValueError, "packet differs"):
                    execution._checked("synthetic-producer", anchors("synthetic-producer"),
                                       require_proof=False)
        spent_root = execution.ROOT / "checkpoint-028-verit-certificate-synthetic-producer-v2"
        if spent_root.is_dir():
            prior = copy.deepcopy(packet)
            prior["job_root"] = str(spent_root)
            with self.assertRaisesRegex(ValueError, "already spent"):
                execution._unused(prior)
            record = execution.evidence_io._stage_record(spent_root, "producer")
            prior["cwd"] = str(spent_root / "work")
            prior["proof"]["path"] = str(spent_root / "producer.proof")
            prior["producer_argv"][-1] = str(spent_root / "original.smt2")
            execution._stage_matches(prior, record, "producer")
            damaged = copy.deepcopy(record)
            damaged["output_cap"] += 1
            with self.assertRaisesRegex(ValueError, "differs"):
                execution._stage_matches(prior, damaged, "producer")

    def test_gate_rejects_changed_source_assumption_rule_and_conclusion(self):
        cases = (
            (fixtures.DIRECT_SOURCE.replace(b"(assert", b"(assert (not true))\n(assert", 1),
             fixtures.DIRECT_PROOF),
            (fixtures.LET_SOURCE.replace(b"(not ?v_0)", b"?v_0"),
             fixtures.LET_PROOF),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF.replace(
                b"th_resolution", b"hole")),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF.replace(
                b"th_resolution", b"unknown_rule")),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF.rsplit(b"(step", 1)[0]),
        )
        for source, proof in cases:
            with self.subTest(source=hashlib.sha256(source).hexdigest(),
                              proof=hashlib.sha256(proof).hexdigest()):
                with tempfile.TemporaryDirectory() as directory:
                    original = Path(directory) / "original.smt2"
                    path = Path(directory) / "proof.alethe"
                    original.write_bytes(source)
                    path.write_bytes(proof)
                    pin = gate.SourcePin(
                        hashlib.sha256(fixtures.DIRECT_SOURCE).hexdigest(),
                        len(fixtures.DIRECT_SOURCE))
                    if source == fixtures.LET_SOURCE.replace(b"(not ?v_0)", b"?v_0"):
                        pin = gate.SourcePin(hashlib.sha256(source).hexdigest(), len(source))
                    with self.assertRaises((ValueError, SyntaxError)):
                        gate.gate_file(path, original, source_pin=pin)

    def test_report_fails_closed_on_verdict_scope_accounting_and_changed_pin(self):
        kind = "synthetic-certificate"
        packet = locations.resolve_paths(json.loads(execution.PACKETS[kind].read_text()))
        root = Path(packet["job_root"])
        missing = locations.missing_inputs(
            root,
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
            '${AXIOM_SMT_STATE}/jobs/checkpoint-028-verit-certificate-synthetic-producer-v3',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        record = execution.evidence_io._stage_record(root, "checker")
        original_record = execution.evidence_io._stage_record
        original_bytes = execution.evidence_io._bounded_stage_bytes
        original_audit = execution.evidence_io._audit_stage

        def replaced_bytes(path, limit):
            if str(path).endswith("checker.stdout"):
                return b"valid\ninvalid\n"
            return original_bytes(path, limit)

        with patch.object(execution.evidence_io, "_bounded_stage_bytes",
                          side_effect=replaced_bytes):
            self.assertEqual(execution.audit_certificate(kind, anchors(kind))["state"],
                             "negative")
        for value in ({"failure_category": "checker_fault"},
                      {"tool": {"exit": {"value": 2}}}):
            damaged = {**record, **value}
            with patch.object(execution.evidence_io, "_stage_record",
                              side_effect=lambda path, stage: damaged if stage == "checker"
                              else original_record(path, stage)):
                self.assertEqual(execution.audit_certificate(kind, anchors(kind))["state"],
                                 "negative")
        with patch.object(execution.evidence_io, "_audit_stage",
                          return_value={"valid": False, "failures": ["scope escape"]}):
            self.assertEqual(execution.audit_certificate(kind, anchors(kind))["state"],
                             "negative")
        with patch.object(execution.evidence_io, "_audit_stage",
                          return_value={"valid": False, "failures": ["accounting lost"]}):
            self.assertEqual(execution.audit_certificate(kind, anchors(kind))["state"],
                             "negative")
        with patch.object(execution, "_pin", side_effect=ValueError("proof path changed")):
            with self.assertRaisesRegex(ValueError, "proof path changed"):
                execution.audit_certificate(kind, anchors(kind))


if __name__ == "__main__":
    unittest.main()
