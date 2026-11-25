#!/usr/bin/env python3
"""Bounded policy and retained-evidence checks for the Alethe runner."""

import hashlib
import json
import locations
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

import alethe_execution as execution
import alethe_gate as gate
import proof_scratch_limit as scratch


def _anchors(kind):
    return (execution._sha(execution.__file__),
            execution._sha(execution.PACKETS[kind]), execution.source_closure())


class AletheExecutionTest(unittest.TestCase):
    def clean_audit_fixture(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        parent = Path(directory.name)
        root = parent / "job"
        root.mkdir()
        ledger = parent / "ledger"
        ledger.mkdir()
        created = 1.0
        deadline = created + 2500
        source = b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n"
        proof = b"(\n(assume a0 p)\n(assume a1 (not p))\n(step t0 (cl) :rule resolution :premises (a0 a1))\n)"
        original = parent / "source.smt2"
        original.write_bytes(source)
        local = root / "original.smt2"
        local.write_bytes(source)
        (root / "producer.stdout").write_bytes(b"unsat\n" + proof)
        (root / "producer.stderr").write_bytes(b"")
        (root / "checker.stdout").write_bytes(b"valid\n")
        (root / "checker.stderr").write_bytes(b"")
        proof_path = root / "checked-proof.alethe"
        source_pin = gate.SourcePin(hashlib.sha256(source).hexdigest(), len(source))
        evidence = gate.gate(root / "producer.stdout", local, proof_path, source_pin=source_pin)
        packet = {"identity": "fixture", "job_root": str(root),
                  "proof_path": str(proof_path),
                  "original": {"path": str(original), "bytes": len(source),
                               "sha256": source_pin.sha256},
                  "limits": execution._expected_packet("synthetic", execution._manifest())["limits"]}
        (ledger / "fixture.json").write_text(json.dumps({
            "identity": "fixture", "job_root": str(root),
            "limits": json.loads(json.dumps(execution.supervision.Limits().__dict__)),
            "created_monotonic": created}))
        records = {
            "producer": {"failure_category": None, "started_monotonic": 10.0,
                         "finished_monotonic": 20.0, "deadline_monotonic": deadline},
            "checker": {"failure_category": None, "started_monotonic": 30.0,
                        "finished_monotonic": 40.0, "deadline_monotonic": deadline,
                        "tool": {"exit": {"value": 0}}},
        }
        patches = (
            patch.object(execution, "_checked", return_value=(packet, "0" * 64, [])),
            patch.object(execution, "_recheck", return_value=(packet, "0" * 64)),
            patch.object(execution.supervision, "LEDGER_ROOT", ledger),
            patch.object(execution.previous, "_stage_record",
                         side_effect=lambda unused_root, label: records[label]),
            patch.object(execution, "_stage_matches"),
            patch.object(execution.previous, "_audit_stage", return_value={"valid": True}),
            patch.object(execution.previous, "selected_reference_evidence", return_value={}),
        )
        for item in patches:
            item.start()
            self.addCleanup(item.stop)
        return packet, evidence, deadline, records

    def test_packets_and_descriptor_backed_checker_inputs(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        for kind in ("synthetic", "selected"):
            with self.subTest(kind=kind):
                frozen = locations.resolve_paths(json.loads(execution.PACKETS[kind].read_text()))
                with tempfile.TemporaryDirectory(dir="/tmp", prefix="alethe-descriptor-test-") as directory:
                    parent = Path(directory)
                    root = parent / execution.IDENTITIES[kind]
                    rerooted = {
                        **frozen,
                        "job_root": str(root),
                        "cwd": str(root / "work"),
                        "proof_path": str(root / "checked-proof.alethe"),
                        "producer_argv": [*frozen["producer_argv"][:-1], str(root / "original.smt2")],
                        "checker_argv": [*frozen["checker_argv"][:-2],
                                         str(root / "checked-proof.alethe"),
                                         str(root / "original.smt2")],
                    }
                    packet_path = parent / f"alethe-{kind}-execution.json"
                    packet_path.write_text(json.dumps(rerooted))
                    with patch.object(execution, "ROOT", parent), \
                            patch.dict(execution.PACKETS, {kind: packet_path}):
                        packet, _, identities = execution._checked(kind, _anchors(kind))
                        self.assertEqual(len(identities), 7)
                        self.assertEqual(packet["checker_argv"][1:-2], execution.CHECKER_FLAGS)
                        self.assertEqual(packet["producer_argv"][1:-1], execution.PRODUCER_FLAGS)
                        root = Path(packet["job_root"])
                        local = root / "original.smt2"
                        proof = {"path": packet["proof_path"], "bytes": 2, "sha256": "0" * 64}
                        argv = execution._stage_argv(packet, "checker", local, proof)
                        request = scratch.parse_stage_argv(argv)
                        self.assertEqual([item.source for item in request.inputs],
                            [Path(packet["checker"]["path"]), local, Path(packet["proof_path"])])
                        self.assertEqual([item.source for item in request.inputs],
                                         [item.destination for item in request.inputs])

    def test_packet_tamper_and_replay_refuse_before_reservation(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "packet.json"
            packet = locations.resolve_paths(json.loads(execution.PACKETS["synthetic"].read_text()))
            packet["checker_argv"].insert(1, "--rare-file")
            path.write_text(json.dumps(packet))
            with patch.dict(execution.PACKETS, {"synthetic": path}):
                with self.assertRaisesRegex(ValueError, "packet differs"):
                    execution._checked("synthetic", _anchors("synthetic"))
            packet, _, _ = execution._checked("synthetic", _anchors("synthetic"))
            with patch.object(execution.os.path, "lexists",
                              side_effect=lambda target: Path(target) == Path(packet["job_root"])):
                with patch.object(execution.supervision, "reserve",
                                  side_effect=AssertionError("reserved")):
                    with self.assertRaisesRegex(ValueError, "identity already used"):
                        execution.preflight("synthetic", _anchors("synthetic"))
            with self.assertRaisesRegex(ValueError, "resource policy"):
                execution._limits({**packet, "limits": {**packet["limits"],
                                      "total_seconds": 2501}})

    def test_selected_launch_requires_retained_synthetic_certificate(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with patch.object(execution.supervision, "reserve",
                          side_effect=AssertionError("reserved")):
            with self.assertRaises(ValueError):
                execution.execute("selected", _anchors("selected"),
                    {"synthetic": _anchors("synthetic")}, "0" * 64)

    def test_post_checker_recheck_rejects_same_byte_path_swap(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "source.smt2"
            local = root / "original.smt2"
            proof = root / "proof.alethe"
            for path, data in ((source, b"source"), (local, b"source"),
                               (proof, b"proof")):
                path.write_bytes(data)
            packet = {"original": {"path": str(source), "bytes": 6,
                                   "sha256": hashlib.sha256(b"source").hexdigest()}}
            proof_pin = {"path": str(proof), "bytes": 5,
                         "sha256": hashlib.sha256(b"proof").hexdigest()}
            local_identity = execution._verify_pin({**packet["original"], "path": str(local)})
            proof_identity = execution._verify_pin(proof_pin)
            with patch.object(execution, "_checked", return_value=(packet, "0" * 64, [])):
                execution._recheck("synthetic", (), [], local, proof_pin,
                                   local_identity, proof_identity)
                replacement = root / "replacement"
                replacement.write_bytes(b"proof")
                os.replace(replacement, proof)
                with self.assertRaisesRegex(ValueError, "proof identity changed"):
                    execution._recheck("synthetic", (), [], local, proof_pin,
                                       local_identity, proof_identity)

    def test_retained_audit_rechecks_proof_grammar(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        source = b"(set-logic QF_UF)\n(declare-fun p () Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n"
        proof = b"(\n(assume a0 p)\n(assume a1 (not p))\n(step t0 (cl) :rule hole :premises (a0 a1))\n)"
        raw = b"unsat\n" + proof
        with tempfile.TemporaryDirectory() as directory:
            parent = Path(directory)
            root = parent / "job"
            root.mkdir()
            ledger = parent / "ledger"
            ledger.mkdir()
            created = time.monotonic() - 2
            deadline = created + 2500
            (ledger / "fixture.json").write_text(json.dumps({
                "identity": "fixture", "job_root": str(root),
                "limits": json.loads(json.dumps(execution.supervision.Limits().__dict__)),
                "created_monotonic": created}))
            source_path = parent / "source.smt2"
            local = root / "original.smt2"
            raw_path = root / "producer.stdout"
            proof_path = root / "checked-proof.alethe"
            source_path.write_bytes(source)
            local.write_bytes(source)
            raw_path.write_bytes(raw)
            proof_path.write_bytes(proof)
            (root / "producer.stderr").write_bytes(b"")
            packet = {
                "identity": "fixture", "job_root": str(root), "proof_path": str(proof_path),
                "original": {"path": str(source_path), "bytes": len(source),
                             "sha256": hashlib.sha256(source).hexdigest()},
                "limits": execution._expected_packet("synthetic", execution._manifest())["limits"],
            }
            record = {"failure_category": None, "started_monotonic": created + 0.5,
                      "finished_monotonic": created + 1,
                      "deadline_monotonic": deadline}
            evidence = gate.GateEvidence(packet["original"]["sha256"], len(source),
                hashlib.sha256(raw).hexdigest(), len(raw), hashlib.sha256(proof).hexdigest(),
                6, len(proof), 3, 1, 2)
            with patch.object(execution, "_checked", return_value=(packet, "0" * 64, [])), \
                    patch.object(execution, "_recheck", return_value=(packet, "0" * 64)), \
                    patch.object(execution.supervision, "LEDGER_ROOT", ledger), \
                    patch.object(execution.previous, "_stage_record",
                                 return_value=record), \
                    patch.object(execution, "_stage_matches"), \
                    patch.object(execution.previous, "_audit_stage",
                                 return_value={"valid": True}):
                result = execution.audit("synthetic", _anchors("synthetic"), evidence)
            self.assertEqual(result["state"], "negative")
            self.assertIn("unapproved Alethe rule", result["reason"])

    def test_late_adjudication_accepts_in_window_stages_and_replays(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, evidence, deadline, records = self.clean_audit_fixture()
        with patch.object(execution.time, "monotonic", return_value=deadline + 100):
            live = execution.audit("synthetic", (), evidence)
        self.assertEqual(live["state"], "checked-certificate")
        self.assertEqual(live["attempt_deadline_monotonic"], deadline)
        self.assertGreater(live["adjudicated_monotonic"], deadline)
        live["audit_report"] = str(execution._report_path(packet))
        execution.previous._write_report(Path(packet["job_root"]), live)
        replay = execution.audit("synthetic", ())
        self.assertEqual(replay["state"], "checked-certificate")
        self.assertEqual(replay["adjudicated_monotonic"], live["adjudicated_monotonic"])
        self.assertLessEqual(records["checker"]["finished_monotonic"], deadline)

    def test_late_checker_cleanup_rejected_in_live_and_retained_audit(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, evidence, deadline, records = self.clean_audit_fixture()
        with patch.object(execution.time, "monotonic", return_value=deadline + 100):
            live = execution.audit("synthetic", (), evidence)
        self.assertEqual(live["state"], "checked-certificate")
        live["audit_report"] = str(execution._report_path(packet))
        execution.previous._write_report(Path(packet["job_root"]), live)
        records["checker"]["finished_monotonic"] = deadline + 0.1
        direct = execution.audit("synthetic", (), evidence)
        replay = execution.audit("synthetic", ())
        for result in (direct, replay):
            self.assertEqual(result["state"], "negative")
            self.assertIn("stage crossed total deadline", result["reason"])

    def test_pinned_strict_checker_positive_and_negative_fixtures(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        root = execution.TOOLCHAIN
        checker = str(root / "bin/carcara-1.1.0")
        cases = (
            ("tiny-uf-predicate-strict.alethe", "tiny-uf-predicate.smt2", 0, b"valid\n"),
            ("tiny-bool-strict.alethe", "wrong-original.smt2", 1, b"invalid\n"),
            ("hole.alethe", "tiny-bool.smt2", 0, b"holey\n"),
            ("unknown-rule-strict.alethe", "tiny-bool.smt2", 1, b"invalid\n"),
        )
        env = {key: value for key, value in os.environ.items() if not key.startswith("LD_")}
        for proof, original, expected_code, expected_out in cases:
            with self.subTest(proof=proof):
                process = subprocess.run([checker, *execution.CHECKER_FLAGS,
                    str(root / proof), str(root / original)], cwd=root, env=env,
                    capture_output=True, timeout=10, check=False)
                self.assertEqual(process.returncode, expected_code)
                self.assertEqual(process.stdout, expected_out)
                self.assertEqual(process.stderr == b"", expected_code == 0)


if __name__ == "__main__":
    unittest.main()
