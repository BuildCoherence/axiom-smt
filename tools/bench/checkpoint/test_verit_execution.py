#!/usr/bin/env python3
"""Check the veriT proof packet and observable negative outcomes."""

import copy
import json
import locations
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import alethe_gate as gate
import proof_scratch_limit as scratch
import test_verit_gate as fixtures
import verit_execution as execution


def anchors(kind):
    return (execution._sha(execution.__file__),
            execution._sha(execution.PACKETS[kind]), execution.source_closure())


class VeriTExecutionTest(unittest.TestCase):
    def test_packets_and_producer_file_binding(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        for kind in execution.PACKETS:
            with self.subTest(kind=kind):
                packet, _, identities = execution._checked(kind, anchors(kind))
                self.assertEqual(len(identities), 11)
                self.assertEqual(packet["producer_argv"][3],
                                 f"--proof={scratch.PROOF_DESTINATION}")
                self.assertEqual(packet["checker_argv"][1:-2],
                                 list(execution.CHECKER_FLAGS))
                self.assertNotIn("--expand-let-bindings", packet["checker_argv"])
                with tempfile.TemporaryDirectory() as directory:
                    packet = copy.deepcopy(packet)
                    root = Path(directory) / "job"
                    packet["job_root"] = str(root)
                    packet["cwd"] = str(root / "work")
                    packet["proof_path"] = str(root / "producer.proof")
                    packet["producer_argv"][-1] = str(root / "original.smt2")
                    packet["checker_argv"][-2:] = [packet["proof_path"],
                                                    str(root / "original.smt2")]
                    binding = scratch.WritableProof(root / "producer.proof",
                        scratch.PROOF_DESTINATION, 1, 2, execution.PROOF_LIMIT_BYTES)
                    argv = execution._stage_argv(packet, "producer",
                        root / "original.smt2", binding=binding)
                    request = scratch.parse_stage_argv(argv)
                    self.assertEqual(request.writable_proof, binding)
                    self.assertEqual(request.tool_argv, packet["producer_argv"])
                    record = {"argv": argv, "env": packet["env"], "cwd": packet["cwd"],
                              "output_cap": execution.RAW_CAP_BYTES,
                              "local_original": str(root / "original.smt2"),
                              "proof_path": packet["proof_path"]}
                    execution._stage_matches(packet, "producer", root / "original.smt2",
                                             None, record)
                    record["output_cap"] += 1
                    with self.assertRaisesRegex(ValueError, "request differs"):
                        execution._stage_matches(packet, "producer", root / "original.smt2",
                                                 None, record)

    def test_packet_tamper_identity_and_selected_guard(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with tempfile.TemporaryDirectory() as directory:
            packet = locations.resolve_paths(json.loads(execution.PACKETS["synthetic"].read_text()))
            altered = Path(directory) / "packet.json"
            packet["producer_argv"][3] = "--proof=/tmp/other"
            altered.write_text(json.dumps(packet))
            with patch.dict(execution.PACKETS, {"synthetic": altered}):
                with self.assertRaisesRegex(ValueError, "packet differs"):
                    execution._checked("synthetic", anchors("synthetic"))
            packet, _, _ = execution._checked("synthetic", anchors("synthetic"))
            with patch.object(execution.os.path, "lexists",
                              side_effect=lambda path: Path(path) == Path(packet["job_root"])):
                with self.assertRaisesRegex(ValueError, "already spent"):
                    execution.preflight("synthetic", anchors("synthetic"))
            with patch.object(execution.supervision, "reserve",
                              side_effect=AssertionError("selected reserved")):
                with self.assertRaises(ValueError):
                    execution.execute("selected", anchors("selected"),
                                      anchors("synthetic"), "0" * 64)
            with self.assertRaisesRegex(ValueError, "resource policy"):
                execution._limits({**packet, "limits": {**packet["limits"],
                    "proof_file_limit_bytes": packet["limits"]["proof_file_limit_bytes"] + 1}})

    def test_status_and_stdout_fallback_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "producer.stdout").write_bytes(b"unsat\n")
            (root / "producer.stderr").write_bytes(b"")
            self.assertEqual(execution._producer_output(root), b"unsat\n")
            (root / "producer.stdout").write_bytes(b"unsat\n" + fixtures.DIRECT_PROOF)
            (root / "producer.stderr").write_bytes(b"cannot open proof\n")
            with self.assertRaises(ValueError):
                execution._producer_output(root)
            (root / "producer.stderr").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "not exact unsat"):
                execution._producer_output(root)
            (root / "producer.stdout").write_bytes(b"x" * (execution.RAW_CAP_BYTES + 1))
            with self.assertRaisesRegex(ValueError, "oversized"):
                execution._producer_output(root)

    def test_strict_checker_and_gate_reject_proof_mutations(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/alethe-toolchain-v1',
            '${AXIOM_SMT_STATE}/toolchains/verit-toolchain-v1',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        checker = execution._manifest()["checker"]["binary"]["path"]
        cases = (
            (fixtures.LET_SOURCE, fixtures.LET_PROOF, True),
            (fixtures.LET_SOURCE.replace(b"(not ?v_0)", b"?v_0"), fixtures.LET_PROOF, False),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF.replace(
                b"th_resolution", b"hole"), False),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF.replace(
                b"th_resolution", b"unknown_rule"), False),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF[:-2], False),
            (fixtures.DIRECT_SOURCE, fixtures.DIRECT_PROOF + b"sat\n", False),
        )
        env = {key: value for key, value in os.environ.items() if not key.startswith("LD_")}
        for source, proof, positive in cases:
            with self.subTest(source=source, proof=proof):
                with tempfile.TemporaryDirectory() as directory:
                    original = Path(directory) / "original.smt2"
                    output = Path(directory) / "proof.alethe"
                    original.write_bytes(source)
                    output.write_bytes(proof)
                    pin = gate.SourcePin(execution._sha(original), len(source))
                    if positive:
                        evidence = gate.gate_file(output, original, source_pin=pin)
                        self.assertGreater(evidence.steps, 0)
                        process = subprocess.run([checker, *execution.CHECKER_FLAGS,
                            str(output), str(original)], env=env, cwd=directory,
                            capture_output=True, timeout=10, check=False)
                        self.assertEqual((process.returncode, process.stdout,
                                          process.stderr), (0, b"valid\n", b""))
                    else:
                        with self.assertRaises(ValueError):
                            gate.gate_file(output, original, source_pin=pin)


if __name__ == "__main__":
    unittest.main()
