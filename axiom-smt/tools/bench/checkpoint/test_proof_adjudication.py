import copy
import hashlib
import json
import locations
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import proof_adjudication as proof
import proof_execution as execution
import provision_proof_fixtures as provision


FIXTURES = Path(__file__).resolve().parent / "proof_fixtures"
REVIEWED_DRIVER_SHA256 = "8d4f1be244cdb4a7de9a131ba83601b231349a1627820c615ae1331e417d7abb"


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def pin(path):
    return {"path": str(path), "bytes": path.stat().st_size,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


class ProofAdjudicationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frozen = locations.resolve_paths(json.loads(proof.PACKET.read_text()))

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="checkpoint-028-proof-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.packet = copy.deepcopy(self.frozen)
        self.packet["original"] = pin(FIXTURES / "synthetic-qf-uf-unsat.smt2")
        self.packet["proof_path"] = str(self.root / "checked.cpc")
        self.packet["producer_argv"][-1] = str(self.root / "original.smt2")
        self.packet["limits"]["raw_and_proof_bytes"] = 1024 * 1024

    def stage(self):
        local = proof.retained_original_path(self.packet["proof_path"])
        if not local.exists():
            proof.stage_original(self.packet, self.packet["proof_path"])
        return local

    def extract(self, raw):
        if not hasattr(self, "closure"):
            self.closure = proof.signature_closure(self.frozen)
        self.stage()
        path = self.root / "producer.stdout"
        path.write_bytes(raw)
        return proof.extract_proof(path, self.packet["proof_path"], self.packet, self.closure)

    def check(self, path=None):
        proof.verify_bound_original(self.packet, self.packet["proof_path"])
        result = subprocess.run(
            [self.packet["checker"]["path"], "--require-proof-of-false", str(path or self.packet["proof_path"])],
            cwd=self.root, stdin=subprocess.DEVNULL, capture_output=True, timeout=5, preexec_fn=no_core)
        proof.verify_bound_original(self.packet, self.packet["proof_path"])
        return result

    def write_attack(self, raw, original):
        body = raw.split(b"\n", 1)[1].strip()
        self.assertTrue(body.startswith(b"(\n") and body.endswith(b"\n)"))
        path = self.root / "attack.cpc"
        prefix = b"".join(f'(include "{name}")\n'.encode() for name in proof.EXPECTED_ENTRYPOINTS)
        prefix += f'(reference "{original}")\n'.encode()
        path.write_bytes(prefix + body[2:-2] + b"\n")
        return path

    def reroot(self, packet, job):
        packet["job_root"] = str(job)
        packet["cwd"] = str(job / "work")
        packet["proof_path"] = str(job / "checked-proof.cpc")
        packet["producer_argv"][-1] = str(job / "original.smt2")

    def test_positive_exact_inline_reference(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw = (FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes()
        result = self.extract(raw)
        self.assertEqual(result["proof_steps"], 1)
        self.assertEqual(result["raw_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(result["proof_sha256"], proof.digest(self.packet["proof_path"]))
        self.assertIn(f'(reference "{self.root / "original.smt2"}")'.encode(),
                      Path(self.packet["proof_path"]).read_bytes())
        checked = self.check()
        self.assertTrue(proof.checker_verdict(checked.returncode, checked.stdout, checked.stderr))

    def test_wrong_original(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        self.packet["original"] = pin(FIXTURES / "synthetic-qf-uf-wrong.smt2")
        self.extract((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())
        checked = self.check()
        self.assertFalse(proof.checker_verdict(checked.returncode, checked.stdout, checked.stderr))

    def test_local_original_replacement_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        local = self.stage()
        local.write_bytes((FIXTURES / "synthetic-qf-uf-wrong.smt2").read_bytes())
        with self.assertRaises(FileExistsError):
            proof.stage_original(self.packet, self.packet["proof_path"])
        self.assertTrue(local.exists())
        with self.assertRaisesRegex(ValueError, "pinned file drift"):
            self.extract((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())

    def test_external_original_change_after_copy_rejected(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        external = self.root / "external.smt2"
        external.write_bytes((FIXTURES / "synthetic-qf-uf-unsat.smt2").read_bytes())
        self.packet["original"] = pin(external)
        self.stage()
        external.write_bytes((FIXTURES / "synthetic-qf-uf-wrong.smt2").read_bytes())
        with self.assertRaisesRegex(ValueError, "pinned file drift"):
            self.extract((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())

    def test_truncated_and_missing_final_step(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        for raw in (b"unsat\n(\n(assume @p1 true)\n", b"unsat\n(\n(assume @p1 true)\n)\n"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                self.extract(raw)
            self.assertFalse(Path(self.packet["proof_path"]).exists())
        self.extract((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())
        checked_proof = Path(self.packet["proof_path"]).read_bytes()
        for name, modified in (("truncated.cpc", checked_proof[:-8]),
                               ("missing-final.cpc", checked_proof.rsplit(b"(step ", 1)[0])):
            path = self.root / name
            path.write_bytes(modified)
            result = self.check(path)
            self.assertFalse(proof.checker_verdict(result.returncode, result.stdout, result.stderr))

    def test_trust_and_incomplete(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw = (FIXTURES / "trust.raw").read_bytes()
        with self.assertRaisesRegex(ValueError, "unapproved proof rule"):
            self.extract(raw)
        checked = self.check(self.write_attack(raw, self.stage()))
        self.assertEqual(checked.stdout, b"incomplete\n")
        self.assertFalse(proof.checker_verdict(checked.returncode, checked.stdout, checked.stderr))

    def test_nonfalse_conclusion_rejected(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw = (FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes()
        raw = raw.replace(b"(step @p3 false", b"(step @p3 true")
        with self.assertRaisesRegex(ValueError, "final false proof step"):
            self.extract(raw)

    def test_forged_rule_and_echo_spoof(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        for name in ("forged-rule.raw", "echo-trust.raw"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.extract((FIXTURES / name).read_bytes())
        forged = self.write_attack((FIXTURES / "forged-rule.raw").read_bytes(),
                                   FIXTURES / "synthetic-qf-uf-wrong.smt2")
        checked = self.check(forged)
        self.assertEqual(checked.stdout, b"correct\n")
        echo = self.write_attack((FIXTURES / "echo-trust.raw").read_bytes(), self.stage())
        checked = self.check(echo)
        self.assertEqual(checked.stdout, b"correct\nincomplete\n")
        self.assertFalse(proof.checker_verdict(0, b"correct\nincomplete\n", b""))
        self.assertFalse(proof.checker_verdict(1, b"correct\n", b""))
        self.assertFalse(proof.checker_verdict(0, b"correct\n", b"warning"))

    def test_raw_output_cap_and_extra_status(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw = (FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes()
        self.packet["limits"]["raw_and_proof_bytes"] = 8
        with self.assertRaisesRegex(ValueError, "raw output cap"):
            self.extract(raw)
        self.packet["limits"]["raw_and_proof_bytes"] = 1024 * 1024
        with self.assertRaisesRegex(ValueError, "trailing data"):
            self.extract(raw + b"sat\n")

    def test_parser_depth_node_deadline_and_combined_cap(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        deep = b"unsat\n(\n" + b"(" * 514 + b"x" + b")" * 514 + b"\n)\n"
        with self.assertRaisesRegex(ValueError, "depth cap"):
            self.extract(deep)
        raw = (FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes()
        with patch.object(proof, "MAX_COMMAND_NODES", 2):
            with self.assertRaisesRegex(ValueError, "node cap"):
                self.extract(raw)
        self.packet["limits"]["raw_and_proof_bytes"] = len(raw) + 1
        with self.assertRaisesRegex(ValueError, "combined raw and proof cap"):
            self.extract(raw)
        self.packet["limits"]["raw_and_proof_bytes"] = 1024 * 1024
        self.stage()
        raw_path = self.root / "producer.stdout"
        raw_path.write_bytes(raw)
        with self.assertRaises(TimeoutError):
            proof.extract_proof(raw_path, self.packet["proof_path"], self.packet,
                                self.closure, deadline=time.monotonic() - 1)

    def test_symlink_components_rejected(self):
        linked = self.root / "linked"
        linked.symlink_to(FIXTURES, target_is_directory=True)
        self.packet["original"] = pin(FIXTURES / "synthetic-qf-uf-unsat.smt2")
        self.packet["original"]["path"] = str(linked / "synthetic-qf-uf-unsat.smt2")
        with self.assertRaisesRegex(ValueError, "linked path component"):
            proof.stage_original(self.packet, self.packet["proof_path"])
        self.packet["original"] = pin(FIXTURES / "synthetic-qf-uf-unsat.smt2")
        self.packet["proof_path"] = str(linked / "checked.cpc")
        with self.assertRaisesRegex(ValueError, "linked path component"):
            proof.stage_original(self.packet, self.packet["proof_path"])

    def test_raw_path_replacement_during_extraction_rejected(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw_path = self.root / "producer.stdout"
        raw_path.write_bytes((FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes())
        self.stage()
        original_digest = proof.digest

        def replace_before_rehash(path):
            if Path(path) == raw_path:
                raw_path.write_bytes(b"sat\n")
            return original_digest(path)

        with patch.object(proof, "digest", side_effect=replace_before_rehash):
            with self.assertRaisesRegex(ValueError, "raw output changed"):
                proof.extract_proof(raw_path, self.packet["proof_path"], self.packet, self.closure)
        self.assertFalse(Path(self.packet["proof_path"]).exists())

    def test_same_byte_raw_path_replacement_during_extraction_rejected(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        raw_path = self.root / "producer.stdout"
        raw = (FIXTURES / "granularity-dsl-rewrite-dag.raw").read_bytes()
        raw_path.write_bytes(raw)
        self.stage()
        original_digest = proof.digest

        def replace_before_rehash(path):
            if Path(path) == raw_path:
                replacement = self.root / "replacement.stdout"
                replacement.write_bytes(raw)
                os.replace(replacement, raw_path)
            return original_digest(path)

        with patch.object(proof, "digest", side_effect=replace_before_rehash):
            with self.assertRaisesRegex(ValueError, "raw output changed"):
                proof.extract_proof(raw_path, self.packet["proof_path"], self.packet, self.closure)
        self.assertFalse(Path(self.packet["proof_path"]).exists())

    def test_packet_self_declared_substitute_and_signature_entrypoints(self):
        packet_path = self.root / "packet.json"
        job = self.root / "job-028"
        substitutions = (
            lambda p: (p["checker"].update(p["producer"]),
                       p.__setitem__("checker_argv", [p["producer"]["path"], "--require-proof-of-false",
                                                      p["proof_path"]])),
            lambda p: p["signature"].update(entrypoints=[item["path"] for item in p["signature"]["files"]]),
            lambda p: p["signature"].update(root=str(self.root)),
        )
        for mutation in substitutions:
            packet = copy.deepcopy(self.frozen)
            mutation(packet)
            self.reroot(packet, job)
            packet_path.write_text(json.dumps(packet))
            with self.assertRaisesRegex(ValueError, "independently anchored"):
                proof.packet_preflight(packet_path, reviewed_driver_sha256=REVIEWED_DRIVER_SHA256)
            self.assertFalse(Path(packet["job_root"]).exists())

    def test_packet_and_driver_change_cannot_self_authorize(self):
        packet = copy.deepcopy(self.frozen)
        self.reroot(packet, self.root / "job-028")
        changed_driver = self.root / "proof_adjudication.py"
        changed_driver.write_bytes(Path(proof.__file__).read_bytes() + b"\n")
        packet["driver_sha256"] = hashlib.sha256(changed_driver.read_bytes()).hexdigest()
        packet_path = self.root / "packet.json"
        packet_path.write_text(json.dumps(packet))
        with patch.object(proof, "__file__", str(changed_driver)):
            with self.assertRaisesRegex(ValueError, "driver revision drift"):
                proof.packet_preflight(packet_path, reviewed_driver_sha256=REVIEWED_DRIVER_SHA256)
        self.assertFalse(Path(packet["job_root"]).exists())

    def test_tampered_pins_and_caps_launch_nothing(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet_path = self.root / "packet.json"
        for mutation in (lambda p: p["original"].update(sha256="0" * 64),
                         lambda p: p["limits"].update(wall_seconds_each=1201)):
            packet = copy.deepcopy(self.frozen)
            mutation(packet)
            self.reroot(packet, self.root / "job-028")
            packet_path.write_text(json.dumps(packet))
            with self.assertRaises(ValueError):
                proof.packet_preflight(packet_path, reviewed_driver_sha256=REVIEWED_DRIVER_SHA256)
            self.assertFalse(Path(packet["job_root"]).exists())
        packet = copy.deepcopy(self.frozen)
        packet["signature"]["files"][0]["sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            proof.signature_closure(packet)

    def test_distinct_synthetic_packet_and_selected_no_launch(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('cvc5-static', 'AXIOM_BENCH_CVC5_STATIC'), ('ethos', 'AXIOM_BENCH_ETHOS')),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        self.closure = proof.signature_closure(self.frozen)
        synthetic, closure = proof.verify_packet(
            proof.SYNTHETIC_PACKET, reviewed_driver_sha256=REVIEWED_DRIVER_SHA256)
        self.assertEqual(synthetic["producer_argv"][-1],
                         str(proof.SYNTHETIC_JOB_ROOT / "original.smt2"))
        self.assertEqual(closure, self.closure)
        self.assertEqual(self.frozen["launch_authorization"], "none; independent packet review required")

        root = proof.SYNTHETIC_JOB_ROOT
        report_path = execution.report_path(root)

        def retained_snapshot(job_root, *, hash_files=True):
            job_report = execution.report_path(job_root)
            paths = [job_root, job_report]
            if job_root.is_dir():
                paths.extend(sorted(job_root.rglob("*")))
            observed = []
            for path in paths:
                if not os.path.lexists(path):
                    observed.append((str(path), None))
                    continue
                state = path.lstat()
                observed.append((str(path), state.st_dev, state.st_ino, state.st_mode,
                                 state.st_size, state.st_mtime_ns,
                                 proof.digest(path) if hash_files and path.is_file() and not path.is_symlink()
                                 else None))
            return tuple(observed)

        before = (retained_snapshot(root), retained_snapshot(proof.JOB_ROOT, hash_files=False))
        if root.exists():
            with self.assertRaisesRegex(ValueError, "job root occupied"):
                proof.packet_preflight(proof.SYNTHETIC_PACKET,
                                       reviewed_driver_sha256=REVIEWED_DRIVER_SHA256)
            if report_path.is_file():
                retained = locations.resolve_paths(json.loads(report_path.read_text()))
                observed = execution.audit_synthetic(
                    proof.digest(execution.__file__), proof.digest(proof.SYNTHETIC_PACKET),
                    execution.source_closure())
                self.assertEqual(observed["state"], "checked-certificate")
                self.assertEqual(retained, {**observed, "audit_report": str(report_path)})
        else:
            self.assertFalse(report_path.exists())
            self.assertEqual(proof.packet_preflight(
                proof.SYNTHETIC_PACKET, reviewed_driver_sha256=REVIEWED_DRIVER_SHA256),
                (synthetic, closure))
        result = subprocess.run([sys.executable, str(proof.__file__), "execute"],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertEqual((retained_snapshot(root),
                          retained_snapshot(proof.JOB_ROOT, hash_files=False)), before)

    def test_provisioner_preserves_mismatched_existing_artifact(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion/ethos-linux-x86_64-0.2.4.zip',
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        asset = {**provision.ASSETS["ethos"], "binary": self.root / "ethos"}
        asset["binary"].write_bytes(b"substitute")
        with self.assertRaisesRegex(ValueError, "release binary drift"):
            provision.install_zip("ethos", asset, download=False)
        self.assertEqual(asset["binary"].read_bytes(), b"substitute")


if __name__ == "__main__":
    unittest.main()
