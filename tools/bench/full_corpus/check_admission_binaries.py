"""Admission inventory on four real solver builds. `ci_checks.py weekly` runs this."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import admission_inventory as admission
from test_admission_inventory import source_case


SMT_ROOT = Path(__file__).resolve().parents[3]
FIXTURES = SMT_ROOT / "crates/native-consumer/tests/fixtures"


class AdmissionBinaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        target = SMT_ROOT / "target"
        target.mkdir(exist_ok=True)
        directory = tempfile.TemporaryDirectory(prefix="admission-test-builds-", dir=target)
        cls.addClassCleanup(directory.cleanup)
        binaries = Path(directory.name) / "binaries"
        binaries.mkdir()
        environment = dict(os.environ, CARGO_PROFILE_DEV_DEBUG="0",
                           CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_CODEGEN_UNITS="256")
        cls.binaries = {}
        for proofs in ("out", "in"):
            build_dir = Path(directory.name) / proofs
            for interface, manifest, executable in (
                ("cli", SMT_ROOT / "crates/axiom-smt/Cargo.toml", "axiom-smt"),
                ("native", SMT_ROOT / "crates/native-consumer/Cargo.toml",
                 "axiom-native-consumer"),
            ):
                command = ["cargo", "build", "--locked", "--no-default-features",
                           "--jobs", "2", "--manifest-path", str(manifest),
                           "--target-dir", str(build_dir), "--bin", executable]
                if proofs == "in":
                    command.extend(["--features", "proofs"])
                subprocess.run(command, cwd=SMT_ROOT, env=environment, check=True)
                binary = binaries / f"{interface}-{proofs}"
                shutil.copy2(build_dir / "debug" / executable, binary)
                cls.binaries[f"{interface}-{proofs}"] = binary
            shutil.rmtree(build_dir)

    def builds(self):
        return {name: {"binary": str(binary),
                       "binary_sha256": admission.digest(binary)}
                for name, binary in self.binaries.items()}

    def exercise(self, raw):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-test-") as temporary:
            root = Path(temporary)
            case = source_case(raw)
            source = root / "payloads" / case["identity"]
            source.parent.mkdir(parents=True)
            source.write_bytes(raw)
            job = root / "runs" / case["case_id"]
            job.mkdir(parents=True)
            packet = {"builds": self.builds(), "audit_sample_ids": [case["case_id"]]}
            admission.worker(root, case, packet)
            result = json.loads((job / "admission.json").read_bytes())
            for name, stage in result["stages"].items():
                for stream in ("stdout", "stderr"):
                    retained = (job / name / f"{stream}.raw").read_bytes()
                    self.assertEqual(len(retained), stage[f"{stream}_bytes"])
                    self.assertEqual(admission.sha(retained), stage[f"{stream}_sha256"])
            admission.durable_json(root / "packet.json", {
                "schema": "axiom-no-solve-admission-packet-v1", "case_count": admission.CASE_COUNT,
                "template_sha256": admission.preflight.TEMPLATE_SHA256,
                "archive_sha256": admission.ARCHIVE_SHA256, "v7_attestation_sha256": "c" * 64})
            admission.durable_json(job / "result.json", {})
            admission.append_event(root / "attempts.jsonl", {
                "kind": "reserve", "case_id": case["case_id"], "original_sha256": case["sha256"]})
            admission.append_event(root / "attempts.jsonl", {
                "kind": "finish", "case_id": case["case_id"], "outcome": {
                    "categories": {mode: row["category"] for mode, row in result["modes"].items()},
                    "runner_sha256": admission.digest(job / "result.json"),
                    "worker_sha256": admission.digest(job / "admission.json")}})
            reserved, finished = admission.ledger_state(root, [case])
            return result, admission.outcome_counts([case], reserved, finished, root)

    def test_complete_three_mode_preparation_has_no_status(self):
        raw = b"(set-logic QF_UF)\n(declare-const p Bool)\n(assert p)\n(check-sat)\n"
        result, inventory = self.exercise(raw)
        self.assertEqual({mode: row["category"] for mode, row in result["modes"].items()},
                         {mode: "matched" for mode in admission.MODES})
        self.assertEqual(result["retention"], "audit-sample-raw")
        self.assertEqual(len(result["stages"]), 8)
        self.assertTrue(all(row["queries"] == 1 for row in result["modes"].values()))
        self.assertEqual(inventory["counts"], {"finished": 1})

    def test_category_metadata_is_accepted_in_all_modes(self):
        raw = (b"(set-logic QF_UF)\n(set-info :category \"academic\")\n"
               b"(declare-const p Bool)\n(assert p)\n(check-sat)\n")
        result, inventory = self.exercise(raw)
        self.assertEqual({mode: row["category"] for mode, row in result["modes"].items()},
                         {mode: "matched" for mode in admission.MODES})
        self.assertEqual(len(result["stages"]), len(admission.STAGES))
        self.assertEqual(result["retention"], "audit-sample-raw")
        self.assertTrue(all(row["queries"] == 1 and not row["anomalies"]
                            for row in result["modes"].values()))
        self.assertEqual(inventory["counts"], {"finished": 1})

    def test_malformed_source_keeps_all_modes_in_denominator(self):
        result, inventory = self.exercise((FIXTURES / "malformed.smt2").read_bytes())
        categories = {mode: "malformed-source" for mode in admission.MODES}
        self.assertEqual({mode: row["category"] for mode, row in result["modes"].items()}, categories)
        self.assertEqual(len(result["stages"]), len(admission.MODES))
        self.assertEqual(result["retention"], "failure-raw")
        for mode, row in result["modes"].items():
            with self.subTest(mode=mode):
                self.assertEqual(row["capture_state"], "incomplete")
                self.assertEqual(row["queries"], 0)
                self.assertEqual(row["anomalies"][0]["kind"], "gap")
                self.assertEqual(row["anomalies"][0]["label"], "reader-error")
                self.assertTrue(row["anomalies"][0]["detail"].startswith("unterminated-list@"))
        for stage in result["stages"].values():
            self.assertNotEqual(stage["marker"]["child_returncode"], 0)
            self.assertEqual(stage["marker"]["failure_category"], "child_exit")
            self.assertTrue(stage["marker"]["streams_complete"])
        self.assertEqual(inventory["counts"], {"finished": 1})
        self.assertEqual(inventory["rows"][0]["outcome"]["categories"], categories)
        counts = {f"{mode}:malformed-source": 1 for mode in admission.MODES}
        self.assertEqual(inventory["category_by_family"], {"F": counts})
        self.assertEqual(inventory["category_by_status"], {"sat": counts})
        self.assertEqual(inventory["category_by_size_bin"], {"0": counts})
