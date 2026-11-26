import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import admission_inventory as admission


SMT_ROOT = Path(__file__).resolve().parents[3]
FIXTURES = Path(__file__).resolve().parents[1] / "native_consumer/tests/fixtures"


class AdmissionInventoryTests(unittest.TestCase):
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
                ("cli", SMT_ROOT / "Cargo.toml", "axiom-smt"),
                ("native", SMT_ROOT / "tools/bench/native_consumer/Cargo.toml",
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

    def attestation_fixture(self):
        selected = []
        traced = []
        rows = []
        for ordinal in range(1, 69):
            case_id = f"checkpoint-{ordinal:03d}"
            identity = f"non-incremental/QF_UF/fixture/{case_id}.smt2"
            original_sha256 = admission.sha(identity.encode())
            selected.append({"case_id": case_id, "identity": identity,
                             "sha256": original_sha256})
            traced.append({"case_id": case_id, "identity": identity,
                           "original_sha256": original_sha256,
                           "status": "preflight-incomplete" if ordinal == 61 else "trace"})
            for mode in admission.MODES:
                rows.append({"case_id": case_id, "mode": mode, "identity": identity,
                             "original_sha256": original_sha256,
                             "category": "malformed" if ordinal == 61 else "matched"})
        selection_bytes = json.dumps({"cases": selected}).encode()
        manifest_bytes = json.dumps({"cases": traced}).encode()
        attestation = {"schema": "axiom-smt-selected-attestation-v1", "complete": True,
                       "selection_sha256": admission.sha(selection_bytes),
                       "manifest_sha256": admission.sha(manifest_bytes),
                       "counts": {"matched": 201, "malformed": 3, "unsupported": 0,
                                  "stopped/no-snapshot": 0, "implementation-error": 0},
                       "rows": rows}
        return attestation, selection_bytes, manifest_bytes

    def builds(self):
        return {name: {"binary": str(binary),
                       "binary_sha256": admission.digest(binary)}
                for name, binary in self.binaries.items()}

    def case(self, raw):
        return {"case_id": "fixture-001", "identity": "non-incremental/QF_UF/F/test.smt2",
                "family": "F", "status_label": "sat", "size_bin": 0,
                "bytes": len(raw), "sha256": admission.sha(raw)}

    def exercise(self, raw):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-test-") as temporary:
            root = Path(temporary)
            case = self.case(raw)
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

    def test_ledger_rejects_duplicate_and_unpaired_events(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-ledger-test-") as temporary:
            root = Path(temporary)
            (root / "packet.json").write_text("{}\n")
            case = self.case(b"x")
            ledger = root / "attempts.jsonl"
            admission.append_event(ledger, {"kind": "reserve", "case_id": case["case_id"],
                                            "original_sha256": case["sha256"]})
            reserved, finished = admission.ledger_state(root, [case])
            self.assertEqual(reserved, {case["case_id"]})
            self.assertEqual(finished, {})
            admission.append_event(ledger, {"kind": "reserve", "case_id": case["case_id"],
                                            "original_sha256": case["sha256"]})
            with self.assertRaisesRegex(ValueError, "duplicate reservation"):
                admission.ledger_state(root, [case])

    def test_clean_bounded_runner_uses_absent_interrupt_marker(self):
        scope = "/sys/fs/cgroup/test.scope"
        result = {"error": None,
                  "supervisor": {"owned_cgroup": scope, "supervisor_error": None,
                                 "cleanup_failed": False, "supervisor_deadline_hit": False,
                                 "interrupted": None, "cleanup_intervened": False,
                                 "survivor_process_group": None, "cleanup_errors": [],
                                 "runner_returncode": 0,
                                 "cgroup_after_cleanup": {"path": scope, "populated": False,
                                                          "pids": []}},
                  "outcome": {"accounting_valid": True,
                              "tool_output_header_valid": True, "tool_returnvalue": 0,
                              "execution_status": "protocol_error"}}
        self.assertTrue(admission.runner_clean(result, "a" * 64))
        result["supervisor"]["interrupted"] = "SIGTERM"
        self.assertFalse(admission.runner_clean(result, "a" * 64))

    def test_selected_attestation_requires_full_source_bound_matrix(self):
        attestation, selection_bytes, manifest_bytes = self.attestation_fixture()
        admission.verify_attestation_population(attestation, selection_bytes, manifest_bytes)

        def reject(mutator, reason):
            changed = json.loads(json.dumps(attestation))
            mutator(changed)
            with self.assertRaisesRegex(ValueError, reason):
                admission.verify_attestation_population(changed, selection_bytes, manifest_bytes)

        reject(lambda value: value["rows"].__setitem__(1, value["rows"][0]),
               "case/mode matrix differs")
        reject(lambda value: value["rows"][0].__setitem__("case_id", "checkpoint-069"),
               "case/mode matrix differs")
        reject(lambda value: value["rows"][0].__setitem__("category", "unsupported"),
               "category counts differ")
        reject(lambda value: value["counts"].__setitem__("malformed", 2),
               "category counts differ")
        reject(lambda value: value["rows"][0].__setitem__("original_sha256", "0" * 64),
               "case result differs")
        reject(lambda value: (value["rows"][0].__setitem__("category", "malformed"),
                              value["rows"][180].__setitem__("category", "matched")),
               "case result differs")
        with self.assertRaisesRegex(ValueError, "source pins differ"):
            admission.verify_attestation_population(attestation, selection_bytes,
                                                    manifest_bytes + b" ")

    def test_selected_builds_bind_certify_out(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            attestation, _, _ = self.attestation_fixture()
            paths = {}
            modes = {"cli-out": "compiled-out", "cli-in": "enabled",
                     "native-out": "compiled-out", "native-in": "enabled"}
            for name, mode in modes.items():
                binary, receipt = root / name, root / f"{name}.json"
                binary.write_bytes(name.encode())
                interface, proofs = name.split("-")
                receipt.write_text(json.dumps({"schema": admission.build_receipt.SCHEMA,
                                               "interface": interface, "proofs": proofs, "certify": "out"}))
                paths[name] = binary, receipt
                interface = name.split("-")[0]
                for row in attestation["rows"]:
                    if row["case_id"] == "checkpoint-001" and row["mode"] == mode:
                        row[f"{interface}_binary_sha256"] = admission.digest(binary)
                        row[f"{interface}_build_receipt_sha256"] = admission.digest(receipt)
            inventory = root / "inventory.json"
            inventory.write_text(json.dumps(attestation))
            pin = root / "pin.json"
            pin.write_text(json.dumps({"inventory_sha256": admission.digest(inventory)}))

            def verified(_root, binary, _receipt, _pin):
                interface, proofs = binary.name.split("-")
                return {"schema": admission.build_receipt.SCHEMA, "interface": interface,
                        "proofs": proofs, "certify": "out"}

            with patch.object(admission, "verify_attestation_population"), \
                    patch.object(admission.build_receipt, "verify_runtime", side_effect=verified):
                self.assertEqual(len(admission.verify_builds(paths, inventory, pin)[1]), 4)
                for name in modes:
                    def substituted(source, binary, receipt, digest):
                        record = verified(source, binary, receipt, digest)
                        if binary.name == name:
                            record["certify"] = "in"
                        return record
                    with self.subTest(name=name), patch.object(
                            admission.build_receipt, "verify_runtime", side_effect=substituted):
                        with self.assertRaisesRegex(ValueError, "certify mode"):
                            admission.verify_builds(paths, inventory, pin)

    def test_prepare_records_explicit_attestation_binding(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-prepare-test-") as temporary:
            base = Path(temporary)
            root = base / "inventory"
            attestation = base / "selected-attestation.json"
            pin_path = base / "selected-pin.json"
            archive = base / "archive"
            archive.write_bytes(b"pinned archive")
            builds = {name: {"binary": f"/tmp/{name}", "receipt": f"/tmp/{name}.json",
                             "binary_sha256": "a" * 64, "receipt_sha256": "b" * 64}
                      for name in ("cli-out", "cli-in", "native-out", "native-in")}
            with (patch.object(admission, "verify_template", return_value={"cases": []}),
                  patch.object(admission, "verify_builds", return_value=("c" * 64, builds)) as verify,
                  patch.object(admission.selection, "ARCHIVE", archive),
                  patch.object(admission, "ARCHIVE_SHA256", admission.digest(archive)),
                  patch.object(admission.preflight, "_archive_and_payloads")):
                admission.prepare(root, {}, attestation, pin_path)
                verify.assert_called_once_with({}, attestation, pin_path)
                packet = json.loads((root / "packet.json").read_bytes())
                self.assertEqual(packet["schema"], "axiom-no-solve-admission-packet-v2")
                self.assertEqual(packet["attestation_path"], str(attestation))
                self.assertEqual(packet["attestation_pin_path"], str(pin_path))
                self.assertEqual(packet["attestation_sha256"], "c" * 64)
                state = admission.revision_state(root)
                self.assertEqual(state["attestation_path"], str(attestation))
                self.assertEqual(state["attestation_pin_path"], str(pin_path))

    def test_prepare_rejects_stale_attestation_before_creating_packet(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-stale-test-") as temporary:
            base = Path(temporary)
            root = base / "inventory"
            stale = base / "stale-attestation.json"
            stale.write_bytes(b"{}\n")
            pin_path = base / "selected-pin.json"
            pin_path.write_text(json.dumps({"inventory_sha256": "0" * 64}))
            with patch.object(admission, "verify_template", return_value={"cases": []}):
                with self.assertRaisesRegex(ValueError, "selected admission seal differs"):
                    admission.prepare(root, {}, stale, pin_path)
            self.assertFalse(root.exists())

    def test_v2_run_rejects_changed_attestation_or_pin_before_reservation(self):
        case = self.case(b"(set-logic QF_UF)\n(assert true)\n(check-sat)\n")
        for changed in ("attestation", "pin"):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory(
                    prefix="axiom-admission-v2-run-test-") as temporary:
                root = Path(temporary)
                attestation = root / "attestation.json"
                original = b'{"schema":"fixture"}\n'
                attestation.write_bytes(original)
                pin_path = root / "selected-pin.json"
                pin_path.write_text(json.dumps({"inventory_sha256": admission.sha(original)}))
                builds = {name: {"binary": f"/tmp/{name}", "receipt": f"/tmp/{name}.json",
                                 "binary_sha256": "a" * 64, "receipt_sha256": "b" * 64}
                          for name in ("cli-out", "cli-in", "native-out", "native-in")}
                packet = {"schema": "axiom-no-solve-admission-packet-v2",
                          "case_count": admission.CASE_COUNT,
                          "template_sha256": admission.preflight.TEMPLATE_SHA256,
                          "archive_sha256": admission.ARCHIVE_SHA256,
                          "attestation_path": str(attestation),
                          "attestation_pin_path": str(pin_path),
                          "attestation_sha256": admission.sha(original),
                          "harness_sha256": admission.digest(admission.__file__),
                          "builds": builds}
                admission.durable_json(root / "packet.json", packet)
                if changed == "attestation":
                    attestation.write_bytes(b'{"schema":"changed"}\n')
                else:
                    pin_path.write_text(json.dumps({"inventory_sha256": "0" * 64}))
                with (patch.object(admission, "verify_template", return_value={"cases": [case]}),
                      patch.object(admission.run, "run_job") as launch):
                    with self.assertRaisesRegex(ValueError, "selected admission seal differs"):
                        admission.run_batch(root, 1, admission.MINIMUM_BATCH_SECONDS)
                    launch.assert_not_called()
                self.assertFalse((root / "budget.jsonl").exists())
                self.assertFalse((root / "attempts.jsonl").exists())

    def test_append_only_revision_chain_preserves_base_packet(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-revision-test-") as temporary:
            root = Path(temporary)
            builds = {name: {"binary": "/tmp/binary", "binary_sha256": "a" * 64,
                             "receipt": "/tmp/receipt", "receipt_sha256": "b" * 64}
                      for name in ("cli-out", "cli-in", "native-out", "native-in")}
            packet = {"schema": "axiom-no-solve-admission-packet-v1",
                      "case_count": admission.CASE_COUNT,
                      "template_sha256": admission.preflight.TEMPLATE_SHA256,
                      "archive_sha256": admission.ARCHIVE_SHA256,
                      "v7_attestation_sha256": "c" * 64,
                      "harness_sha256": "d" * 64,
                      "builds": builds}
            base_sha = admission.durable_json(root / "packet.json", packet)
            self.assertEqual(admission.revision_state(root)["revision_sha256"], base_sha)
            revision = {"schema": "axiom-no-solve-admission-revision-v1",
                        "packet_sha256": base_sha, "previous_sha256": base_sha,
                        "harness_sha256": admission.digest(admission.__file__),
                        "attestation_path": admission.preflight.full_protocol.resolve_paths(admission.LEGACY_ATTESTATION),
                        "attestation_pin_path": str(admission.ATTESTATION_PIN),
                        "attestation_sha256": "c" * 64, "builds": builds}
            admission.append_event(root / "revisions.jsonl", revision)
            state = admission.revision_state(root)
            self.assertEqual(state["harness_sha256"], admission.digest(admission.__file__))
            self.assertEqual(json.loads((root / "packet.json").read_bytes()), packet)
            self.assertNotEqual(state["revision_sha256"], base_sha)
            revision["previous_sha256"] = "e" * 64
            admission.append_event(root / "revisions.jsonl", revision)
            with self.assertRaisesRegex(ValueError, "admission revision 2 differs"):
                admission.revision_state(root)

    def test_budget_reservations_cap_batches_and_charge_legacy_attempts(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-budget-test-") as temporary:
            root = Path(temporary)
            self.assertEqual(admission.budget_state(root, 3)["remaining_seconds"],
                             admission.CAMPAIGN_WALL_SECONDS - 3 * admission.CASE_OUTER_SECONDS)
            self.assertEqual(admission.reserve_budget(root, 3, 7200, 1),
                             admission.MINIMUM_BATCH_SECONDS)
            state = admission.budget_state(root, 4)
            self.assertEqual(state["legacy_reserved"], 3)
            self.assertEqual(state["allocated_seconds"], admission.MINIMUM_BATCH_SECONDS)
            with self.assertRaisesRegex(ValueError, "batch wall outside bounded policy"):
                admission.reserve_budget(root, 4, 7201, None)
            with self.assertRaisesRegex(ValueError, "batch wall outside bounded policy"):
                admission.reserve_budget(root, 4, admission.MINIMUM_BATCH_SECONDS - 1, None)
            ledger = root / "budget.jsonl"
            ledger.write_bytes(ledger.read_bytes()[:-1])
            with self.assertRaisesRegex(ValueError, "incomplete budget event"):
                admission.budget_state(root, 4)

    def test_unclean_scope_stops_before_next_reservation_and_blocks_resume(self):
        with tempfile.TemporaryDirectory(prefix="axiom-admission-stop-test-") as temporary:
            root = Path(temporary)
            identity = "non-incremental/QF_UF/fixture/test.smt2"
            cases = []
            for number in (1, 2):
                raw = f"(set-logic QF_UF)\n(assert true)\n; {number}\n(check-sat)\n".encode()
                case = {"case_id": f"full-{number:05d}", "identity": identity + str(number),
                        "family": "fixture", "status_label": "sat", "size_bin": 0,
                        "bytes": len(raw), "sha256": admission.sha(raw)}
                source = root / "payloads" / case["identity"]
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(raw)
                cases.append(case)
            (root / "runs").mkdir()
            builds = {name: {"binary": f"/tmp/{name}", "receipt": f"/tmp/{name}.json",
                             "binary_sha256": "a" * 64, "receipt_sha256": "b" * 64}
                      for name in ("cli-out", "cli-in", "native-out", "native-in")}
            packet = {"harness_sha256": admission.digest(admission.__file__),
                      "template_sha256": admission.preflight.TEMPLATE_SHA256,
                      "archive_sha256": admission.ARCHIVE_SHA256,
                      "case_count": admission.CASE_COUNT, "builds": builds,
                      "attestation_path": "/tmp/fixture-attestation.json",
                      "attestation_pin_path": "/tmp/fixture-pin.json",
                      "attestation_sha256": "c" * 64}
            packet["revision_sha256"] = admission.durable_json(root / "packet.json", packet)
            launches = []

            def unsafe_result(request):
                launches.append(request["run_id"])
                job = Path(request["output_dir"]) / request["run_id"]
                job.mkdir()
                result = {"error": None, "supervisor": {"cleanup_failed": True},
                          "outcome": {"execution_status": "protocol_error"}}
                (job / "result.json").write_text(json.dumps(result))
                return result

            with (patch.object(admission, "verify_template", return_value={"cases": cases}),
                  patch.object(admission, "revision_state", return_value=packet),
                  patch.object(admission, "verify_builds", return_value=("c" * 64, builds)),
                  patch.object(admission.run, "run_job", side_effect=unsafe_result)):
                admission.run_batch(root, None, admission.MINIMUM_LAUNCH_SECONDS + 10)
                self.assertEqual(launches, [cases[0]["case_id"]])
                reserved, finished = admission.ledger_state(root, cases)
                self.assertEqual(reserved, {cases[0]["case_id"]})
                self.assertTrue(finished[cases[0]["case_id"]]["outcome"]["halt_campaign"])
                with self.assertRaisesRegex(ValueError, "prior unsafe admission result"):
                    admission.run_batch(root, None, admission.MINIMUM_LAUNCH_SECONDS + 10)
                self.assertEqual(launches, [cases[0]["case_id"]])

                single_root = root / "one-case-batch"
                single_root.mkdir()
                shutil.copytree(root / "payloads", single_root / "payloads")
                (single_root / "runs").mkdir()
                shutil.copy2(root / "packet.json", single_root / "packet.json")
                admission.run_batch(single_root, 1, admission.BATCH_WALL_SECONDS)
                self.assertEqual(launches, [cases[0]["case_id"], cases[0]["case_id"]])
                self.assertEqual(admission.budget_state(single_root, 1)["allocated_seconds"],
                                 admission.MINIMUM_BATCH_SECONDS)


if __name__ == "__main__":
    unittest.main()
