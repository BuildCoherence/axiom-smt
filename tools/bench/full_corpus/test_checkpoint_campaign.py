"""No-solver tests for the selected checkpoint manifest and no-retry ledger."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import checkpoint_campaign as campaign


class CheckpointCampaignTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((campaign.CHECKPOINT / "numerical-exits-v1.json").read_text())
        cls.selection = json.loads((campaign.CHECKPOINT / "selection.json").read_text())

    @staticmethod
    def small_job(root, *, source_invalid=False):
        run_id = ("checkpoint-061-r1-native-enabled" if source_invalid
                  else "checkpoint-001-r1-cli-compiled-out")
        row = {"run_id": run_id, "ordinal": 1,
               "case_id": "checkpoint-061" if source_invalid else "checkpoint-001",
               "interface": "native" if source_invalid else "cli",
               "source_invalid_no_launch": source_invalid,
               "request": {"run_id": run_id, "argv": ["/bin/true"],
                           "cwd": str(root / "runs" / run_id),
                           "output_dir": str(root / "results"), "env": {"LC_ALL": "C"},
                           "physical_cores": [0, 1, 2, 3], "cpu_seconds": 80,
                           "wall_seconds": 20, "memory_bytes": 30_000_000_000,
                           "supervisor_deadline_seconds": 30, "cleanup_seconds": 2}}
        jobs = [{"job": index, "first_ordinal": 1 if index == 1 else 2,
                 "last_ordinal": 1 if index == 1 else 2, "cpu_budget_seconds": 12000,
                 "monotonic_wall_budget_seconds": 5400} for index in range(1, 7)]
        return {"archive_root": str(root), "requests": [row], "jobs": jobs}, row

    def test_frozen_schedule_has_exact_816_order_and_six_no_launch_ids(self):
        rows = campaign.numeric_schedule(self.packet, self.selection)
        self.assertEqual(len(rows), 816)
        self.assertEqual([row["ordinal"] for row in rows], list(range(1, 817)))
        invalid = [row["run_id"] for row in rows if row["case_id"] == "checkpoint-061"
                   and row["interface"] == "native"]
        self.assertEqual(len(invalid), 6)
        self.assertEqual(invalid,
                         self.packet["candidate_schedule"]["native_source_invalid_no_launch"]["run_ids"])
        self.assertEqual(len([row for row in rows if row["case_id"] == "checkpoint-061"
                              and row["interface"] == "cli"]), 6)

    def test_schedule_rejects_reordered_or_widened_exception(self):
        packet = copy.deepcopy(self.packet)
        packet["candidate_schedule"]["requests"][0], packet["candidate_schedule"]["requests"][1] = (
            packet["candidate_schedule"]["requests"][1],
            packet["candidate_schedule"]["requests"][0])
        with self.assertRaisesRegex(RuntimeError, "literal 816-request order"):
            campaign.numeric_schedule(packet, self.selection)
        packet = copy.deepcopy(self.packet)
        packet["candidate_schedule"]["native_source_invalid_no_launch"]["run_ids"].pop()
        with self.assertRaisesRegex(RuntimeError, "nonstandard-source exception"):
            campaign.numeric_schedule(packet, self.selection)

    def test_exact_cli_native_argv_and_061_no_launch(self):
        payloads = campaign.reference_job.locations.resolve_paths(self.selection["reference_job"]["root"])
        if not all((Path(payloads) / "payloads" / case["identity"]).is_file()
                   for case in self.selection["cases"]):
            self.skipTest("configured AXIOM_SMT_STATE checkpoint payloads are absent")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            builds = {}
            for interface in ("cli", "native"):
                for proofs in ("out", "in"):
                    key = f"{interface}-{proofs}"
                    binary = root / key
                    binary.write_text(key)
                    builds[key] = {"binary": str(binary), "receipt": str(root / f"{key}.json"),
                                   "receipt_sha256": key.encode().hex().ljust(64, "0")}
            cases = self.selection["cases"]
            inventory = {"complete": True,
                         "selection_sha256": campaign.reference_job.SELECTION_SHA256,
                         "manifest_sha256": campaign.replay_pinned.MANIFEST_SHA256,
                         "rows": []}
            for case in cases:
                for mode in campaign.MODES:
                    proofs = campaign.MODES[mode][0]
                    inventory["rows"].append({
                        "case_id": case["case_id"], "mode": mode,
                        "category": "malformed" if case["case_id"] == "checkpoint-061"
                        else "matched", "original_sha256": case["sha256"],
                        **({} if case["case_id"] == "checkpoint-061"
                           else {"trace_sha256": "0" * 64}),
                        **{f"{interface}_binary_sha256": campaign.digest(
                            Path(builds[f"{interface}-{proofs}"]["binary"]))
                           for interface in ("cli", "native")},
                        **{f"{interface}_build_receipt_sha256":
                           builds[f"{interface}-{proofs}"]["receipt_sha256"]
                           for interface in ("cli", "native")}})
            rows = campaign.build_requests(self.packet, self.selection, inventory, builds,
                                           Path("/tmp/attestation-v9"), Path("/tmp/campaign"),
                                           Path("/usr/bin/python3"))
            self.assertEqual(len(rows), 816)
            self.assertEqual(sum(row["source_invalid_no_launch"] for row in rows), 6)
            malformed = next(row for row in inventory["rows"]
                             if row["case_id"] == "checkpoint-061")
            malformed["trace_sha256"] = "f" * 64
            with self.assertRaisesRegex(RuntimeError, "nonstandard source differs"):
                campaign.build_requests(self.packet, self.selection, inventory, builds,
                                        Path("/tmp/attestation-v9"), Path("/tmp/campaign"),
                                        Path("/usr/bin/python3"))
            del malformed["trace_sha256"]
            for row in rows:
                argv = row["request"]["argv"]
                self.assertEqual(row["request"]["run_id"], row["run_id"])
                self.assertEqual(row["request"]["physical_cores"], [0, 1, 2, 3])
                self.assertEqual(row["request"]["wall_seconds"], 20)
                if row["interface"] == "cli":
                    self.assertEqual(argv[1], "--competition")
                    self.assertEqual("--proofs" in argv, row["proof_mode"] == "enabled")
                    self.assertTrue(Path(argv[-1]).is_file())
                else:
                    self.assertEqual(argv[1:4], ["selected-adapter", "--attestation-root",
                                                 "/tmp/attestation-v9"])
                    self.assertEqual(argv[-2], "--output")
                    self.assertEqual(argv[-1],
                                     f'/tmp/campaign/results/{row["run_id"]}/sidecar')
            inventory["rows"][-1]["cli_binary_sha256"] = "f" * 64
            with self.assertRaisesRegex(RuntimeError, "attested cli build differs"):
                campaign.build_requests(self.packet, self.selection, inventory, builds,
                                        Path("/tmp/attestation-v9"), Path("/tmp/campaign"),
                                        Path("/usr/bin/python3"))
            inventory["rows"][-1]["cli_binary_sha256"] = campaign.digest(
                Path(builds["cli-in"]["binary"]))
            inventory["manifest_sha256"] = "f" * 64
            with self.assertRaisesRegex(RuntimeError, "trace manifest is incomplete"):
                campaign.build_requests(self.packet, self.selection, inventory, builds,
                                        Path("/tmp/attestation-v9"), Path("/tmp/campaign"),
                                        Path("/usr/bin/python3"))

    def test_fixed_numeric_pin_rejects_self_consistent_weaker_packet(self):
        self.assertEqual(campaign.digest(campaign.NUMERIC_PATH), campaign.NUMERIC_SHA256)
        with tempfile.TemporaryDirectory() as directory:
            weak = copy.deepcopy(self.packet)
            weak["numerical_exits"]["compiled_out_cli_each_repetition"][
                "selected_68_par2_wall_seconds_at_most"] *= 2
            weak_path = Path(directory) / "numerical.json"
            weak_path.write_text(json.dumps(weak))
            with self.assertRaisesRegex(RuntimeError, "independently reviewed fixed pin"):
                campaign.freeze(weak_path, campaign.digest(weak_path), Path(directory),
                                Path(directory) / "archive", Path(directory) / "builds.json")

    def test_release_build_packet_cannot_omit_a_loaded_library(self):
        binary = Path(sys.executable).resolve(strict=True)
        readelf = campaign.runtime_elf_closure.readelf_tool()
        closure = campaign.runtime_elf_closure.inspect(binary, {"LC_ALL": "C"}, readelf)
        builds = {key: {"binary": str(binary), "receipt": "/tmp/unused-receipt.json",
                        "receipt_sha256": "0" * 64,
                        "runtime_elf_closure": copy.deepcopy(closure)}
                  for key in campaign.BUILD_KEYS}
        with patch.object(campaign.candidate_supplemental, "_build",
                          return_value=(None, None, {"binary": {
                              "sha256": campaign.digest(binary)}})):
            campaign.verify_builds(builds, readelf)
            builds["cli-in"]["runtime_elf_closure"].pop()
            with self.assertRaisesRegex(ValueError, "binary-derived startup dependencies"):
                campaign.verify_builds(builds, readelf)

    def test_wrong_answer_is_scored_without_throwing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            row = {"run_id": "wrong", "case_id": "checkpoint-001", "interface": "cli",
                   "source_invalid_no_launch": False}
            job = root / "results/wrong"
            job.mkdir(parents=True)
            (job / "result.json").write_text(json.dumps({"outcome": {
                "accounting_valid": True, "tool_output_header_valid": True,
                "execution_status": "completed", "logical_result": "sat",
                "metrics": {key: {"available": True, "value": value}
                            for key, value in (("wall", 0.2), ("cpu", 0.1),
                                               ("peak_memory", 100))}}}))
            result = campaign.classified({"archive_root": str(root),
                                          "expected_statuses": {"checkpoint-001": "unsat"}}, row)
            self.assertTrue(result["wrong_answer"])
            self.assertFalse(result["solved"])
            self.assertEqual(result["par2_wall_seconds"], 40)
            self.assertEqual(result["metrics"]["wall"], 0.2)

    def test_completed_native_unknown_requires_independent_audit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            row = {"run_id": "native-unknown", "case_id": "checkpoint-001",
                   "interface": "native", "source_invalid_no_launch": False}
            job = root / "results/native-unknown"
            job.mkdir(parents=True)
            (job / "result.json").write_text(json.dumps({"outcome": {
                "accounting_valid": True, "tool_output_header_valid": True,
                "execution_status": "completed", "logical_result": "unknown",
                "metrics": {key: {"available": True, "value": value}
                            for key, value in (("wall", 0.2), ("cpu", 0.1),
                                               ("peak_memory", 100))}}}))
            manifest = {"archive_root": str(root),
                        "expected_statuses": {"checkpoint-001": "unsat"}}
            with patch.object(campaign, "_native_audit", return_value={
                    "logical_result": "unknown"}) as audit:
                result = campaign.classified(manifest, row)
                audit.assert_called_once_with(job)
            self.assertEqual(result["execution_status"], "completed")
            self.assertEqual(result["logical_result"], "unknown")
            self.assertFalse(result["solved"])
            self.assertFalse(result["wrong_answer"])
            self.assertEqual(result["metrics"]["wall"], 0.2)
            self.assertEqual(result["par2_wall_seconds"], 40)
            with patch.object(campaign, "_native_audit", return_value={
                    "logical_result": "sat"}):
                with self.assertRaisesRegex(RuntimeError, "disagrees"):
                    campaign.classified(manifest, row)
            with patch.object(campaign, "_native_audit", side_effect=RuntimeError("invalid sidecar")):
                with self.assertRaisesRegex(RuntimeError, "invalid sidecar"):
                    campaign.classified(manifest, row)

    def test_host_preflight_uses_reference_envelope_before_reservation(self):
        packet = {"runtime_pins": {"runexec_version": "test-version"}}
        with (patch.object(campaign.reference_job, "verify_runtime_pins") as verify,
              patch.object(campaign.shutil, "which", return_value="/usr/bin/runexec"),
              patch.object(campaign.run, "cgroup_preflight", return_value={"ok": True}) as cgroup,
              patch.object(campaign.subprocess, "run") as process,
              patch.object(campaign.os, "getloadavg", return_value=(0.1, 0.2, 0.3)),
              patch.object(campaign.os, "sched_getaffinity", return_value={0, 1, 2, 3})):
            process.return_value.stdout = "test-version\n"
            result = campaign.host_preflight(packet)
            verify.assert_called_once_with(packet)
            self.assertEqual(cgroup.call_args.args[0], [0, 1, 2, 3])
            self.assertEqual(result["host"], {"ok": True})
            self.assertEqual(result["runexec_version"], "test-version")

    def test_post_pin_budget_recheck_makes_no_reservation(self):
        for source_invalid in (False, True):
            with self.subTest(source_invalid=source_invalid), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                manifest, row = self.small_job(root, source_invalid=source_invalid)
                numeric = {"candidate_schedule": {"whole_campaign_cpu_budget_seconds": 72000}}
                selection = {"reference_job": {}}
                clocks = [50, 61, 62] if source_invalid else [50, 55, 61, 62]
                with (patch.object(campaign, "prepared", return_value=(manifest, numeric, selection)),
                      patch.object(campaign.reference_job, "packet_and_selection",
                                   return_value=({}, selection)),
                      patch.object(campaign, "host_preflight", return_value={}),
                      patch.object(campaign, "_job_budget", return_value=(100, 0)),
                      patch.object(campaign, "verify_launch"),
                      patch.object(campaign.time, "monotonic", side_effect=clocks),
                      patch.object(campaign.reference_job, "execute_one") as launch):
                    report = campaign.execute_job(root / "manifest.json", "0" * 64, 1)
                    launch.assert_not_called()
                self.assertEqual(report["reason"], "budget_exhausted_before_reservation")
                self.assertEqual(report["finished"], [])
                self.assertEqual(report["unstarted"], [row["run_id"]])
                self.assertFalse((root / "results/attempts.jsonl").exists())
                self.assertFalse(Path(row["request"]["cwd"]).exists())

    def test_existing_job_summary_forbids_automatic_continuation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "results").mkdir()
            summary = root / "results/job-1-summary.json"
            summary.write_text("original stopped summary\n")
            manifest, _ = self.small_job(root)
            with (patch.object(campaign, "prepared", return_value=(manifest, {}, {})),
                  patch.object(campaign.reference_job, "packet_and_selection",
                               return_value=({}, {})),
                  patch.object(campaign, "host_preflight", return_value={}),
                  patch.object(campaign.reference_job, "execute_one") as launch):
                with self.assertRaisesRegex(RuntimeError, "continuation is not frozen"):
                    campaign.execute_job(root / "manifest.json", "0" * 64, 1)
                launch.assert_not_called()
            self.assertEqual(summary.read_text(), "original stopped summary\n")
            self.assertFalse((root / "results/attempts.jsonl").exists())

    def test_no_launch_terminal_and_spent_unfinished_reservation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "results/source-invalid").mkdir(parents=True)
            first = {"run_id": "checkpoint-061-r1-native-enabled", "ordinal": 1,
                     "case_id": "checkpoint-061", "interface": "native",
                     "source_invalid_no_launch": True, "original_sha256": "a" * 64,
                     "attestation_row_sha256": "b" * 64,
                     "request": {"cwd": str(root / "runs" / "first")}}
            second = {"run_id": "checkpoint-001-r1-cli-compiled-out", "ordinal": 2,
                      "case_id": "checkpoint-001", "interface": "cli",
                      "source_invalid_no_launch": False, "original_sha256": "c" * 64,
                      "attestation_row_sha256": "d" * 64,
                      "request": {"cwd": str(root / "runs" / "second")}}
            manifest = {"archive_root": str(root), "requests": [first, second]}
            campaign.source_invalid_terminal(manifest, first)
            partition = campaign.ledger_partition(manifest)
            self.assertEqual(partition["finished"], [first["run_id"]])
            self.assertEqual(partition["unstarted"], [second["run_id"]])
            self.assertFalse((root / "results" / first["run_id"]).exists())
            self.assertIsNone(campaign.classified(manifest, first)["metrics"])
            with self.assertRaisesRegex(RuntimeError, "already spent"):
                campaign.source_invalid_terminal(manifest, first)
            campaign.reference_job.append_fsync(root / "results/attempts.jsonl", {
                "state": "reserved", "run_id": second["run_id"], "ordinal": 2})
            partition = campaign.ledger_partition(manifest)
            self.assertEqual(partition["reserved_unfinished"], [second["run_id"]])
            with self.assertRaisesRegex(RuntimeError, "duplicate, out of order"):
                campaign.reference_job.append_fsync(root / "results/attempts.jsonl", {
                    "state": "reserved", "run_id": second["run_id"], "ordinal": 2})
                campaign.ledger_partition(manifest)

    def test_unreserved_output_and_changed_terminal_record_block_audit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "results/source-invalid").mkdir(parents=True)
            row = {"run_id": "checkpoint-061-r1-native-enabled", "ordinal": 1,
                   "case_id": "checkpoint-061", "interface": "native",
                   "source_invalid_no_launch": True, "original_sha256": "a" * 64,
                   "attestation_row_sha256": "b" * 64,
                   "request": {"cwd": str(root / "runs" / "first")}}
            manifest = {"archive_root": str(root), "requests": [row]}
            (root / "runs/first").mkdir(parents=True)
            with self.assertRaisesRegex(RuntimeError, "unreserved selected identity"):
                campaign.ledger_partition(manifest)
            (root / "runs/first").rmdir()
            campaign.source_invalid_terminal(manifest, row)
            record = root / "results/source-invalid" / f'{row["run_id"]}.json'
            record.write_text("{}")
            with self.assertRaisesRegex(RuntimeError, "source-invalid terminal record"):
                campaign.ledger_partition(manifest)


if __name__ == "__main__":
    unittest.main()
