import copy
import hashlib
import json
import locations
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import proof_adjudication as gate
import proof_execution as previous
import proof_scratch_limit as scratch
import proof_selected_execution as selected


class SelectedProofExecutionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="selected-proof-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.anchors = (gate.digest(selected.__file__), gate.digest(gate.PACKET),
                        gate.digest(selected.SYNTHETIC_PACKET), selected.source_closure())
        self.synthetic_before = self.synthetic_artifacts()

    def synthetic_artifacts(self):
        root = selected.SYNTHETIC_ROOT
        report = previous.report_path(root)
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

    def unused_packet(self, packet, name):
        packet = copy.deepcopy(packet)
        root = self.root / name
        packet["job_root"] = str(root)
        packet["cwd"] = str(root / "work")
        packet["proof_path"] = str(root / "checked-proof.cpc")
        packet["producer_argv"][-1] = str(root / "original.smt2")
        packet["checker_argv"][-1] = packet["proof_path"]
        return packet, root

    def test_frozen_selected_packet_and_new_synthetic_share_trust_policy(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        original, closure, original_sha = selected._exact_packet("selected", *self.anchors)
        tiny, tiny_closure, tiny_sha = selected._exact_packet("synthetic", *self.anchors)
        self.assertEqual(original_sha, self.anchors[1])
        self.assertEqual(tiny_sha, self.anchors[2])
        self.assertEqual(tiny, selected._synthetic_template(original))
        self.assertEqual(closure, tiny_closure)
        self.assertEqual(tiny["producer"], original["producer"])
        self.assertEqual(tiny["dependencies"], original["dependencies"])
        self.assertEqual(len(tiny["dependencies"]), 10)
        self.assertEqual(len(tiny["signature"]["files"]), 51)
        self.assertEqual(tiny["original"], selected.SYNTHETIC_SOURCE)
        self.assert_synthetic_artifacts_unchanged()

    def test_external_source_and_both_packet_hashes_are_required(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        for position in range(4):
            with self.subTest(position=position):
                anchors = list(self.anchors)
                if position == 3:
                    anchors[position] = {**anchors[position],
                        str(Path(selected.__file__)): "0" * 64}
                else:
                    anchors[position] = "0" * 64
                with self.assertRaises(ValueError):
                    selected._exact_packet("synthetic", *anchors)
        with self.assertRaisesRegex(ValueError, "unapproved proof job kind"):
            selected._exact_packet("spent-v1", *self.anchors)
        self.assert_synthetic_artifacts_unchanged()

    def test_self_declared_reviewed_tampered_synthetic_is_refused(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        baseline = locations.resolve_paths(json.loads(selected.SYNTHETIC_PACKET.read_text()))
        mutations = (
            ("source", lambda packet: packet["original"].update(sha256="0" * 64)),
            ("producer", lambda packet: packet["producer"].update(path="/tmp/fake-cvc5")),
            ("dependency", lambda packet: packet["dependencies"][0].update(sha256="0" * 64)),
            ("signature", lambda packet: packet["signature"].update(files=[])),
            ("env", lambda packet: packet["env"].update(LD_PRELOAD="/tmp/evil.so")),
            ("limits", lambda packet: packet["limits"].update(wall_seconds_each=1201)),
            ("argv", lambda packet: packet["producer_argv"].append("--no-proof")),
            ("identity", lambda packet: packet.update(identity="checkpoint-028-cpc-ethos-synthetic-v1")),
            ("root", lambda packet: packet.update(job_root="/tmp/other")),
            ("checker", lambda packet: packet["checker_argv"].append("--reference=/tmp/other")),
        )
        for name, mutate in mutations:
            with self.subTest(name=name):
                packet = copy.deepcopy(baseline)
                mutate(packet)
                candidate = self.root / f"{name}.json"
                candidate.write_text(json.dumps(packet))
                anchors = list(self.anchors)
                anchors[2] = gate.digest(candidate)
                with patch.object(selected, "SYNTHETIC_PACKET", candidate):
                    with self.assertRaises(ValueError):
                        selected._exact_packet("synthetic", *anchors)
        self.assert_synthetic_artifacts_unchanged()

    def test_selected_binary_and_ten_dependencies_are_pinned_in_stage_request(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, _ = selected._exact_packet("synthetic", *self.anchors)
        packet, root = self.unused_packet(packet, "producer-job")
        local = root / "original.smt2"
        argv = selected._stage_argv(packet, closure, "producer", root, local)
        request = scratch.parse_stage_argv(argv)
        self.assertEqual(request.tool_argv, packet["producer_argv"])
        self.assertEqual(len(request.inputs), 12)
        self.assertEqual(request.inputs[0].source, local)
        for index, item in enumerate(request.inputs[1:]):
            pin = [packet["producer"], *packet["dependencies"]][index]
            self.assertEqual(str(item.source), pin["path"])
            self.assertEqual(item.destination,
                             Path(f"/tmp/selected-cvc5-pin-{index:02d}"))
            self.assertEqual((item.size, item.sha256),
                             (pin["bytes"], pin["sha256"]))
        self.assertEqual(request.scratch_bytes, previous.SCRATCH_BYTES)
        self.assertFalse(root.exists())
        self.assert_synthetic_artifacts_unchanged()

    def test_both_packet_preflights_are_no_launch_and_check_historical_rows(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        with (patch.object(selected.supervision, "preflight", return_value={}) as probe,
              patch.object(selected.supervision, "reserve") as reserve):
            for kind in ("synthetic", "selected"):
                with self.subTest(kind=kind):
                    exact, closure, packet_sha = selected._exact_packet(kind, *self.anchors)
                    packet, root = self.unused_packet(exact, f"unused-{kind}")
                    host = selected._host_identities(exact)
                    with (patch.object(selected, "_reverify",
                                       return_value=(packet, closure, packet_sha, host)),
                          patch.object(gate, "check_unused_job_root", return_value=root)):
                        planned = selected.preflight(kind, self.anchors)
                    self.assertEqual(planned["packet"]["original"]["sha256"],
                        selected.SYNTHETIC_SOURCE["sha256"] if kind == "synthetic"
                        else gate.EXPECTED_SOURCE_SHA256)
                    self.assertEqual(len(planned["host_identities"]), 11)
                    self.assertEqual(planned["historical_reference"]["request_count"], 272)
                    self.assertFalse(planned["job_root"].exists())
            self.assertEqual(probe.call_count, 2)
            reserve.assert_not_called()
        self.assert_synthetic_artifacts_unchanged()

    def test_request_audit_rejects_forged_tool_argv(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        packet, closure, _ = selected._exact_packet("synthetic", *self.anchors)
        packet, root = self.unused_packet(packet, "audit-request-job")
        local = root / "original.smt2"
        argv = selected._stage_argv(packet, closure, "producer", root, local)
        record = {"argv": argv, "env": packet["env"], "cwd": packet["cwd"],
                  "output_cap": packet["limits"]["raw_and_proof_bytes"],
                  "local_original": str(local), "proof_path": None}
        with patch.object(scratch, "parse_stage_argv", wraps=scratch.parse_stage_argv):
            selected._stage_matches(packet, closure, root, local, "producer", record)
        forged = copy.deepcopy(record)
        forged["argv"] = argv + ["--trust"]
        with self.assertRaises(ValueError):
            selected._stage_matches(packet, closure, root, local, "producer", forged)
        self.assert_synthetic_artifacts_unchanged()

    def test_selected_dispatch_requires_independently_checked_fresh_synthetic(self):
        missing = locations.missing_inputs(
            '${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1',
            '${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion',
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        missing = self.root / "missing.audit.json"
        with (patch.object(previous, "report_path", return_value=missing),
              patch.object(selected, "preflight") as preflight,
              patch.object(selected.supervision, "reserve") as reserve):
            with self.assertRaisesRegex(ValueError, "missing independently reviewed"):
                selected.execute("selected", self.anchors)
            with self.assertRaisesRegex(ValueError, "report is absent"):
                selected.execute("selected", self.anchors, "0" * 64)
            preflight.assert_not_called()
            reserve.assert_not_called()

        audit_without_prerequisite = selected.audit("selected", self.anchors)
        self.assertEqual(audit_without_prerequisite["state"], "negative")
        self.assertIn("synthetic_prerequisite", audit_without_prerequisite["reason"])
        self.assertNotIn("operational_status", audit_without_prerequisite)

        forged = self.root / "forged.audit.json"
        forged.write_text('{"state":"checked-certificate"}\n')
        forged_sha = hashlib.sha256(forged.read_bytes()).hexdigest()
        with (patch.object(selected.previous, "report_path", return_value=forged),
              patch.object(selected, "preflight") as preflight,
              patch.object(selected.supervision, "reserve") as reserve):
            with self.assertRaisesRegex(ValueError, "differs from reviewed bytes"):
                selected.execute("selected", self.anchors, "0" * 64)
            with self.assertRaisesRegex(ValueError, "not independently checked"):
                selected.execute("selected", self.anchors, forged_sha)
            audit_forged = selected.audit("selected", self.anchors, forged_sha)
            self.assertEqual(audit_forged["state"], "negative")
            self.assertNotIn("operational_status", audit_forged)
            preflight.assert_not_called()
            reserve.assert_not_called()
        self.assert_synthetic_artifacts_unchanged()

    def test_retained_selected_binary_certificate_is_read_only_if_present(self):
        missing = locations.missing_inputs(
            selected.SYNTHETIC_ROOT,
            "${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1",
            "${AXIOM_SMT_STATE}/toolchains/checkpoint-conversion",
            executables=(('ethos', 'AXIOM_BENCH_ETHOS'),),
        )
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        report_path = previous.report_path(selected.SYNTHETIC_ROOT)
        with self.assertRaisesRegex(ValueError, "identity already used"):
            selected.preflight("synthetic", self.anchors)
        retained = locations.resolve_paths(json.loads(report_path.read_text()))
        observed = selected.audit("synthetic", self.anchors)
        self.assertEqual(observed["state"], "checked-certificate")
        self.assertEqual(observed["identity"], selected.SYNTHETIC_IDENTITY)
        self.assertGreater(observed["proof"]["proof_steps"], 0)
        self.assertEqual(observed["checker_stdout_sha256"],
                         hashlib.sha256(b"correct\n").hexdigest())
        self.assertEqual(retained, {**observed, "audit_report": str(report_path)})
        self.assert_synthetic_artifacts_unchanged()


if __name__ == "__main__":
    unittest.main()
