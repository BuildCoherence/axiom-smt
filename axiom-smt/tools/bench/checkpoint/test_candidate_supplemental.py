import copy
import base64
import gzip
import json
import os
from pathlib import Path
import locations
import shlex
import shutil
import subprocess
import tempfile
import unittest
from types import SimpleNamespace
from unittest import mock

import candidate_supplemental as candidate
import reference_supplemental as reference
import paired_preflight as paired
import lost_source


class CandidateReceiptTests(unittest.TestCase):
    def test_build_binds_certify_out_for_both_interfaces_and_proof_features(self):
        for interface in ("cli", "native"):
            for proofs in ("out", "in"):
                key = f"{interface}-{proofs}"
                packet = {"builds": {key: {"binary": f"/tmp/{key}",
                                          "receipt": f"/tmp/{key}.json",
                                          "receipt_sha256": "a" * 64}}}
                def source_digest(path):
                    return candidate.REVIEWED_STATUS_SOURCES[path.relative_to(candidate.REPO).as_posix()]

                for certify in ("out", "in"):
                    record = {"schema": candidate.build_receipt.SCHEMA,
                              "interface": interface, "proofs": proofs, "certify": certify,
                              "source": [{"path": path, "sha256": digest}
                                         for path, digest in candidate.REVIEWED_STATUS_SOURCES.items()]}
                    with self.subTest(interface=interface, proofs=proofs, certify=certify), \
                            mock.patch.object(candidate.build_receipt, "verify", return_value=record), \
                            mock.patch.object(reference, "digest", side_effect=source_digest):
                        if certify == "out":
                            self.assertEqual(candidate._build(packet, interface, proofs, "a" * 64)[2], record)
                        else:
                            with self.assertRaisesRegex(ValueError, "certify mode"):
                                candidate._build(packet, interface, proofs, "a" * 64)


class CandidateSupplementalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.selection = locations.resolve_paths(json.loads((candidate.HERE / "selection.json").read_text()))
        cls.reference_root = Path(cls.selection["reference_job"]["root"])

    @property
    def reference_report(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        if not hasattr(self, "_reference_report"):
            self.enterContext(lost_source.recorded_input())
            self._reference_report = reference.reference_report()
        return self._reference_report

    def test_spent_reference_children_obey_identical_outer_predicate(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        adapter = reference._archived_launcher(self.selection)[1]
        self.enterContext(mock.patch.object(candidate, "BENCH", Path(adapter).parent))
        for ordinal in reference.GAP_ORDINALS:
            with self.subTest(ordinal=ordinal):
                row = self.selection["reference_job"]["requests"][ordinal - 1]
                archive = self.reference_root / reference.archive_for(ordinal)
                job = archive / row["request"]["run_id"]
                packet = {"archive_root": str(archive),
                          "archive_manifest_sha256": reference.ARCHIVE_SHA256[archive.name],
                          "adapter_sha256": self.selection["reference_job"]["adapter_sha256"]}
                expected = self.reference_report["expected_statuses"][row["case_id"]]
                metrics, failure, _ = candidate._outer_child(
                    {**row, "run_id": row["request"]["run_id"]}, packet, job, expected)
                measured = reference.supplemental_tool_measurement(
                    row, self.selection, self.reference_root, expected)
                self.assertEqual({key: value["value"] for key, value in metrics.items()},
                                 measured["metrics"])
                self.assertEqual(failure, measured["canonical_failure"])
                self.assertFalse(failure["valid_envelope"])
                with self.assertRaisesRegex(ValueError, "measured child answer"):
                    candidate._outer_child({**row, "run_id": row["request"]["run_id"]},
                                           packet, job, "sat" if expected == "unsat" else "unsat")

    def test_spent_reference_child_rejects_exit_metric_and_observer_tampering(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        adapter = reference._archived_launcher(self.selection)[1]
        self.enterContext(mock.patch.object(candidate, "BENCH", Path(adapter).parent))
        ordinal = reference.GAP_ORDINALS[0]
        row = self.selection["reference_job"]["requests"][ordinal - 1]
        archive = self.reference_root / reference.archive_for(ordinal)
        job = archive / row["request"]["run_id"]
        packet = {"archive_root": str(archive),
                  "archive_manifest_sha256": reference.ARCHIVE_SHA256[archive.name],
                  "adapter_sha256": self.selection["reference_job"]["adapter_sha256"]}
        expected = self.reference_report["expected_statuses"][row["case_id"]]
        original_bytes = Path.read_bytes
        runner = job / "runner.stdout"
        for old, new in ((b"returnvalue=0", b"returnvalue=1"),
                         (b"walltime=", b"wrongtime=")):
            with self.subTest(old=old):
                def read(path):
                    payload = original_bytes(path)
                    return payload.replace(old, new) if path == runner else payload
                with mock.patch.object(reference, "archive_manifest_sha256",
                                       return_value=packet["archive_manifest_sha256"]), \
                        mock.patch.object(Path, "read_bytes", read):
                    with self.assertRaises(ValueError):
                        candidate._outer_child({**row, "run_id": row["request"]["run_id"]},
                                               packet, job, expected)
        original_json = candidate._strict_json
        observation = job / "batch-observation.json"
        def changed(payload):
            value = original_json(payload)
            if payload == observation.read_bytes():
                value["valid_envelope"] = True
            return value
        with mock.patch.object(candidate, "_strict_json", side_effect=changed):
            with self.assertRaises(ValueError):
                candidate._outer_child({**row, "run_id": row["request"]["run_id"]},
                                       packet, job, expected)
        ledger = archive / "attempts.jsonl"
        def changed_ledger(path):
            payload = original_bytes(path)
            if path == ledger:
                payload += json.dumps({"run_id": row["request"]["run_id"],
                                       "ordinal": ordinal, "state": "finished"}).encode() + b"\n"
            return payload
        with mock.patch.object(reference, "archive_manifest_sha256",
                               return_value=packet["archive_manifest_sha256"]), \
                mock.patch.object(Path, "read_bytes", changed_ledger):
            with self.assertRaisesRegex(ValueError, "reservation ledger"):
                candidate._outer_child({**row, "run_id": row["request"]["run_id"]},
                                       packet, job, expected)

    def test_current_reviewed_source_closure_is_exact(self):
        for relative, digest in candidate.REVIEWED_STATUS_SOURCES.items():
            with self.subTest(relative=relative):
                self.assertEqual(reference.digest(candidate.REPO / relative), digest)
        record = {"interface": "cli", "proofs": "out", "certify": "out",
                  "source": [{"path": path, "sha256": digest}
                             for path, digest in candidate.REVIEWED_STATUS_SOURCES.items()]}
        packet = {"builds": {"cli-out": {"binary": "/tmp/cli-out",
                                         "receipt": "/tmp/cli-out.json",
                                         "receipt_sha256": "a" * 64}}}
        with mock.patch.object(candidate.build_receipt, "verify", return_value=record):
            candidate._build(packet, "cli", "out", "a" * 64)
            broken = copy.deepcopy(record)
            broken["source"][0]["sha256"] = "0" * 64
            with mock.patch.object(candidate.build_receipt, "verify", return_value=broken):
                with self.assertRaisesRegex(ValueError, "reviewed definitive-status"):
                    candidate._build(packet, "cli", "out", "a" * 64)

    def test_changed_reviewed_source_is_refused_even_with_reviewed_receipt(self):
        record = {"interface": "cli", "proofs": "out", "certify": "out",
                  "source": [{"path": path, "sha256": digest}
                             for path, digest in candidate.REVIEWED_STATUS_SOURCES.items()]}
        packet = {"builds": {"cli-out": {"binary": "/tmp/cli-out",
                                         "receipt": "/tmp/cli-out.json",
                                         "receipt_sha256": "a" * 64}}}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for relative in candidate.REVIEWED_STATUS_SOURCES:
                copied = root / relative
                copied.parent.mkdir(parents=True, exist_ok=True)
                copied.write_bytes((candidate.REPO / relative).read_bytes())
            with mock.patch.object(candidate, "REPO", root), \
                    mock.patch.object(candidate.build_receipt, "verify", return_value=record):
                candidate._build(packet, "cli", "out", "a" * 64)
                for relative in candidate.REVIEWED_STATUS_SOURCES:
                    with self.subTest(relative=relative):
                        path = root / relative
                        original = path.read_bytes()
                        path.write_bytes(original + b"\n")
                        try:
                            with self.assertRaisesRegex(ValueError, "reviewed definitive-status"):
                                candidate._build(packet, "cli", "out", "a" * 64)
                        finally:
                            path.write_bytes(original)

    def test_unmatched_mode_never_reaches_build_or_child(self):
        packet = {"attestation_root": "/tmp/attestation", "attestation_inventory_sha256": "a" * 64}
        row = {"case_id": "checkpoint-038", "mode": "enabled"}
        inventory = {"rows": [{"case_id": "checkpoint-038", "mode": "enabled",
                               "category": "unsupported"}]}
        with mock.patch.object(candidate.replay_pinned, "pinned_attestation",
                               return_value=(inventory, "a" * 64)), \
                mock.patch.object(candidate, "_build") as build:
            with self.assertRaisesRegex(ValueError, "lack matched"):
                candidate._attested(packet, row, self.selection)
            build.assert_not_called()

    def test_frozen_v4_preflight_is_historical_and_038_unsupported(self):
        root = locations.path("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-attestation-v4")
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-attestation-v4')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        historical_pin = "66a4ca2cc5a908ace28d89a6ff09424fef1f650f72e83cf064962ce1baefbe52"
        inventory_path = root / "inventory.json"
        self.assertEqual(reference.digest(inventory_path), historical_pin)
        inventory = candidate.replay_pinned.strict_json(inventory_path.read_bytes())
        self.assertEqual(inventory["counts"], {
            "matched": 186, "unsupported": 15, "malformed": 3,
            "stopped/no-snapshot": 0, "implementation-error": 0})
        self.assertEqual({row["category"] for row in inventory["rows"]
                          if row["case_id"] == "checkpoint-038"}, {"unsupported"})

    def test_native_final_sidecar_requires_every_child_gate(self):
        encode = lambda value: json.dumps(value, sort_keys=True).encode()
        job = Path("/tmp/synthetic-r1")
        row = {"run_id": "synthetic-r1", "case_id": "checkpoint-001"}
        membership = ("0::/user.slice/user-" + str(os.getuid()) +
                      ".slice/user@" + str(os.getuid()) +
                      ".service/benchexec.slice/benchexec_test.scope\n")
        scope = candidate.reference.run.scope_from_membership(membership)
        self.assertIsNotNone(scope)
        raw = {}
        raw["request.json"] = encode({"run_id": row["run_id"]})
        raw["tool.cgroup"] = encode({"pid": 100, "membership": membership})
        identity = {"schema": "axiom-smt-selected-adapter-identity-v1", "pid": 100,
                    "start_ticks": 3, "membership": membership,
                    "request_sha256": candidate.native_sidecar.sha(raw["request.json"]),
                    "marker_sha256": candidate.native_sidecar.sha(raw["tool.cgroup"])}
        raw["sidecar/adapter.identity.json"] = encode(identity)
        raw["sidecar/adapter.validation.json"] = encode({
            "schema": "axiom-smt-selected-adapter-validation-v1",
            "identity_sha256": candidate.native_sidecar.sha(raw["sidecar/adapter.identity.json"]),
            "pid": 100, "start_ticks": 3})
        affinity = {"schema": "axiom-smt-selected-affinity-v1", "scope": str(scope),
                    "adapter_pid": 100, "requested_cores": [0, 1, 2, 3],
                    "observed": 1, "descendant_observed": 1,
                    "samples": [{"tid": 101, "tgid": 101, "start_ticks": 4,
                                 "affinity": [0, 1, 2, 3]}],
                    "failure": None, "started_monotonic_ns": 1, "ended_monotonic_ns": 2}
        raw["sidecar/affinity.json"] = encode(affinity)
        sidecar_name = "sidecar/checkpoint-001.sidecar.json"
        raw[sidecar_name] = encode({"synthetic": True})
        raw["sidecar/producer.stdout"] = (encode({
            "schema": "axiom-smt-native-replay-ack-v1", "case_id": row["case_id"],
            "sidecar_sha256": candidate.native_sidecar.sha(raw[sidecar_name])}) + b"\n" +
            encode({"schema": "axiom-smt-native-replay-inventory-v1", "cases": 1,
                    "prepared": 1, "preflight_incomplete": 0}) + b"\n")
        raw["sidecar/producer.stderr"] = b""
        producer = raw["sidecar/producer.stdout"]
        raw["sidecar/producer.result.json"] = encode({
            "schema": "proof-output-limit/v1", "success": True,
            "failure_category": None, "child_returncode": 0, "child_signal": None,
            "interrupt_signal": None, "streams_complete": True,
            "cap_bytes": candidate.native_sidecar.PRODUCER_OUTPUT_CAP,
            "child_pid": 101,
            "retained_bytes": len(producer), "observed_bytes": len(producer),
            "stdout": {"bytes": len(producer), "sha256": candidate.native_sidecar.sha(producer)},
            "stderr": {"bytes": 0, "sha256": candidate.native_sidecar.sha(b"")}})
        def artifact(_job, name, _cap):
            return raw.get(name), {}
        with mock.patch.object(candidate.native_sidecar, "selected_artifact", side_effect=artifact), \
                mock.patch.object(candidate.native_sidecar, "validate_selected_sidecar",
                                  return_value="unsat") as validate:
            result = candidate._native_child(job, row, "unsat", object(), {}, {})
            self.assertEqual(result["sidecar_sha256"], candidate.native_sidecar.sha(raw[sidecar_name]))
            validate.assert_called_once()
            validate.return_value = "sat"
            with self.assertRaisesRegex(ValueError, "sidecar status"):
                candidate._native_child(job, row, "unsat", object(), {}, {})
            validate.return_value = "unsat"
            for name, changed in (("sidecar/adapter.validation.json", b"{}"),
                                  ("sidecar/affinity.json", b"{}"),
                                  ("sidecar/producer.result.json", b"{}"),
                                  (sidecar_name, None)):
                with self.subTest(name=name):
                    original = raw[name]
                    raw[name] = changed
                    with self.assertRaises(ValueError):
                        candidate._native_child(job, row, "unsat", object(), {}, {})
                    raw[name] = original
        with mock.patch.object(candidate.native_sidecar, "selected_artifact", side_effect=artifact):
            with self.assertRaises(ValueError):
                candidate._native_child(job, row, "unsat", object(), {}, {})

    def test_synthetic_cli_native_and_proof_mode_packet_gates(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        scenarios = (("compiled-out", "cli", "sat"),
                     ("compiled-in-disabled", "native", "unsat"),
                     ("enabled", "native", "unsat"),
                     ("enabled", "cli", "unsat"))
        with tempfile.TemporaryDirectory(prefix="candidate-supplemental-fixture-") as directory:
            root = Path(directory)
            for mode, interface, answer in scenarios:
                with self.subTest(mode=mode, interface=interface):
                    case = next(case for case in self.selection["cases"]
                                if self.reference_report["expected_statuses"].get(case["case_id"]) == answer)
                    original = self.reference_root / "payloads" / case["identity"]
                    run_id = f"synthetic-{mode}-{interface}"
                    job = root / run_id
                    job.mkdir()
                    for name in ("batch-observation.json", "request.json", "comparator-affinity.json",
                                 "tool.cgroup", "runner.stdout", "tool.output"):
                        (job / name).write_bytes(name.encode())
                    cli = Path("/tmp/synthetic-cli")
                    native = Path("/tmp/synthetic-native")
                    native_receipt = Path("/tmp/synthetic-native.json")
                    if interface == "cli":
                        argv = [str(cli), "--competition"]
                        if mode == "enabled":
                            argv.append("--proofs")
                        argv.append(str(original))
                    else:
                        argv = [str(candidate.BENCH / "native_sidecar.py"), "selected-adapter",
                                "--attestation-root", "/tmp/attestation", "--inputs",
                                str(self.reference_root / "payloads"), "--case", case["case_id"],
                                "--build-mode", mode, "--binary", str(native),
                                "--build-receipt", str(native_receipt), "--output", str(job / "sidecar")]
                    python_pin = locations.resolve_paths(json.loads(reference.driver.PACKET.read_text()))["runtime_pins"]["python"]
                    native_path = (self.selection["reference_job"]["requests"][0]["request"]
                                   ["env"]["PATH"] + ":" + str(Path(python_pin["path"]).parent))
                    row = {"run_id": run_id, "ordinal": 1, "case_id": case["case_id"],
                           "mode": mode, "interface": interface,
                           "request": {"run_id": run_id, "output_dir": str(root), "argv": argv,
                                       "env": {"TMPDIR": str(job), "LC_ALL": "C",
                                               "PATH": native_path if interface == "native" else
                                               self.selection["reference_job"]["requests"][0]
                                               ["request"]["env"]["PATH"]}, "cwd": str(job),
                                       "wall_seconds": 20, "cpu_seconds": 80,
                                       "memory_bytes": 30_000_000_000,
                                       "physical_cores": [0, 1, 2, 3],
                                       "supervisor_deadline_seconds": 30,
                                       "cleanup_seconds": 2}}
                    packet = {"schema": candidate.PACKET_SCHEMA,
                              "selection_sha256": reference.FROZEN_SELECTION_SHA256,
                              "attestation_root": "/tmp/attestation",
                              "attestation_inventory_sha256": "a" * 64,
                              "archive_root": str(root), "archive_manifest_sha256": "b" * 64,
                              "adapter_sha256": self.selection["reference_job"]["adapter_sha256"],
                              "input_custody_assumption": candidate.INPUT_CUSTODY_ASSUMPTION,
                              "builds": {}, "requests": [row]}
                    path = root / "packet.json"
                    path.write_text(json.dumps(packet))
                    pin = reference.digest(path)
                    fake_metrics = {key: {"value": value} for key, value in
                                    (("wall", 1.0), ("cpu", 0.5), ("peak_memory", 1024))}
                    with mock.patch.object(candidate, "_attested", return_value=(
                        SimpleArgs(native_receipt), {}, {"proof_mode": candidate.MODES[mode][1]}, cli, native)), \
                            mock.patch.object(candidate, "_outer_child", return_value=(
                                fake_metrics, {"ledger_state": "reserved_unfinished",
                                               "valid_envelope": False}, {})), \
                            mock.patch.object(reference, "reference_report",
                                              return_value=self.reference_report), \
                            mock.patch.object(candidate, "_native_child") as native_check:
                        measurement = candidate.candidate_supplemental_tool_measurement(
                            path, pin, run_id, answer)
                        self.assertEqual(measurement["kind"],
                                         "candidate_supplemental_tool_measurement")
                        self.assertEqual(measurement["mode"], mode)
                        self.assertEqual(measurement["answer"], answer)
                        self.assertEqual(native_check.call_count, int(interface == "native"))
                        with self.assertRaises(ValueError):
                            candidate.candidate_supplemental_tool_measurement(path, "0" * 64,
                                                                                run_id, answer)
                        with self.assertRaises(ValueError):
                            candidate.candidate_supplemental_tool_measurement(path, pin,
                                                                                run_id, "unknown")
                        packet["requests"][0]["request"]["argv"] = ["wrong"]
                        path.write_text(json.dumps(packet))
                        with self.assertRaisesRegex(ValueError, "absolute executable path"):
                            candidate.candidate_supplemental_tool_measurement(
                                path, reference.digest(path), run_id, answer)
                    for path_to_remove in job.iterdir():
                        path_to_remove.unlink()
                    job.rmdir()

    def _current_query_fixture(self, root: Path, case_id: str) -> tuple[Path, Path, dict]:
        builds = {}
        for interface in ("cli", "native"):
            name = f"{interface}-out"
            binary = root / "builds" / name
            receipt = binary.with_suffix(".json")
            record = candidate.build_receipt.produce(
                candidate.REPO, interface, "out", "out", binary, receipt)
            self.assertEqual(record["schema"], candidate.build_receipt.SCHEMA)
            builds[name] = {"binary": binary, "receipt": receipt,
                            "receipt_sha256": reference.digest(receipt),
                            "binary_sha256": record["binary"]["sha256"]}
        attestation = root / "attestation"
        mode = "compiled-out"
        mode_dir = attestation / mode
        case_dir = mode_dir / case_id
        case_dir.mkdir(parents=True)
        manifest = paired.strict_json(paired.MANIFEST.read_bytes())
        case = next(case for case in manifest["cases"] if case["case_id"] == case_id)
        inputs = self.reference_root / "payloads"
        original = candidate.replay_pinned.read_pin(
            inputs / case["identity"], case["original_bytes"], case["original_sha256"], "original")
        result, capture, errors, capture_artifacts = paired.capture_child(
            [str(builds["cli-out"]["binary"]), "--capture-cli", str(inputs / case["identity"])],
            case_dir / "capture", attestation)
        self.assertTrue(result["success"])
        self.assertEqual(errors, b"")
        self.assertEqual(paired.sha(capture), case["capture_sha256"])
        events, queries, state = paired.capture_rows(capture, original)
        self.assertEqual(state, "complete")
        packed = candidate.replay_pinned.read_pin(
            paired.MANIFEST.parent / case["trace_file"], case["packed_bytes"],
            case["packed_sha256"], "trace")
        plain = gzip.decompress(packed)
        trace, checks = paired.trace_rows(plain)
        self.assertEqual(checks, 1)
        paired.compare_source(original, events, trace)
        bundle = paired.make_bundle(case, manifest, mode, capture, capture, builds)
        bundle_path = case_dir / "bundle.json"
        bundle_hash = candidate.replay_pinned.write_record(bundle_path, bundle)
        sidecar, sidecar_hash, prepare_artifacts = paired.prepare_case(
            SimpleNamespace(inputs=inputs, output=attestation), case, mode, mode_dir,
            case_dir, bundle_path, builds, case_dir / "capture/stdout.raw", None)
        prepared = paired.native_prepared(sidecar, case, manifest, mode, bundle, plain)
        paired.compare_queries(original, queries, trace, prepared)
        rows = [{"case_id": selected["case_id"], "mode": selected_mode,
                 "category": "unsupported"}
                for selected in self.selection["cases"] for selected_mode in candidate.MODES]
        matched = next(row for row in rows if row["case_id"] == case_id and row["mode"] == mode)
        matched.update(category="matched", identity=case["identity"],
                       original_sha256=case["original_sha256"], trace_sha256=case["trace_sha256"],
                       capture_sha256=paired.sha(capture),
                       capture_file=capture_artifacts["stdout"]["path"],
                       capture_artifacts=capture_artifacts, bundle_sha256=bundle_hash,
                       bundle_file=bundle_path.relative_to(attestation).as_posix(),
                       sidecar_sha256=sidecar_hash,
                       sidecar_file=f"{mode}/native/{case_id}.sidecar.json",
                       prepare_artifacts=prepare_artifacts, prepared=prepared,
                       **{field: bundle[field] for field in (
                           "native_binary_sha256", "native_build_receipt_sha256",
                           "cli_binary_sha256", "cli_build_receipt_sha256")})
        inventory_hash = candidate.replay_pinned.write_record(attestation / "inventory.json", {
            "schema": candidate.replay_pinned.ATTESTATION_SCHEMA, "complete": True,
            "selection_sha256": manifest["selection_sha256"],
            "manifest_sha256": paired.sha(paired.MANIFEST.read_bytes()),
            "counts": {"matched": 1, "unsupported": len(rows) - 1,
                       "stopped/no-snapshot": 0, "malformed": 0, "implementation-error": 0},
            "rows": rows})
        pin = root / "attestation-pin.json"
        candidate.replay_pinned.write_record(pin, {
            "schema": candidate.replay_pinned.ATTESTATION_PIN_SCHEMA,
            "inventory_sha256": inventory_hash})
        return attestation, pin, builds

    def test_selected_prepare_dev_shell_stderr_and_receipt_failure(self):
        missing = locations.missing_inputs("${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1")
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        shell_rpath = candidate.build_receipt.dev_shell_rpath()
        self.assertIsNotNone(shell_rpath)
        flags = os.environ["NIX_LDFLAGS"]
        self.assertIn(f"-rpath {shell_rpath}", flags)
        target = candidate.REPO / "axiom-smt/target"
        with tempfile.TemporaryDirectory(prefix="selected-prepare-environment-", dir=target) as directory:
            root = Path(directory)
            with mock.patch.dict(os.environ, {"TMPDIR": str(root)}):
                attestation, attestation_pin, builds = self._current_query_fixture(root, "checkpoint-003")
                case_dir = attestation / "compiled-out/checkpoint-003"
                self.assertEqual((case_dir / "prepare/stderr.raw").read_bytes(), b"")
                self.assertTrue(paired.strict_json(
                    (case_dir / "prepare/result.json").read_bytes())["success"])
                self.assertEqual(os.environ["NIX_LDFLAGS"], flags)
                self.assertEqual(candidate.native_sidecar.HERE, candidate.BENCH)
                with mock.patch.object(candidate.replay_pinned, "ATTESTATION_PIN", attestation_pin):
                    _, row, _, _ = candidate.native_sidecar.selected_contract(SimpleNamespace(
                        build_mode="compiled-out", attestation_root=attestation,
                        inputs=self.reference_root / "payloads", case="checkpoint-003",
                        binary=builds["native-out"]["binary"],
                        build_receipt=builds["native-out"]["receipt"]), verify_query=True)
                self.assertEqual(row["category"], "matched")
                receipt = builds["native-out"]["receipt"]
                receipt.write_bytes(receipt.read_bytes() + b"\n")
                manifest = paired.strict_json(paired.MANIFEST.read_bytes())
                case = next(row for row in manifest["cases"] if row["case_id"] == "checkpoint-003")
                failed_dir = attestation / "receipt-failure/checkpoint-003"
                failed_dir.mkdir(parents=True)
                with self.assertRaisesRegex(ValueError, "native selected preparation failed"):
                    paired.prepare_case(
                        SimpleNamespace(inputs=self.reference_root / "payloads", output=attestation),
                        case, "compiled-out", failed_dir.parent, failed_dir,
                        case_dir / "bundle.json", builds, case_dir / "capture/stdout.raw", None)
                self.assertIn(b"receipt SHA256 differs from external pin",
                              (failed_dir / "prepare/stderr.raw").read_bytes())
                self.assertFalse(paired.strict_json(
                    (failed_dir / "prepare/result.json").read_bytes())["success"])

    def test_integrated_current_query_and_synthetic_spent_native_child(self):
        """Exercise real query/build gates with an untimed synthetic spent child."""
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        source_row = self.selection["reference_job"]["requests"][5]
        case_id = source_row["case_id"]
        run_id = source_row["request"]["run_id"]
        answer = self.reference_report["expected_statuses"][case_id]
        old_job = self.reference_root / "results" / run_id
        encode = lambda value: (json.dumps(value, sort_keys=True) + "\n").encode()
        target = candidate.REPO / "axiom-smt/target"
        target.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="candidate-integrated-untimed-", dir=target) as directory:
            root = Path(directory)
            with mock.patch.dict(os.environ, {"TMPDIR": str(root)}):
                attestation, attestation_pin, builds = self._current_query_fixture(root, case_id)
            self.enterContext(mock.patch.object(candidate.replay_pinned, "ATTESTATION_PIN", attestation_pin))
            inventory, active_pin = candidate.replay_pinned.pinned_attestation(attestation)
            matched = next(item for item in inventory["rows"] if item["case_id"] == case_id
                           and item["mode"] == "compiled-out")
            self.assertEqual(matched["category"], "matched")
            archive = root / "archive"
            job = archive / run_id
            sidecar_dir = job / "sidecar"
            sidecar_dir.mkdir(parents=True)
            (archive / "requests").mkdir()
            for name in ("batch-observation.json", "request.json", "comparator-affinity.json",
                         "tool.cgroup", "runner.stdout", "tool.output"):
                shutil.copyfile(old_job / name, job / name)
            native = Path(builds["native-out"]["binary"])
            receipt = Path(builds["native-out"]["receipt"])
            argv = [str(candidate.BENCH / "native_sidecar.py"), "selected-adapter",
                    "--attestation-root", str(attestation), "--inputs",
                    str(self.reference_root / "payloads"), "--case", case_id,
                    "--build-mode", "compiled-out", "--binary", str(native),
                    "--build-receipt", str(receipt), "--output", str(sidecar_dir)]
            old_effective = locations.resolve_paths(json.loads((old_job / "request.json").read_text()))
            request = {**source_row["request"], "argv": argv, "cwd": str(job),
                       "output_dir": str(archive),
                       "env": {"LC_ALL": "C", "PATH": source_row["request"]["env"]["PATH"] +
                               ":" + str(Path(old_effective["argv"][0]).parent),
                               "TMPDIR": str(job)}}
            effective = {**request, "argv": [*old_effective["argv"][:2],
                                               str(job / "comparator-affinity.json"),
                                               old_effective["argv"][3], *argv]}
            (archive / "requests" / f"{run_id}.original.json").write_bytes(encode(request))
            (archive / "requests" / f"{run_id}.effective.json").write_bytes(encode(effective))
            (job / "request.json").write_bytes(encode(effective))
            observation = locations.resolve_paths(json.loads((job / "batch-observation.json").read_text()))
            observation["original_request"] = request
            observation["effective_request"] = effective
            observation["result_path"] = None
            (job / "batch-observation.json").write_bytes(encode(observation))
            affinity = locations.resolve_paths(json.loads((job / "comparator-affinity.json").read_text()))
            affinity["comparator_argv"] = argv
            (job / "comparator-affinity.json").write_bytes(encode(affinity))
            old_output = (old_job / "tool.output").read_bytes()
            body = old_output.split(candidate.reference.run.OUTPUT_SEPARATOR, 1)[1]
            python = old_effective["argv"][0]
            launch = [python, str(candidate.BENCH / "exec_solver.py"), str(job / "request.json")]
            (job / "tool.output").write_bytes(shlex.join(launch).encode() +
                                                candidate.reference.run.OUTPUT_SEPARATOR + body)
            ledger = (self.reference_root / "results" / "attempts.jsonl").read_bytes().splitlines()
            spent = next(line for line in ledger if json.loads(line)["run_id"] == run_id)
            (archive / "attempts.jsonl").write_bytes(spent + b"\n")
            marker = locations.resolve_paths(json.loads((job / "tool.cgroup").read_text()))
            pid = marker["pid"]
            identity = {"schema": "axiom-smt-selected-adapter-identity-v1", "pid": pid,
                        "start_ticks": 1, "membership": marker["membership"],
                        "request_sha256": candidate.native_sidecar.sha((job / "request.json").read_bytes()),
                        "marker_sha256": candidate.native_sidecar.sha((job / "tool.cgroup").read_bytes())}
            (sidecar_dir / "adapter.identity.json").write_bytes(encode(identity))
            (sidecar_dir / "adapter.validation.json").write_bytes(encode({
                "schema": "axiom-smt-selected-adapter-validation-v1",
                "identity_sha256": reference.digest(sidecar_dir / "adapter.identity.json"),
                "pid": pid, "start_ticks": 1}))
            (sidecar_dir / "affinity.json").write_bytes(encode({
                "schema": "axiom-smt-selected-affinity-v1", "scope": observation["owned_cgroup"],
                "adapter_pid": pid, "requested_cores": [0, 1, 2, 3], "observed": 1,
                "descendant_observed": 1,
                "samples": [{"tid": pid + 1, "tgid": pid + 1, "start_ticks": 2,
                             "affinity": [0, 1, 2, 3]}],
                "failure": None, "started_monotonic_ns": 1, "ended_monotonic_ns": 2}))
            prepared = candidate.replay_pinned.strict_json((attestation / matched["sidecar_file"]).read_bytes())
            status = "status\t0\t" + answer.capitalize()
            child_out = ("axiom-smt-native-replay\t1\n" + matched["prepared"][0] +
                         "\n" + status + "\nend\t1\n").encode()
            prepared.update(mode="solve", outcome="solved", statuses=[status],
                            client_source_sha256=candidate.replay_pinned.source_hash(),
                            child_stdout_b64=base64.b64encode(child_out).decode(),
                            child_stdout_bytes=len(child_out),
                            child_observed_bytes=len(child_out) + prepared["child_stderr_bytes"])
            for obsolete in set(prepared) - candidate.native_sidecar.FIELDS:
                del prepared[obsolete]
            sidecar = sidecar_dir / f"{case_id}.sidecar.json"
            sidecar.write_bytes(encode(prepared))
            producer = (encode({"schema": "axiom-smt-native-replay-ack-v1", "case_id": case_id,
                                "sidecar_sha256": reference.digest(sidecar)}) +
                        encode({"schema": "axiom-smt-native-replay-inventory-v1", "cases": 1,
                                "prepared": 1, "preflight_incomplete": 0}))
            (sidecar_dir / "producer.stdout").write_bytes(producer)
            (sidecar_dir / "producer.stderr").write_bytes(b"")
            (sidecar_dir / "producer.result.json").write_bytes(encode({
                "schema": "proof-output-limit/v1", "success": True,
                "failure_category": None, "interrupt_signal": None,
                "cap_bytes": candidate.native_sidecar.PRODUCER_OUTPUT_CAP,
                "observed_bytes": len(producer), "retained_bytes": len(producer),
                "streams_complete": True, "child_pid": pid + 1,
                "child_returncode": 0, "child_signal": None,
                "stdout": {"bytes": len(producer), "sha256": candidate.native_sidecar.sha(producer)},
                "stderr": {"bytes": 0, "sha256": candidate.native_sidecar.sha(b"")}}))
            builds_packet = {key: {field: str(builds[key][field])
                                   for field in ("binary", "receipt", "receipt_sha256")}
                             for key in ("native-out", "cli-out")}
            packet = {"schema": candidate.PACKET_SCHEMA,
                      "selection_sha256": reference.FROZEN_SELECTION_SHA256,
                      "attestation_root": str(attestation),
                      "attestation_inventory_sha256": active_pin,
                      "archive_root": str(archive),
                      "archive_manifest_sha256": reference.archive_manifest_sha256(archive),
                      "adapter_sha256": self.selection["reference_job"]["adapter_sha256"],
                      "input_custody_assumption": candidate.INPUT_CUSTODY_ASSUMPTION,
                      "builds": builds_packet,
                      "requests": [{"run_id": run_id, "ordinal": 6, "case_id": case_id,
                                    "mode": "compiled-out", "interface": "native",
                                    "request": request}]}
            packet_path = root / "packet.json"
            packet_path.write_bytes(encode(packet))
            with mock.patch.object(reference, "reference_report", return_value=self.reference_report):
                pin = reference.digest(packet_path)
                result = candidate.candidate_supplemental_tool_measurement(
                    packet_path, pin, run_id, answer)
                self.assertEqual(result["answer"], answer)
                self.assertEqual(result["canonical_failure"]["valid_envelope"], False)
                with self.assertRaisesRegex(ValueError, "independently validated reference"):
                    candidate.candidate_supplemental_tool_measurement(
                        packet_path, pin, run_id, "sat" if answer == "unsat" else "unsat")
                for changed in ({"LD_PRELOAD": "/tmp/inject.so"},
                                {"PYTHONPATH": "/tmp"},
                                {"PATH": "/tmp"}, {"LC_ALL": "C.UTF-8"}):
                    with self.subTest(environment=changed):
                        altered_request = copy.deepcopy(request)
                        altered_request["env"].update(changed)
                        altered_effective = copy.deepcopy(effective)
                        altered_effective["env"].update(changed)
                        altered_observation = copy.deepcopy(observation)
                        altered_observation["original_request"] = altered_request
                        altered_observation["effective_request"] = altered_effective
                        (archive / "requests" / f"{run_id}.original.json").write_bytes(
                            encode(altered_request))
                        (archive / "requests" / f"{run_id}.effective.json").write_bytes(
                            encode(altered_effective))
                        (job / "request.json").write_bytes(encode(altered_effective))
                        (job / "batch-observation.json").write_bytes(encode(altered_observation))
                        packet["requests"][0]["request"] = altered_request
                        packet["archive_manifest_sha256"] = reference.archive_manifest_sha256(archive)
                        packet_path.write_bytes(encode(packet))
                        with self.assertRaisesRegex(ValueError, "effective request or limits"):
                            candidate.candidate_supplemental_tool_measurement(
                                packet_path, reference.digest(packet_path), run_id, answer)

    def test_checkpoint_028_has_no_authoritative_solved_status(self):
        missing = locations.missing_inputs('${AXIOM_SMT_STATE}/jobs/qf-uf-checkpoint-reference-v1')
        if missing:
            self.skipTest("configured " + ", ".join(missing) + " inputs are absent")
        source_row = next(row for row in self.selection["reference_job"]["requests"]
                          if row["case_id"] == "checkpoint-028")
        run_id = source_row["request"]["run_id"]
        packet = {"schema": candidate.PACKET_SCHEMA,
                  "selection_sha256": reference.FROZEN_SELECTION_SHA256,
                  "attestation_root": "/tmp/none", "attestation_inventory_sha256": "a" * 64,
                  "archive_root": "/tmp/none", "archive_manifest_sha256": "b" * 64,
                  "adapter_sha256": self.selection["reference_job"]["adapter_sha256"],
                  "input_custody_assumption": candidate.INPUT_CUSTODY_ASSUMPTION,
                  "builds": {}, "requests": [{"run_id": run_id, "ordinal": source_row["ordinal"],
                                              "case_id": "checkpoint-028", "mode": "compiled-out",
                                              "interface": "cli", "request": source_row["request"]}]}
        with tempfile.TemporaryDirectory(prefix="candidate-unresolved-") as directory:
            path = Path(directory) / "packet.json"
            path.write_text(json.dumps(packet))
            with mock.patch.object(reference, "reference_report",
                                   return_value=self.reference_report), \
                 mock.patch.object(candidate, "_attested") as attested:
                with self.assertRaisesRegex(ValueError, "independently validated reference"):
                    candidate.candidate_supplemental_tool_measurement(
                        path, reference.digest(path), run_id, "sat")
                attested.assert_not_called()

    def test_native_shebang_dispatches_under_exact_runtime_environment(self):
        pin = locations.resolve_paths(json.loads(reference.driver.PACKET.read_text()))["runtime_pins"]["python"]
        reference.reference_job.verify_pin(pin)
        python3 = Path(pin["path"]).parent / "python3"
        self.assertEqual(python3.resolve(), Path(pin["path"]).resolve())
        frozen_path = self.selection["reference_job"]["requests"][0]["request"]["env"]["PATH"]
        with tempfile.TemporaryDirectory(prefix="axiom-native-dispatch-smoke-") as directory:
            env = {"LC_ALL": "C", "PATH": frozen_path + ":" + str(python3.parent),
                   "TMPDIR": directory}
            result = subprocess.run(
                [str(candidate.BENCH / "native_sidecar.py"), "selected-adapter", "--help"],
                env=env, cwd=directory, capture_output=True, text=True, timeout=10, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("--attestation-root", result.stdout)
            self.assertEqual(result.stderr, "")


class SimpleArgs:
    def __init__(self, build_receipt):
        self.build_receipt = build_receipt


if __name__ == "__main__":
    unittest.main()
