#!/usr/bin/env python3
"""Read-only validation of a spent candidate's measured child."""

import argparse
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import build_receipt
import reference_supplemental as reference
import score


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BENCH = HERE.parent

import sys
sys.path.insert(0, str(BENCH))
import native_sidecar
from native_consumer import replay_pinned


PACKET_SCHEMA = "axiom-smt-candidate-supplemental-packet-v1"
INPUT_CUSTODY_ASSUMPTION = "non-adversarial-no-concurrent-writer"
MODES = {
    "compiled-out": ("out", "disabled"),
    "compiled-in-disabled": ("in", "disabled"),
    "enabled": ("in", "enabled"),
}
HISTORICAL_REVIEWED_STATUS_SOURCES = {
    "axiom-smt/src/main.rs": "50479da10084d7d0064601123f359d328b1682cae4a9a4ec553cd925fceebd45",
    "axiom-smt/src/session.rs": "cac709d37837e99923d8e7b2274a2fc4780b842746a3ceb12eb9814bc31f9bc6",
    "axiom-smt/src/model_eval.rs": "e1d5fe8e6e69f0b994debe663a14d7c3abf1faf4edd3f0483181864c0572c0cb",
    "axiom-smt/src/proof_root.rs": "3086c58c11168b5d15c205a8be6e52e145f5eb8a6e58e5ec34a8d08e961736c2",
    "axiom-smt/tools/bench/native_consumer/src/replay.rs":
        "2eefa55926c54974f2223e6e6431e694c75eb9f0f1fcba1781154897b5987b77",
}

REVIEWED_STATUS_SOURCES = {
    "crates/axiom-smt/src/main.rs": "36b754404040ab407b26c836c755d714e2d648d42bffee7f2aac7a980aaed799",
    "crates/axiom-smt/src/session.rs": "d664d92a23976c8acf30f50721d2243088b342bd2aba631a6993ef40be75affe",
    "crates/axiom-smt/src/model_eval.rs": "748e661b4a4fe5cb0b18f4693e47d07820e88e7494aef6ae8ee97db4ff67b479",
    "crates/axiom-smt/src/proof_root.rs": "8352999db89254764fa6976f79dcfb4692b6a923ba009746bf1d260f5ccad655",
    "crates/native-consumer/src/replay.rs":
        "a2833e9487bc730ede5911d156ca8455a870f142120f67b1c62dbc8be384846c",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _strict_json(payload: bytes) -> dict:
    return reference.locations.resolve_paths(replay_pinned.strict_json(payload))


def _packet(path: Path, reviewed_sha256: str) -> dict:
    require(path.is_file() and not path.is_symlink() and
            reference.digest(path) == reviewed_sha256, "candidate packet differs from reviewed pin")
    packet = _strict_json(path.read_bytes())
    require(type(packet) is dict and set(packet) == {
        "schema", "selection_sha256", "attestation_root", "attestation_inventory_sha256", "archive_root",
        "archive_manifest_sha256", "adapter_sha256", "input_custody_assumption",
        "builds", "requests"},
        "candidate packet schema differs")
    adapter_sha256 = hashlib.sha256((BENCH / "run.py").read_bytes() +
                                    (BENCH / "exec_solver.py").read_bytes()).hexdigest()
    require(packet["schema"] == PACKET_SCHEMA and
            packet["selection_sha256"] == reference.FROZEN_SELECTION_SHA256 and
            packet["input_custody_assumption"] == INPUT_CUSTODY_ASSUMPTION and
            packet["adapter_sha256"] == adapter_sha256,
            "candidate packet identity differs")
    return packet


def _build(packet: dict, interface: str, proofs: str, expected_sha256: str) -> tuple[Path, Path, dict]:
    key = f"{interface}-{proofs}"
    item = packet["builds"][key]
    require(type(item) is dict and set(item) == {"binary", "receipt", "receipt_sha256"}
            and item["receipt_sha256"] == expected_sha256, "selected build packet differs")
    binary = Path(item["binary"])
    receipt = Path(item["receipt"])
    require(binary.is_absolute() and receipt.is_absolute(), "selected build paths must be absolute")
    record = build_receipt.verify(REPO, binary, receipt, expected_sha256)
    require(record["interface"] == interface and record["proofs"] == proofs
            and record["certify"] == "out",
            "selected binary, proof feature, or certify mode differs")
    indexed = {entry["path"]: entry["sha256"] for entry in record["source"]}
    require(len(indexed) == len(record["source"]) and all(
        indexed.get(path) == digest and reference.digest(REPO / path) == digest
        for path, digest in REVIEWED_STATUS_SOURCES.items()),
        "reviewed definitive-status or original-validation source differs")
    return binary, receipt, record


def _attested(packet: dict, row: dict, selection: dict) -> tuple[object, dict, dict, Path, Path]:
    mode = row["mode"]
    proofs, proof_mode = MODES[mode]
    root = Path(packet["attestation_root"])
    inventory, pin = replay_pinned.pinned_attestation(root)
    require(pin == packet["attestation_inventory_sha256"],
            "candidate selected attestation inventory differs")
    matched = [item for item in inventory["rows"] if item["case_id"] == row["case_id"]
               and item["mode"] == mode]
    require(len(matched) == 1 and matched[0]["category"] == "matched",
            "candidate case and mode lack matched query attestation")
    attested = matched[0]
    native, native_receipt, _ = _build(packet, "native", proofs,
                                       attested["native_build_receipt_sha256"])
    cli, _, _ = _build(packet, "cli", proofs, attested["cli_build_receipt_sha256"])
    args = SimpleNamespace(build_mode=mode, attestation_root=root,
                           inputs=Path(selection["reference_job"]["root"]) / "payloads",
                           binary=native, build_receipt=native_receipt, case=row["case_id"])
    replay_args, reviewed_row, bundle, inventory_sha256 = native_sidecar.selected_contract(
        args, verify_query=True)
    require(reviewed_row == attested and inventory_sha256 == pin and
            bundle["proof_mode"] == proof_mode, "candidate query review differs")
    return replay_args, reviewed_row, bundle, cli, native


def _native_child(job: Path, row: dict, answer: str, replay_args: object,
                  attested: dict, bundle: dict) -> dict:
    caps = {
        "request.json": native_sidecar.PRODUCER_OUTPUT_CAP,
        "tool.cgroup": native_sidecar.PRODUCER_OUTPUT_CAP,
        "sidecar/adapter.identity.json": native_sidecar.PRODUCER_OUTPUT_CAP,
        "sidecar/adapter.validation.json": native_sidecar.PRODUCER_OUTPUT_CAP,
        "sidecar/affinity.json": native_sidecar.MAX_AFFINITY_ARTIFACT_BYTES,
        "sidecar/producer.stdout": native_sidecar.PRODUCER_OUTPUT_CAP,
        "sidecar/producer.stderr": native_sidecar.PRODUCER_OUTPUT_CAP,
        "sidecar/producer.result.json": native_sidecar.PRODUCER_OUTPUT_CAP,
        f"sidecar/{row['case_id']}.sidecar.json": native_sidecar.MAX_SELECTED_SIDECAR_BYTES,
    }
    raw = {name: native_sidecar.selected_artifact(job, name, cap)[0]
           for name, cap in caps.items()}
    require(all(payload is not None for payload in raw.values()),
            "native final sidecar or child artifact absent")
    request = _strict_json(raw["request.json"])
    marker = _strict_json(raw["tool.cgroup"])
    identity = _strict_json(raw["sidecar/adapter.identity.json"])
    validation = _strict_json(raw["sidecar/adapter.validation.json"])
    require(type(request) is dict and type(marker) is dict and
            type(validation) is dict and type(identity) is dict and set(identity) == {
        "schema", "pid", "start_ticks", "membership", "request_sha256", "marker_sha256"}
        and identity["schema"] == "axiom-smt-selected-adapter-identity-v1"
        and type(identity["pid"]) is int and identity["pid"] > 0
        and type(identity["start_ticks"]) is int and identity["start_ticks"] > 0
        and marker == {"pid": identity["pid"], "membership": identity["membership"]}
        and identity["request_sha256"] == native_sidecar.sha(raw["request.json"])
        and identity["marker_sha256"] == native_sidecar.sha(raw["tool.cgroup"])
        and validation == {"schema": "axiom-smt-selected-adapter-validation-v1",
                           "identity_sha256": native_sidecar.sha(raw["sidecar/adapter.identity.json"]),
                           "pid": identity["pid"], "start_ticks": identity["start_ticks"]}
        and request["run_id"] == row["run_id"],
        "native adapter PID, request, or scope marker differs")
    scope = reference.run.scope_from_membership(identity["membership"])
    require(scope is not None, "native adapter lacks owned scope identity")
    affinity = _strict_json(raw["sidecar/affinity.json"])
    require(type(affinity) is dict, "native affinity record malformed")
    samples = affinity.get("samples")
    require(set(affinity) == {
        "schema", "scope", "adapter_pid", "requested_cores", "observed",
        "descendant_observed", "samples", "failure", "started_monotonic_ns",
        "ended_monotonic_ns"}
        and affinity["schema"] == "axiom-smt-selected-affinity-v1"
        and affinity["scope"] == str(scope) and affinity["adapter_pid"] == identity["pid"]
        and affinity["requested_cores"] == reference.EXPECTED_LIMITS["cores"]
        and affinity["failure"] is None
        and type(affinity["started_monotonic_ns"]) is int
        and type(affinity["ended_monotonic_ns"]) is int
        and 0 < affinity["started_monotonic_ns"] <= affinity["ended_monotonic_ns"]
        and type(samples) is list and 1 <= len(samples) <= native_sidecar.MAX_AFFINITY_SAMPLES
        and type(affinity["observed"]) is int and affinity["observed"] >= len(samples)
        and type(affinity["descendant_observed"]) is int and affinity["descendant_observed"] > 0
        and all(type(sample) is dict and set(sample) == {
            "tid", "tgid", "start_ticks", "affinity"}
            and all(type(sample[key]) is int and sample[key] > 0
                    for key in ("tid", "tgid", "start_ticks"))
            and sample["affinity"] == reference.EXPECTED_LIMITS["cores"]
            for sample in samples)
        and any(sample["tgid"] != identity["pid"] for sample in samples),
        "native owned descendant affinity differs")
    sidecar_bytes = raw[f"sidecar/{row['case_id']}.sidecar.json"]
    sidecar = _strict_json(sidecar_bytes)
    status = native_sidecar.validate_selected_sidecar(sidecar, replay_args, attested, bundle)
    require(status == answer, "native final sidecar status differs")
    producer = raw["sidecar/producer.stdout"]
    lines = producer.splitlines()
    require(len(lines) == 2 and _strict_json(lines[0]) == {
        "schema": "axiom-smt-native-replay-ack-v1", "case_id": row["case_id"],
        "sidecar_sha256": native_sidecar.sha(sidecar_bytes)}
        and _strict_json(lines[1]) == {"schema": "axiom-smt-native-replay-inventory-v1",
                                       "cases": 1, "prepared": 1, "preflight_incomplete": 0},
        "native producer acknowledgment differs")
    producer_marker = _strict_json(raw["sidecar/producer.result.json"])
    stderr = raw["sidecar/producer.stderr"]
    require(type(producer_marker) is dict and set(producer_marker) == {
            "schema", "success", "failure_category", "interrupt_signal", "cap_bytes",
            "observed_bytes", "retained_bytes", "streams_complete", "child_pid",
            "child_returncode", "child_signal", "stdout", "stderr"}
            and producer_marker["schema"] == "proof-output-limit/v1"
            and producer_marker["success"] is True
            and producer_marker["failure_category"] is None
            and type(producer_marker["child_pid"]) is int and
            producer_marker["child_pid"] > 0
            and producer_marker["child_returncode"] == 0
            and producer_marker["child_signal"] is None
            and producer_marker["interrupt_signal"] is None
            and producer_marker["streams_complete"] is True
            and producer_marker["cap_bytes"] == native_sidecar.PRODUCER_OUTPUT_CAP
            and producer_marker["retained_bytes"] == producer_marker["observed_bytes"]
            == len(producer) + len(stderr)
            and producer_marker["stdout"] == {"bytes": len(producer),
                                               "sha256": native_sidecar.sha(producer)}
            and producer_marker["stderr"] == {"bytes": len(stderr),
                                               "sha256": native_sidecar.sha(stderr)}
            and not stderr, "native producer child exit or transcript differs")
    return {"sidecar_sha256": native_sidecar.sha(sidecar_bytes),
            "producer_marker_sha256": native_sidecar.sha(raw["sidecar/producer.result.json"]),
            "adapter_identity_sha256": native_sidecar.sha(raw["sidecar/adapter.identity.json"]),
            "affinity_sha256": native_sidecar.sha(raw["sidecar/affinity.json"])}


def _outer_child(row: dict, packet: dict, job: Path, answer: str) -> tuple[dict, dict, dict]:
    request = row["request"]
    archive = Path(packet["archive_root"])
    require(job == archive / row["run_id"] and request["run_id"] == row["run_id"] and
            reference.archive_manifest_sha256(archive) == packet["archive_manifest_sha256"],
            "candidate archive or spent identity differs")
    ledger = [_strict_json(line) for line in (archive / "attempts.jsonl").read_bytes().splitlines()]
    records = [item for item in ledger if item.get("run_id") == row["run_id"] or
               item.get("ordinal") == row["ordinal"]]
    require(len(records) == 1 and records[0].get("run_id") == row["run_id"] and
            records[0].get("ordinal") == row["ordinal"] and
            records[0].get("state") == "reserved" and
            type(records[0].get("monotonic")) in (int, float) and
            records[0]["monotonic"] > 0,
            "candidate reservation ledger is not one spent identity")
    original = _strict_json((archive / "requests" / f"{row['run_id']}.original.json").read_bytes())
    retained_effective = _strict_json((archive / "requests" / f"{row['run_id']}.effective.json").read_bytes())
    observation = _strict_json((job / "batch-observation.json").read_bytes())
    saved = _strict_json((job / "request.json").read_bytes())
    affinity = _strict_json((job / "comparator-affinity.json").read_bytes())
    marker = _strict_json((job / "tool.cgroup").read_bytes())
    python_pin = _strict_json(reference.driver.PACKET.read_bytes())["runtime_pins"]["python"]
    reference.reference_job.verify_pin(python_pin)
    python = str(Path(python_pin["path"]).parent / "python3")
    require(Path(python).resolve() == Path(python_pin["path"]).resolve(),
            "archived Python launcher differs")
    effective = {**request, "output_dir": str(archive),
                 "argv": [python, selection_affinity_shim(packet),
                                    str(job / "comparator-affinity.json"), "0,1,2,3",
                                    *request["argv"]]}
    frozen = _strict_json((HERE / "selection.json").read_bytes())
    require(reference.digest(HERE / "selection.json") == reference.FROZEN_SELECTION_SHA256,
            "frozen environment selection differs")
    frozen_path = frozen["reference_job"]["requests"][0]["request"]["env"]["PATH"]
    # The native shebang needs the pinned Python3 directory; CLI keeps the frozen PATH.
    path = frozen_path + (":" + str(Path(python).parent) if row.get("interface") == "native" else "")
    expected_env = {"LC_ALL": "C", "PATH": path, "TMPDIR": request["cwd"]}
    require(original == request and retained_effective == effective and
            observation.get("original_request") == request and
            observation.get("effective_request") == effective and saved == effective and
            request["env"] == expected_env and
            request["wall_seconds"] == reference.EXPECTED_LIMITS["per_request_wall_seconds"] and
            request["cpu_seconds"] == reference.EXPECTED_LIMITS["per_request_cpu_seconds"] and
            request["memory_bytes"] == reference.EXPECTED_LIMITS["per_request_memory_bytes"] and
            request["physical_cores"] == reference.EXPECTED_LIMITS["cores"] and
            request["supervisor_deadline_seconds"] == 30 and request["cleanup_seconds"] == 2,
            "candidate effective request or limits differ")
    scope = observation.get("owned_cgroup")
    cleanup = observation.get("cleanup", {})
    state = cleanup.get("cgroup_after_cleanup", {})
    failure = observation.get("outer_interruption")
    require(observation.get("run_id") == row["run_id"] and
            observation.get("ordinal") == row["ordinal"] and
            observation.get("valid_envelope") is False and
            isinstance(failure, str) and failure.startswith(reference.ALLOWED_OBSERVER_FAILURES) and
            observation.get("result_path") in (None, str(job / "result.json")) and
            scope and observation.get("affinity_ok") is True and
            observation.get("affinity_samples") and all(
                sample.get("affinity") == reference.EXPECTED_LIMITS["cores"]
                for sample in observation["affinity_samples"]) and
            affinity.get("expected_affinity") == reference.EXPECTED_LIMITS["cores"] and
            affinity.get("observed_affinity") == reference.EXPECTED_LIMITS["cores"] and
            affinity.get("comparator_argv") == request["argv"] and
            type(affinity.get("pid")) is int and affinity["pid"] > 0 and
            marker == {"pid": affinity["pid"], "membership": affinity.get("cgroup")} and
            any(sample.get("tid") == affinity["pid"] for sample in observation["affinity_samples"]) and
            reference.run.scope_from_membership(affinity.get("cgroup", "")) == Path(scope) and
            cleanup.get("cleanup_failed") is False and cleanup.get("cleanup_errors") == [] and
            cleanup.get("runexec_group_after_cleanup") is False and
            cleanup.get("adapter_group_after_cleanup") is False and
            state.get("path") == scope and state.get("populated") is False and state.get("pids") == [],
            "candidate failed envelope, affinity, scope, or cleanup differs")
    launch = [python, str(BENCH / "exec_solver.py"), str(job / "request.json")]
    measured_answer, metrics, fields = reference._raw_child(
        (job / "runner.stdout").read_bytes(), (job / "tool.output").read_bytes(), launch)
    require(measured_answer == answer and metrics["wall"]["value"] <= request["wall_seconds"],
            "candidate measured child answer or wall limit differs")
    result_path = job / "result.json"
    result = _strict_json(result_path.read_bytes()) if result_path.is_file() else None
    if result is not None:
        supervisor = result.get("supervisor", {})
        outcome = result.get("outcome", {})
        require(result.get("run_id") == row["run_id"] and
                result.get("adapter_revision_sha256") == packet["adapter_sha256"] and
                result.get("solver_argv") == effective["argv"] and
                result.get("solver_env") == effective["env"] and
                supervisor.get("owned_cgroup") == scope and
                supervisor.get("cleanup_intervened") is False and
                supervisor.get("supervisor_deadline_hit") is False and
                supervisor.get("supervisor_error") is None and
                supervisor.get("survivor_process_group") is None and
                supervisor.get("cleanup_failed") is False and supervisor.get("cleanup_errors") == [] and
                supervisor.get("cgroup_after_cleanup", {}).get("path") == scope and
                supervisor["cgroup_after_cleanup"].get("populated") is False and
                supervisor["cgroup_after_cleanup"].get("pids") == [] and
                outcome.get("runner_fields") == fields and outcome.get("metrics") == metrics and
                outcome.get("logical_result") == answer and outcome.get("tool_returnvalue") == 0 and
                outcome.get("tool_exitsignal") is None and outcome.get("termination_reason") is None and
                outcome.get("accounting_valid") is True and
                outcome.get("tool_output_header_valid") is True,
                "candidate canonical adapter record contradicts measured child")
    return metrics, {"ledger_state": "reserved_unfinished", "valid_envelope": False,
                     "outer_interruption": failure,
                     "adapter_returncode": observation.get("adapter_returncode"),
                     "adapter_execution_status": None if result is None else result["outcome"]["execution_status"],
                     "result_sha256": None if result is None else reference.digest(result_path)}, fields


def selection_affinity_shim(packet: dict) -> str:
    selection = _strict_json((HERE / "selection.json").read_bytes())
    shim = selection["reference_job"]["affinity_shim"]
    reference.reference_job.verify_pin(shim)
    require(packet["adapter_sha256"] == selection["reference_job"]["adapter_sha256"],
            "candidate adapter revision differs from frozen runner")
    return shim["path"]


def candidate_supplemental_tool_measurement(packet_path: Path, reviewed_packet_sha256: str,
                                            run_id: str, expected_status: str) -> dict:
    packet = _packet(packet_path, reviewed_packet_sha256)
    selection = _strict_json((HERE / "selection.json").read_bytes())
    require(reference.digest(HERE / "selection.json") == reference.FROZEN_SELECTION_SHA256 and
            packet["selection_sha256"] == reference.FROZEN_SELECTION_SHA256,
            "candidate selection differs")
    reference._verify_implementation_pins(selection)
    rows = packet["requests"]
    require(type(rows) is list and len({entry["run_id"] for entry in rows}) == len(rows),
            "candidate schedule has duplicate identities")
    matching = [entry for entry in rows if entry["run_id"] == run_id]
    require(len(matching) == 1, "candidate spent identity absent")
    row = matching[0]
    reference.run.validate_request(row["request"])
    require(row["mode"] in MODES and row["interface"] in ("cli", "native") and
            type(row["ordinal"]) is int and row["ordinal"] > 0 and
            row["request"]["run_id"] == run_id and
            row["request"]["env"]["TMPDIR"] == row["request"]["cwd"],
            "candidate schedule row differs")
    case = next((case for case in selection["cases"] if case["case_id"] == row["case_id"]), None)
    require(case is not None, "candidate selected case absent")
    # The caller's expected-status argument is a cross-check, never an authority.
    statuses = reference.reference_report()["expected_statuses"]
    require(statuses.get(row["case_id"]) in score.SOLVED_STATUSES and
            expected_status == statuses[row["case_id"]],
            "candidate lacks the independently validated reference case status")
    replay_args, attested, bundle, cli, native = _attested(packet, row, selection)
    original = Path(selection["reference_job"]["root"]) / "payloads" / case["identity"]
    reference.reference_job.verify_pin({"path": str(original), "bytes": case["bytes"],
                                        "sha256": case["sha256"]})
    request = row["request"]
    if row["interface"] == "cli":
        argv = [str(cli), "--competition"]
        if row["mode"] == "enabled":
            argv.append("--proofs")
        argv.append(str(original))
        require(request["argv"] == argv, "candidate CLI binary, flags, or input differs")
    else:
        require(request["argv"][:2] == [str(BENCH / "native_sidecar.py"), "selected-adapter"],
                "candidate native adapter differs")
        args = native_sidecar.parse_selected_adapter_args(request["argv"][2:])
        require(args.case == row["case_id"] and args.build_mode == row["mode"] and
                args.binary == native and args.build_receipt == replay_args.build_receipt and
                args.attestation_root == Path(packet["attestation_root"]) and
                args.inputs == Path(selection["reference_job"]["root"]) / "payloads" and
                args.output == Path(packet["archive_root"]) / run_id / "sidecar",
                "candidate native binary, flags, or input differs")
    job = Path(packet["archive_root"]) / run_id
    metrics, failure, fields = _outer_child(row, packet, job, expected_status)
    if row["interface"] == "native":
        _native_child(job, row, expected_status, replay_args, attested, bundle)
    evidence = {name: reference.digest(job / name) for name in
                ("batch-observation.json", "request.json", "comparator-affinity.json",
                 "tool.cgroup", "runner.stdout", "tool.output")}
    return {"kind": "candidate_supplemental_tool_measurement", "run_id": run_id,
            "ordinal": row["ordinal"], "case_id": row["case_id"],
            "mode": row["mode"], "interface": row["interface"],
            "answer": expected_status, "expected_status": expected_status,
            "metrics": {key: value["value"] for key, value in metrics.items()},
            "canonical_failure": failure, "evidence_sha256": evidence,
            "attestation_inventory_sha256": packet["attestation_inventory_sha256"],
            "reviewed_status_sources": REVIEWED_STATUS_SOURCES,
            "input_custody_assumption": INPUT_CUSTODY_ASSUMPTION,
            "cli_query_binding": "exact-input-and-reviewed-single-query-control-flow",
            "observer_ordering": "unproved"}


def score_candidate_supplemental(packet_path: Path, reviewed_packet_sha256: str,
                                 run_id: str, expected_status: str) -> tuple[dict, dict]:
    measurement = candidate_supplemental_tool_measurement(
        packet_path, reviewed_packet_sha256, run_id, expected_status)
    metrics = measurement["metrics"]
    return measurement, {"solved": True, "par2_wall_seconds": metrics["wall"],
                         "wall_seconds": metrics["wall"], "cpu_seconds": metrics["cpu"],
                         "peak_memory_bytes": metrics["peak_memory"],
                         "score_input_kind": measurement["kind"]}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("packet", type=Path)
    parser.add_argument("--packet-sha256", required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--expected-status", required=True, choices=sorted(score.SOLVED_STATUSES))
    args = parser.parse_args()
    print(json.dumps(candidate_supplemental_tool_measurement(
        args.packet, args.packet_sha256, args.run_id, args.expected_status),
        indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
