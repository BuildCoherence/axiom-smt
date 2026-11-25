#!/usr/bin/env python3
"""Freeze, execute, audit, and score the selected QF_UF candidate checkpoint."""

import argparse
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from contextlib import redirect_stdout
from types import SimpleNamespace


HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
CHECKPOINT = BENCH / "checkpoint"
REPO = HERE.parents[3]
sys.path.insert(0, str(BENCH))
sys.path.insert(0, str(CHECKPOINT))

import execution as full_execution
import build_receipt
import candidate_supplemental
import native_sidecar
import reference_job
import reference_supplemental
import runtime_elf_closure
import run
from native_consumer import replay_pinned


SCHEMA = "axiom-qf-uf-candidate-checkpoint-campaign-v1"
SOURCE_INVALID_SCHEMA = "axiom-qf-uf-candidate-source-invalid-v1"
NUMERIC_PATH = CHECKPOINT / "numerical-exits-v1.json"
NUMERIC_SHA256 = "9fd13ece98bd49a7780c042151b81ce8109dbe4e7e4b67ee846c78ccf8cfb7d4"
MODES = candidate_supplemental.MODES
SOURCE_FILES = (
    BENCH / "run.py", BENCH / "exec_solver.py", BENCH / "native_sidecar.py",
    BENCH / "paired_preflight.py", BENCH / "native_consumer/replay_pinned.py",
    CHECKPOINT / "selection.py", CHECKPOINT / "reference_job.py",
    CHECKPOINT / "reference_supplemental.py", CHECKPOINT / "build_receipt.py",
    CHECKPOINT / "runtime_elf_closure.py",
    CHECKPOINT / "candidate_supplemental.py", CHECKPOINT / "traces-v2/manifest.json",
    replay_pinned.ATTESTATION_PIN, Path(__file__).resolve(),
)
BUILD_KEYS = {"cli-out", "cli-in", "native-out", "native-in"}
MIN_START_SECONDS = reference_job.MIN_START_SECONDS
MIN_RESERVATION_SECONDS = MIN_START_SECONDS + 5


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def digest(path: Path) -> str:
    return reference_job.digest(path)


def strict_json(path: Path) -> dict:
    return reference_job.locations.resolve_paths(replay_pinned.strict_json(path.read_bytes()))


def checked_packet(path: Path, expected_sha256: str) -> dict:
    require(path.is_absolute() and path.is_file() and not path.is_symlink(),
            f"unsafe packet: {path}")
    require(digest(path) == expected_sha256, f"packet hash drift: {path}")
    result = strict_json(path)
    require(type(result) is dict, f"packet object required: {path}")
    return result


def numeric_schedule(packet: dict, selection: dict) -> list[dict]:
    require(packet.get("schema") == "axiom-qf-uf-checkpoint-numerical-exits-v1" and
            packet.get("state") == "frozen_before_candidate_timing",
            "numerical exit packet is not frozen")
    schedule = packet["candidate_schedule"]
    cases = selection["cases"]
    require(len(cases) == 68 and len({case["case_id"] for case in cases}) == 68 and
            schedule["repetitions"] == 2 and schedule["request_count"] == 816 and
            schedule["no_retry"] is True and schedule["no_warmup"] is True,
            "checkpoint size or no-retry policy differs")
    configurations = schedule["configuration_order"]
    require(len(configurations) == 6 and len({(row["interface"], row["proof_mode"])
                                             for row in configurations}) == 6 and
            {(row["interface"], row["proof_mode"]) for row in configurations} ==
            {(interface, mode) for interface in ("cli", "native") for mode in MODES},
            "six checkpoint configurations differ")
    jobs = schedule["jobs"]
    require(len(jobs) == 6 and all(job == {
        "job": index, "first_ordinal": (index - 1) * 136 + 1,
        "last_ordinal": index * 136, "max_reservations": 136,
        "monotonic_wall_budget_seconds": 5400, "cpu_budget_seconds": 12000}
        for index, job in enumerate(jobs, 1)) and
            schedule["whole_campaign_wall_budget_seconds"] == 32400 and
            schedule["whole_campaign_cpu_budget_seconds"] == 72000,
            "six fixed job budgets differ")
    require(schedule["per_invocation"] == {
        "cleanup_seconds": 2, "cpu_seconds": 80, "memory_bytes": 30_000_000_000,
        "outer_deadline_seconds": 30, "physical_cores": [0, 1, 2, 3],
        "wall_seconds": 20}, "selected per-invocation envelope differs")
    expected = []
    by_id = {case["case_id"]: case for case in cases}
    for repetition in (1, 2):
        ordered = cases if repetition == 1 else list(reversed(cases))
        for case in ordered:
            index = cases.index(case)
            rotation = (schedule["configuration_rotation_offset"] + index +
                        68 * (repetition - 1)) % 6
            for config in configurations[rotation:] + configurations[:rotation]:
                ordinal = len(expected) + 1
                interface, mode = config["interface"], config["proof_mode"]
                expected.append({"ordinal": ordinal, "job": (ordinal - 1) // 136 + 1,
                                 "case_id": case["case_id"], "cohort": case["cohort"],
                                 "original_sha256": case["sha256"],
                                 "repetition": repetition, "interface": interface,
                                 "proof_mode": mode,
                                 "run_id": f'{case["case_id"]}-r{repetition}-{interface}-{mode}'})
    rows = schedule["requests"]
    require(rows == expected and len({row["run_id"] for row in rows}) == 816 and
            set(by_id) == {row["case_id"] for row in rows},
            "literal 816-request order or original identity differs")
    exception = schedule["native_source_invalid_no_launch"]
    source_invalid = {row["run_id"] for row in rows
                      if row["case_id"] == "checkpoint-061" and row["interface"] == "native"}
    require(exception["case_id"] == "checkpoint-061" and
            exception["run_ids"] == [row["run_id"] for row in rows if row["run_id"] in source_invalid]
            and len(source_invalid) == 6 and exception["expected_actual_solver_launches"] == 810
            and exception["par2_seconds_per_identity"] == 40,
            "native nonstandard-source exception differs")
    gates = packet["numerical_exits"]["shared_correctness_all_six_configurations_each_repetition"]
    required = set(gates["required_solve_case_ids"])
    ceilings = packet["numerical_exits"]["compiled_out_cli_each_repetition"]
    require(required == set(by_id) - {"checkpoint-028", "checkpoint-061"} and
            {item["case_id"] for item in ceilings["per_case_wall_ceilings"]} == required and
            gates["selected_68_denominator"] == 68 and gates["source_valid_denominator"] == 67 and
            gates["minimum_matching_status_solves"] == 66 and
            gates["wrong_answers_or_required_internal_validation_bypasses_allowed"] == 0 and
            gates["missing_or_unresolved_attempts_allowed_for_a_pass"] == 0 and
            ceilings["selected_68_par2_wall_seconds_at_most"] ==
            ceilings["source_valid_67_par2_wall_seconds_at_most"] + 40,
            "precommitted correctness or PAR-2 gates differ")
    return rows


def pinned_file(path: Path) -> dict:
    require(path.is_absolute() and path.is_file() and not path.is_symlink(),
            f"unsafe source pin: {path}")
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": digest(path)}


def verify_builds(builds: dict, readelf: Path) -> None:
    require(type(builds) is dict and set(builds) == BUILD_KEYS, "four release build pins required")
    reviewed_builds = {name: {field: value[field] for field in (
        "binary", "receipt", "receipt_sha256")} for name, value in builds.items()}
    for key, item in builds.items():
        require(type(item) is dict and set(item) == {"binary", "receipt", "receipt_sha256",
                                                      "runtime_elf_closure"},
                f"incomplete release build pin: {key}")
        interface, proofs = key.split("-")
        record = candidate_supplemental._build({"builds": reviewed_builds}, interface,
                                                proofs, item["receipt_sha256"])[2]
        require(record["binary"]["sha256"] == digest(Path(item["binary"])),
                f"release binary changed: {key}")
        closure = item["runtime_elf_closure"]
        require(type(closure) is list and closure and
                all(type(pin) is dict and set(pin) == {
                    "path", "bytes", "sha256", "role", "elf", "aliases"}
                    for pin in closure), f"runtime ELF closure unpinned: {key}")
        runtime_elf_closure.verify(Path(item["binary"]), closure,
                                   {"LC_ALL": "C"}, readelf)
        for pin in closure:
            reference_job.verify_pin(pin)


def verify_attestation_builds(inventory: dict, builds: dict) -> None:
    binary_hashes = {key: digest(Path(item["binary"])) for key, item in builds.items()}
    for row in inventory["rows"]:
        require(row["mode"] in MODES, "unknown attested proof mode")
        proofs = MODES[row["mode"]][0]
        for interface in ("cli", "native"):
            build = builds[f"{interface}-{proofs}"]
            require(row.get(f"{interface}_binary_sha256") ==
                    binary_hashes[f"{interface}-{proofs}"] and
                    row.get(f"{interface}_build_receipt_sha256") ==
                    build["receipt_sha256"],
                    f"attested {interface} build differs: {row['case_id']}/{row['mode']}")


def _original_path(selection: dict, case: dict) -> Path:
    return reference_job.locations.path(selection["reference_job"]["root"]) / "payloads" / case["identity"]


def verify_originals(selection: dict) -> None:
    payloads = reference_job.locations.path(selection["reference_job"]["root"]) / "payloads"
    reference_job.owned_directory(payloads)
    require(all(not path.is_symlink() and path.stat().st_uid == os.getuid()
                for path in payloads.rglob("*")), "selected original tree is linked or unowned")
    for case in selection["cases"]:
        identity = Path(case["identity"])
        require(not identity.is_absolute() and ".." not in identity.parts,
                "selected original identity escapes payload tree")
        original = _original_path(selection, case)
        require(original.is_relative_to(payloads) and original != payloads and
                not original.is_symlink(),
                f"unsafe selected original: {original}")
        reference_job.verify_pin({"path": str(original), "bytes": case["bytes"],
                                  "sha256": case["sha256"]})


def build_requests(packet: dict, selection: dict, inventory: dict, builds: dict,
                   attestation_root: Path, archive_root: Path, python: Path) -> list[dict]:
    rows = numeric_schedule(packet, selection)
    case_by_id = {case["case_id"]: case for case in selection["cases"]}
    attested = {(row["case_id"], row["mode"]): row for row in inventory["rows"]}
    require(len(attested) == 204 and inventory["complete"] is True and
            inventory["selection_sha256"] == reference_job.SELECTION_SHA256 and
            inventory.get("manifest_sha256") == replay_pinned.MANIFEST_SHA256 ==
            digest(CHECKPOINT / "traces-v2/manifest.json"),
            "selected attestation or trace manifest is incomplete")
    verify_attestation_builds(inventory, builds)
    invalid_ids = set(packet["candidate_schedule"]["native_source_invalid_no_launch"]["run_ids"])
    frozen_path = selection["reference_job"]["requests"][0]["request"]["env"]["PATH"]
    limits = packet["candidate_schedule"]["per_invocation"]
    output = []
    for row in rows:
        case = case_by_id[row["case_id"]]
        original = _original_path(selection, case)
        reference_job.verify_pin({"path": str(original), "bytes": case["bytes"],
                                  "sha256": case["sha256"]})
        match = attested[row["case_id"], row["proof_mode"]]
        if row["case_id"] == "checkpoint-061":
            require(match["category"] == "malformed" and match.get("trace_sha256") is None
                    and match["original_sha256"] == case["sha256"],
                    "nonstandard source differs from malformed attestation")
        else:
            require(match["category"] == "matched" and
                    match["original_sha256"] == case["sha256"],
                    f"selected query not attested: {row['case_id']}/{row['proof_mode']}")
        proofs = MODES[row["proof_mode"]][0]
        binary = builds[f'{row["interface"]}-{proofs}']["binary"]
        cwd = archive_root / "runs" / row["run_id"]
        if row["interface"] == "cli":
            argv = [binary, "--competition"]
            if row["proof_mode"] == "enabled":
                argv.append("--proofs")
            argv.append(str(original))
            path = frozen_path
        else:
            argv = [str(BENCH / "native_sidecar.py"), "selected-adapter",
                    "--attestation-root", str(attestation_root),
                    "--inputs", str(reference_job.locations.path(selection["reference_job"]["root"]) / "payloads"),
                    "--case", row["case_id"], "--build-mode", row["proof_mode"],
                    "--binary", binary,
                    "--build-receipt", builds[f'native-{proofs}']["receipt"],
                    "--output", str(archive_root / "results" / row["run_id"] / "sidecar")]
            path = frozen_path + ":" + str(python.parent)
        request = {"run_id": row["run_id"], "argv": argv,
                   "cwd": str(cwd), "output_dir": str(archive_root / "results"),
                   "env": {"LC_ALL": "C", "PATH": path, "TMPDIR": str(cwd)},
                   "physical_cores": limits["physical_cores"],
                   "cpu_seconds": limits["cpu_seconds"],
                   "wall_seconds": limits["wall_seconds"],
                   "memory_bytes": limits["memory_bytes"],
                   "supervisor_deadline_seconds": limits["outer_deadline_seconds"],
                   "cleanup_seconds": limits["cleanup_seconds"]}
        output.append({**row, "request": request,
                       "source_invalid_no_launch": row["run_id"] in invalid_ids,
                       "attestation_row_sha256": hashlib.sha256(json.dumps(
                           match, sort_keys=True, separators=(",", ":")).encode()).hexdigest()})
    return output


def freeze(numeric_path: Path, numeric_sha256: str, attestation_root: Path,
           archive_root: Path, builds_path: Path) -> Path:
    require(numeric_path == NUMERIC_PATH and numeric_sha256 == NUMERIC_SHA256,
            "candidate numerical exits must match independently reviewed fixed pin")
    require(archive_root.is_absolute() and not archive_root.is_symlink(),
            "campaign archive must be an absolute owned directory")
    require(not archive_root.exists(), "campaign archive already exists")
    reference_job.owned_directory(archive_root.parent)
    packet = checked_packet(numeric_path, numeric_sha256)
    reference_packet, selection = reference_job.packet_and_selection(reconstruct=False)
    require(packet["sources"]["selection"]["sha256"] == reference_job.SELECTION_SHA256,
            "numerical selection pin differs")
    verify_originals(selection)
    require(hashlib.sha256((BENCH / "run.py").read_bytes() +
                           (BENCH / "exec_solver.py").read_bytes()).hexdigest() ==
            selection["reference_job"]["adapter_sha256"],
            "selected adapter differs from frozen reference")
    reference_job.verify_pin(selection["reference_job"]["affinity_shim"])
    inventory, inventory_sha256 = replay_pinned.pinned_attestation(attestation_root)
    builds = checked_packet(builds_path, digest(builds_path))
    readelf = runtime_elf_closure.readelf_tool()
    readelf_pin = pinned_file(readelf)
    verify_builds(builds, readelf)
    runtime = reference_packet["runtime_pins"]
    reference_job.verify_runtime_pins(reference_packet)
    python = Path(runtime["python"]["path"])
    requests = build_requests(packet, selection, inventory, builds, attestation_root,
                              archive_root, python)
    basis = packet["reference_accounting"]["status_basis"]
    expected_statuses = {**basis["reference_supported_original_byte_agreement"],
                         **basis["independently_checked_complete_original_unsat_proof"],
                         **{case: value["reference_supported_status"]
                            for case, value in packet["reference_accounting"]["source_nonstandard"].items()}}
    reference_statuses = {**reference_supplemental.reference_report()["expected_statuses"],
                          "checkpoint-028": "unsat"}
    require(expected_statuses == reference_statuses,
            "validated original-byte status evidence changed")
    sources = [pinned_file(path) for path in (*SOURCE_FILES, numeric_path, builds_path)]
    archive_root.mkdir(mode=0o700)
    reference_job.fsync_directory(archive_root.parent)
    manifest = {"schema": SCHEMA, "numeric_path": str(numeric_path),
                "numeric_sha256": numeric_sha256,
                "selection_sha256": reference_job.SELECTION_SHA256,
                "attestation_root": str(attestation_root),
                "attestation_inventory_sha256": inventory_sha256,
                "archive_root": str(archive_root), "builds": builds,
                "builds_path": str(builds_path), "source_pins": sources,
                "elf_inspector": readelf_pin,
                "runtime_pins": runtime,
                "expected_statuses": expected_statuses,
                "jobs": packet["candidate_schedule"]["jobs"], "requests": requests}
    target = archive_root / "manifest.json"
    reference_job.durable_json(target, manifest)
    return target


def prepared(manifest_path: Path, manifest_sha256: str) -> tuple[dict, dict, dict]:
    manifest = checked_packet(manifest_path, manifest_sha256)
    require(manifest.get("schema") == SCHEMA and
            Path(manifest["archive_root"]) / "manifest.json" == manifest_path and
            manifest["numeric_path"] == str(NUMERIC_PATH) and
            manifest["numeric_sha256"] == NUMERIC_SHA256 and
            manifest["selection_sha256"] == reference_job.SELECTION_SHA256,
            "campaign manifest identity differs")
    numeric = checked_packet(Path(manifest["numeric_path"]), manifest["numeric_sha256"])
    packet, selection = reference_job.packet_and_selection(reconstruct=False)
    require(packet["runtime_pins"] == manifest["runtime_pins"], "runtime pins changed")
    inventory, inventory_sha256 = replay_pinned.pinned_attestation(
        Path(manifest["attestation_root"]))
    require(inventory_sha256 == manifest["attestation_inventory_sha256"],
            "selected attestation pin changed")
    for pin in manifest["source_pins"]:
        reference_job.verify_pin(pin)
    reference_job.verify_pin(manifest["elf_inspector"])
    require(strict_json(Path(manifest["builds_path"])) == manifest["builds"],
            "release build packet changed")
    python = Path(manifest["runtime_pins"]["python"]["path"])
    expected = build_requests(numeric, selection, inventory, manifest["builds"],
                              Path(manifest["attestation_root"]),
                              Path(manifest["archive_root"]), python)
    reference_statuses = {**reference_supplemental.reference_report()["expected_statuses"],
                          "checkpoint-028": "unsat"}
    require(expected == manifest["requests"] and
            manifest["expected_statuses"] == reference_statuses and
            manifest["jobs"] == numeric["candidate_schedule"]["jobs"],
            "candidate schedule differs from frozen numerical exits")
    return manifest, numeric, selection


def verify_launch(manifest_path: Path, manifest_sha256: str, row: dict,
                  manifest: dict, numeric: dict, selection: dict) -> None:
    require(digest(manifest_path) == manifest_sha256 and
            digest(Path(manifest["numeric_path"])) == manifest["numeric_sha256"],
            "campaign or numerical packet changed during execution")
    reference_job.verify_runtime_pins(reference_job.packet_and_selection(reconstruct=False)[0])
    for pin in manifest["source_pins"]:
        reference_job.verify_pin(pin)
    reference_job.verify_pin(manifest["elf_inspector"])
    env = row["request"]["env"]
    require(type(env) is dict and set(env) == {"LC_ALL", "PATH", "TMPDIR"}
            and env["LC_ALL"] == "C" and env["PATH"]
            and env["TMPDIR"] == row["request"]["cwd"],
            "solver loader environment differs from frozen clean request")
    proofs = MODES[row["proof_mode"]][0]
    for interface in ("cli", "native"):
        item = manifest["builds"][f"{interface}-{proofs}"]
        build_receipt.verify_runtime(REPO, Path(item["binary"]), Path(item["receipt"]),
                                     item["receipt_sha256"])
        runtime_elf_closure.verify(Path(item["binary"]), item["runtime_elf_closure"],
                                   env, Path(manifest["elf_inspector"]["path"]))
        for pin in item["runtime_elf_closure"]:
            reference_job.verify_pin(pin)
    case = next(case for case in selection["cases"] if case["case_id"] == row["case_id"])
    original = _original_path(selection, case)
    reference_job.verify_pin({"path": str(original), "bytes": case["bytes"],
                              "sha256": case["sha256"]})
    if row["interface"] == "native" and not row["source_invalid_no_launch"]:
        args = native_sidecar.parse_selected_adapter_args(row["request"]["argv"][2:])
        _, attested, _, pin = native_sidecar.selected_contract(args, verify_query=True)
        require(pin == manifest["attestation_inventory_sha256"] and
                attested["category"] == "matched",
                "native selected query attestation changed")
    require(row in manifest["requests"] and row["job"] in range(1, 7),
            "launch row outside exact campaign")


def _boot_id() -> str:
    return Path("/proc/sys/kernel/random/boot_id").read_text().strip()


def host_preflight(reference_packet: dict) -> dict:
    reference_job.verify_runtime_pins(reference_packet)
    require(shutil.which("runexec") is not None, "BenchExec runexec unavailable")
    environment = {key: os.environ[key] for key in (
        "PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "XDG_RUNTIME_DIR",
        "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
    host = run.cgroup_preflight([0, 1, 2, 3], environment)
    version = subprocess.run(["runexec", "--version"], stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, timeout=2,
                             check=True).stdout.strip()
    require(version == reference_packet["runtime_pins"]["runexec_version"],
            "BenchExec version changed")
    return {"host": host, "runexec_version": version,
            "host_load": os.getloadavg(),
            "effective_affinity": sorted(os.sched_getaffinity(0))}


def _ledger(manifest: dict) -> list[dict]:
    path = Path(manifest["archive_root"]) / "results/attempts.jsonl"
    return full_execution.ledger_events(path)


def ledger_partition(manifest: dict) -> dict:
    rows = manifest["requests"]
    events = _ledger(manifest)
    terminals = {}
    reserved = []
    for event in events:
        state = event.get("state")
        if state == "reserved":
            position = len(reserved)
            require(position < len(rows) and len(terminals) == position and
                    event.get("run_id") == rows[position]["run_id"] and
                    event.get("ordinal") == rows[position]["ordinal"],
                    "reservation is duplicate, out of order, or after unfinished ID")
            reserved.append(event["run_id"])
        elif state in ("finished", "source-invalid"):
            position = len(terminals)
            require(position < len(reserved) and
                    event.get("run_id") == reserved[position] and
                    event.get("ordinal") == rows[position]["ordinal"] and
                    event["run_id"] not in terminals,
                    "terminal event has no unique ordered reservation")
            terminals[event["run_id"]] = event
        else:
            raise RuntimeError("unknown campaign ledger event")
    root = Path(manifest["archive_root"])
    job_spec = (selection_job(manifest) if any(event["state"] == "finished"
                                           for event in terminals.values()) else None)
    for index, run_id in enumerate(reserved):
        row = rows[index]
        if row["source_invalid_no_launch"]:
            record = root / "results/source-invalid" / f"{run_id}.json"
            if run_id in terminals:
                require(terminals[run_id]["state"] == "source-invalid" and
                        record.is_file() and not record.is_symlink() and
                        digest(record) == terminals[run_id]["record_sha256"] and
                        strict_json(record) == {
                            "schema": SOURCE_INVALID_SCHEMA, "run_id": run_id,
                            "ordinal": row["ordinal"], "case_id": row["case_id"],
                            "original_sha256": row["original_sha256"],
                            "attestation_row_sha256": row["attestation_row_sha256"],
                            "par2_wall_seconds": 40, "metrics": None,
                            "execution_status": "source-invalid", "logical_result": None},
                        "source-invalid terminal record differs")
            require(not (root / "results" / run_id).exists(),
                    "source-invalid identity unexpectedly launched")
        elif run_id in terminals:
            require(terminals[run_id]["state"] == "finished", "launched row has wrong terminal")
            job = root / "results" / run_id
            raw_paths = [*reference_job.artifact_paths(root, run_id).values(),
                         job / "batch-observation.json"]
            require(job.is_dir() and not job.is_symlink() and
                    all(path.is_file() and not path.is_symlink() and
                        path.stat().st_uid == os.getuid() for path in raw_paths),
                    "finished raw artifacts are absent, linked, or unowned")
            observation = strict_json(job / "batch-observation.json")
            require(observation["run_id"] == run_id and
                    observation["ordinal"] == row["ordinal"] and
                    observation["valid_envelope"] is True and
                    observation["artifact_sha256"] == reference_job.artifact_hashes(root, run_id),
                    "finished observation or raw artifact differs")
            result = strict_json(job / "result.json")
            affinity = strict_json(job / "comparator-affinity.json")
            require(reference_job.envelope_valid(row, root, job_spec,
                                                 observation, result, affinity),
                    "finished run lacks valid owned envelope")
    for row in rows[len(reserved):]:
        run_id = row["run_id"]
        paths = [root / "results" / run_id, Path(row["request"]["cwd"]),
                 root / "results/requests" / f"{run_id}.original.json",
                 root / "results/requests" / f"{run_id}.effective.json",
                 root / "results/adapter-stdout" / f"{run_id}.stdout",
                 root / "results/adapter-stdout" / f"{run_id}.stderr",
                 root / "results/source-invalid" / f"{run_id}.json"]
        require(not any(path.exists() or path.is_symlink() for path in paths),
                "unreserved selected identity has retained output")
    return {"finished": list(terminals),
            "reserved_unfinished": reserved[len(terminals):],
            "unstarted": [row["run_id"] for row in rows[len(reserved):]],
            "terminal_states": {key: value["state"] for key, value in terminals.items()}}


def selection_job(manifest: dict) -> dict:
    _, selection = reference_job.packet_and_selection(reconstruct=False)
    return selection["reference_job"]


def source_invalid_terminal(manifest: dict, row: dict) -> None:
    require(row["source_invalid_no_launch"] and row["case_id"] == "checkpoint-061" and
            row["interface"] == "native", "invalid source exception is outside six IDs")
    root = Path(manifest["archive_root"]) / "results"
    path = root / "source-invalid" / f'{row["run_id"]}.json'
    require(not path.exists() and not (root / row["run_id"]).exists(),
            "source-invalid ID already spent")
    reference_job.append_fsync(root / "attempts.jsonl", {
        "state": "reserved", "run_id": row["run_id"],
        "ordinal": row["ordinal"], "monotonic": time.monotonic()})
    reference_job.durable_json(path, {
        "schema": SOURCE_INVALID_SCHEMA, "run_id": row["run_id"],
        "ordinal": row["ordinal"], "case_id": row["case_id"],
        "original_sha256": row["original_sha256"],
        "attestation_row_sha256": row["attestation_row_sha256"],
        "par2_wall_seconds": 40, "metrics": None,
        "execution_status": "source-invalid", "logical_result": None})
    reference_job.append_fsync(root / "attempts.jsonl", {
        "state": "source-invalid", "run_id": row["run_id"],
        "ordinal": row["ordinal"], "record_sha256": digest(path)})


def _native_audit(job: Path) -> dict:
    output = io.StringIO()
    with redirect_stdout(output):
        code = native_sidecar.selected_audit(SimpleNamespace(job=job))
    report = json.loads(output.getvalue())
    require(code == 0 and report["valid_completed_run"] is True,
            f"native selected artifact invalid: {job}")
    return report


def classified(manifest: dict, row: dict) -> dict:
    if row["source_invalid_no_launch"]:
        return {"execution_status": "source-invalid", "logical_result": None,
                "solved": False, "wrong_answer": False, "metrics": None,
                "par2_wall_seconds": 40}
    job = Path(manifest["archive_root"]) / "results" / row["run_id"]
    result = strict_json(job / "result.json")
    outcome = result["outcome"]
    metrics = outcome["metrics"]
    require(outcome["accounting_valid"] is True and
            outcome["tool_output_header_valid"] is True and
            all(metrics[key]["available"] for key in ("cpu", "wall", "peak_memory")),
            "invalid selected accounting or output header")
    status = outcome["logical_result"]
    execution = outcome["execution_status"]
    expected = manifest["expected_statuses"][row["case_id"]]
    wrong_answer = (execution == "completed" and status in ("sat", "unsat") and
                    row["case_id"] != "checkpoint-061" and status != expected)
    if execution == "completed" and row["interface"] == "native":
        require(_native_audit(job)["logical_result"] == status,
                "native final sidecar disagrees with outer status")
    solved = execution == "completed" and status == expected and row["case_id"] != "checkpoint-061"
    return {"execution_status": execution, "logical_result": status,
            "solved": solved, "wrong_answer": wrong_answer,
            "metrics": {key: metrics[key]["value"] for key in ("cpu", "wall", "peak_memory")},
            "par2_wall_seconds": metrics["wall"]["value"] if solved else 40}


def audited_results(manifest: dict, partition: dict) -> dict:
    rows = {row["run_id"]: row for row in manifest["requests"]}
    return {run_id: classified(manifest, rows[run_id])
            for run_id in partition["finished"]}


def _job_budget(manifest: dict, number: int, partition: dict) -> tuple[float, float]:
    root = Path(manifest["archive_root"])
    started = root / "results" / f"job-{number}-start.json"
    whole = root / "results/whole-start.json"
    if whole.exists():
        start = strict_json(whole)
        require(start["boot_id"] == _boot_id() and
                start["manifest_sha256"] == digest(root / "manifest.json"),
                "whole-campaign clock or manifest changed")
    else:
        require(number == 1 and not partition["finished"],
                "whole-campaign start absent after first job")
        reference_job.durable_json(whole, {
            "boot_id": _boot_id(), "monotonic": time.monotonic(),
            "manifest_sha256": digest(root / "manifest.json")})
        start = strict_json(whole)
    if started.exists():
        job_start = strict_json(started)
        require(job_start["boot_id"] == _boot_id() and
                job_start["manifest_sha256"] == start["manifest_sha256"],
                "job clock or manifest changed")
    else:
        reference_job.durable_json(started, {
            "boot_id": _boot_id(), "monotonic": time.monotonic(),
            "manifest_sha256": start["manifest_sha256"]})
        job_start = strict_json(started)
    return (min(job_start["monotonic"] + manifest["jobs"][number - 1]["monotonic_wall_budget_seconds"],
                start["monotonic"] + sum(job["monotonic_wall_budget_seconds"]
                                         for job in manifest["jobs"])),
            job_start["monotonic"])


def execute_job(manifest_path: Path, manifest_sha256: str, number: int) -> dict:
    require(number in range(1, 7), "job number must be one through six")
    manifest, numeric, selection = prepared(manifest_path, manifest_sha256)
    reference_packet, _ = reference_job.packet_and_selection(reconstruct=False)
    host = host_preflight(reference_packet)
    root = Path(manifest["archive_root"])
    with full_execution.campaign_lock(root):
        result_root = root / "results"
        if not result_root.exists():
            require(number == 1, "first campaign job must start at one")
            result_root.mkdir(mode=0o700)
            (result_root / "requests").mkdir(mode=0o700)
            (result_root / "adapter-stdout").mkdir(mode=0o700)
            (result_root / "source-invalid").mkdir(mode=0o700)
            (root / "runs").mkdir(mode=0o700)
            reference_job.fsync_directory(root)
        summary_path = result_root / f"job-{number}-summary.json"
        require(not summary_path.exists() and not summary_path.is_symlink(),
                "selected job already stopped or completed; continuation is not frozen")
        require(not (result_root / ".cleanup-failed").exists(),
                "previous cleanup failed; new selected launches prohibited")
        partition = ledger_partition(manifest)
        require(not partition["reserved_unfinished"],
                "spent unfinished selected identity blocks new reservations")
        prior_results = audited_results(manifest, partition)
        require(not any(item["wrong_answer"] for item in prior_results.values()),
                "prior wrong selected answer forbids further launch")
        row_by_id = {row["run_id"]: row for row in manifest["requests"]}
        whole_cpu = sum(result["metrics"]["cpu"] for result in prior_results.values()
                        if result["metrics"] is not None)
        job_cpu = sum(result["metrics"]["cpu"] for run_id, result in prior_results.items()
                      if row_by_id[run_id]["job"] == number and result["metrics"] is not None)
        first, last = manifest["jobs"][number - 1]["first_ordinal"], manifest["jobs"][number - 1]["last_ordinal"]
        prior = manifest["requests"][:first - 1]
        require(len(partition["finished"]) >= len(prior),
                "earlier fixed job remains unfinished")
        for prior_number in range(1, number):
            prior_summary = result_root / f"job-{prior_number}-summary.json"
            require(prior_summary.is_file() and not prior_summary.is_symlink() and
                    strict_json(prior_summary)["reason"] == "complete",
                    "prior selected job stopped without frozen continuation")
        preflight_path = result_root / f"job-{number}-preflight.json"
        if preflight_path.exists():
            require(strict_json(preflight_path)["runexec_version"] == host["runexec_version"],
                    "job runtime preflight differs on resume")
        else:
            reference_job.durable_json(preflight_path, host)
        deadline, started = _job_budget(manifest, number, partition)
        reason = "complete"
        try:
            for row in manifest["requests"][first - 1:last]:
                if row["run_id"] in partition["terminal_states"]:
                    continue
                require(row["run_id"] == partition["unstarted"][0],
                        "next selected identity differs from exact schedule")
                remaining = deadline - time.monotonic()
                if remaining < MIN_RESERVATION_SECONDS:
                    reason = "budget_exhausted"
                    break
                cpu_reserve = 0 if row["source_invalid_no_launch"] else row["request"]["cpu_seconds"]
                if (job_cpu + cpu_reserve >
                        manifest["jobs"][number - 1]["cpu_budget_seconds"] or
                        whole_cpu + cpu_reserve >
                        numeric["candidate_schedule"]["whole_campaign_cpu_budget_seconds"]):
                    reason = "cpu_budget_exhausted"
                    break
                verify_launch(manifest_path, manifest_sha256, row, manifest, numeric, selection)
                if deadline - time.monotonic() < MIN_RESERVATION_SECONDS:
                    reason = "budget_exhausted_before_reservation"
                    break
                if row["source_invalid_no_launch"]:
                    source_invalid_terminal(manifest, row)
                    result = classified(manifest, row)
                else:
                    cwd = Path(row["request"]["cwd"])
                    require(not cwd.exists(), "selected work directory already exists")
                    cwd.mkdir(mode=0o700, parents=True)
                    run.validate_request(row["request"])
                    if deadline - time.monotonic() < MIN_RESERVATION_SECONDS:
                        cwd.rmdir()
                        reason = "budget_exhausted_before_reservation"
                        break
                    observation = reference_job.execute_one(row, root, deadline,
                                                            selection["reference_job"])
                    if not observation["valid_envelope"]:
                        reason = "invalid_or_unfinished"
                        break
                    result = classified(manifest, row)
                partition["finished"].append(row["run_id"])
                partition["unstarted"].pop(0)
                partition["terminal_states"][row["run_id"]] = (
                    "source-invalid" if row["source_invalid_no_launch"] else "finished")
                if result["metrics"] is not None:
                    whole_cpu += result["metrics"]["cpu"]
                    job_cpu += result["metrics"]["cpu"]
                if result["wrong_answer"]:
                    reason = "wrong_answer"
                    break
                if deadline - time.monotonic() < 0:
                    reason = "budget_exhausted"
                    break
        except BaseException as exc:
            reason = f"stop:{type(exc).__name__}:{exc}"
        report = ledger_partition(manifest)
        try:
            report["classified"] = audited_results(manifest, report)
        except BaseException as exc:
            reason = f"stop:{type(exc).__name__}:{exc}"
        report["reason"] = reason
        report["job"] = number
        report["elapsed_seconds"] = time.monotonic() - started
        reference_job.durable_json(summary_path, report)
        return report


def score(manifest_path: Path, manifest_sha256: str) -> dict:
    manifest, numeric, _ = prepared(manifest_path, manifest_sha256)
    partition = ledger_partition(manifest)
    require(len(partition["finished"]) == 816 and not partition["reserved_unfinished"] and
            not partition["unstarted"], "candidate checkpoint remains incomplete")
    gates = numeric["numerical_exits"]
    shared = gates["shared_correctness_all_six_configurations_each_repetition"]
    compiled = gates["compiled_out_cli_each_repetition"]
    required = set(shared["required_solve_case_ids"])
    ceilings = {item["case_id"]: item["max_candidate_wall_seconds_each_repetition"]
                for item in compiled["per_case_wall_ceilings"]}
    groups = {}
    for row in manifest["requests"]:
        key = (row["interface"], row["proof_mode"], row["repetition"])
        group = groups.setdefault(key, {"cases": 0, "solved_valid": 0, "par2_68_seconds": 0.0,
                                        "par2_67_seconds": 0.0, "measured_cases": 0,
                                        "raw_wall_seconds": 0.0, "raw_cpu_seconds": 0.0,
                                        "max_peak_memory_bytes": 0, "sum_peak_memory_bytes": 0,
                                        "source_invalid_no_launch": 0, "wrong_answers": [],
                                        "rows": []})
        result = classified(manifest, row)
        group["cases"] += 1
        group["par2_68_seconds"] += result["par2_wall_seconds"]
        if row["case_id"] != "checkpoint-061":
            group["par2_67_seconds"] += result["par2_wall_seconds"]
            group["solved_valid"] += int(result["solved"])
        if result["metrics"] is None:
            group["source_invalid_no_launch"] += 1
        else:
            group["measured_cases"] += 1
            group["raw_wall_seconds"] += result["metrics"]["wall"]
            group["raw_cpu_seconds"] += result["metrics"]["cpu"]
            group["max_peak_memory_bytes"] = max(group["max_peak_memory_bytes"],
                                                  result["metrics"]["peak_memory"])
            group["sum_peak_memory_bytes"] += result["metrics"]["peak_memory"]
        if result["wrong_answer"]:
            group["wrong_answers"].append(row["run_id"])
        group["rows"].append({"run_id": row["run_id"], "case_id": row["case_id"], **result})
    scored_groups = []
    for key, group in sorted(groups.items()):
        solved = {item["case_id"] for item in group["rows"] if item["solved"]}
        sentinel = {item["case_id"] for item in group["rows"]
                    if item["case_id"] in solved and item["case_id"] in
                    {row["case_id"] for row in manifest["requests"] if row["cohort"] == "sentinel"}}
        sample = solved - sentinel
        shared_checks = {
            "all_68_scheduled_reported": group["cases"] == 68,
            "required_66_solved": required <= solved,
            "matching_status_66": group["solved_valid"] >= shared["minimum_matching_status_solves"],
            "sample_62": len(sample) >= shared["minimum_valid_sample_solves"],
            "sentinel_4": len(sentinel) >= shared["minimum_sentinel_solves"],
            "nonstandard_source_accounted": (group["source_invalid_no_launch"] ==
                                             (1 if key[0] == "native" else 0)),
            "zero_wrong_answers": not group["wrong_answers"],
        }
        speed_checks = None
        regressions = None
        if key[:2] == ("cli", "compiled-out"):
            regressions = [item["case_id"] for item in group["rows"]
                           if item["case_id"] in required and
                           (not item["solved"] or item["metrics"]["wall"] >
                            ceilings[item["case_id"]])]
            speed_checks = {
                "per_case_wall": len(regressions) <= compiled["per_case_wall_regressions_allowed"],
                "par2_selected_68": group["par2_68_seconds"] <=
                                    compiled["selected_68_par2_wall_seconds_at_most"],
                "par2_valid_67": group["par2_67_seconds"] <=
                                 compiled["source_valid_67_par2_wall_seconds_at_most"],
                "raw_wall_68": group["raw_wall_seconds"] <=
                               compiled["selected_68_raw_wall_seconds_at_most"],
                "raw_cpu_68": group["raw_cpu_seconds"] <=
                              compiled["selected_68_raw_cpu_seconds_at_most"],
                "max_peak": group["max_peak_memory_bytes"] <=
                            compiled["max_single_attempt_peak_memory_bytes_at_most"],
                "sum_peaks": group["sum_peak_memory_bytes"] <=
                             compiled["sum_68_attempt_peaks_bytes_at_most"],
            }
        group["raw_68_available"] = group["measured_cases"] == 68
        group["raw_metric_denominator"] = group["measured_cases"]
        group["shared_numeric_checks"] = shared_checks
        group["shared_numeric_pass"] = all(shared_checks.values())
        group["direct_speed_checks"] = speed_checks
        group["direct_speed_pass"] = (all(speed_checks.values()) if speed_checks is not None
                                       else None)
        group["per_case_wall_regressions"] = regressions
        scored_groups.append({"interface": key[0], "proof_mode": key[1],
                              "repetition": key[2], **group})
    report = {"schema": "axiom-qf-uf-candidate-checkpoint-score-v1",
              "manifest_sha256": manifest_sha256, "numeric_sha256": manifest["numeric_sha256"],
              "groups": scored_groups,
              "post_teardown_original_model_and_enabled_proof_checks": "not_attested_by_this_runner",
              "full_checkpoint_pass_attested": False}
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    freeze_parser = sub.add_parser("freeze")
    freeze_parser.add_argument("--numerical", type=Path, required=True)
    freeze_parser.add_argument("--numerical-sha256", required=True)
    freeze_parser.add_argument("--attestation-root", type=Path, required=True)
    freeze_parser.add_argument("--archive-root", type=Path, required=True)
    freeze_parser.add_argument("--builds", type=Path, required=True)
    for action in ("audit", "execute-job", "score"):
        item = sub.add_parser(action)
        item.add_argument("--manifest", type=Path, required=True)
        item.add_argument("--manifest-sha256", required=True)
        if action == "execute-job":
            item.add_argument("--job", type=int, required=True)
    args = parser.parse_args()
    if args.action == "freeze":
        path = freeze(args.numerical, args.numerical_sha256, args.attestation_root,
                      args.archive_root, args.builds)
        print(json.dumps({"manifest": str(path), "sha256": digest(path)}, sort_keys=True))
    elif args.action == "execute-job":
        print(json.dumps(execute_job(args.manifest, args.manifest_sha256, args.job),
                         indent=2, sort_keys=True))
    elif args.action == "audit":
        manifest, _, _ = prepared(args.manifest, args.manifest_sha256)
        partition = ledger_partition(manifest)
        partition["classified"] = audited_results(manifest, partition)
        print(json.dumps(partition, indent=2, sort_keys=True))
    else:
        print(json.dumps(score(args.manifest, args.manifest_sha256), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
