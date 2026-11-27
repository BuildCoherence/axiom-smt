#!/usr/bin/env python3
import argparse
import errno
import traceback
from collections import Counter
import hashlib
import json
import locations
import os
from pathlib import Path
import shutil
import signal
import stat
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path.insert(0, str(BENCH))
import run
import selection
import reference_job as v1
import reference_continuation as prior
import reference_continuation2 as second

SELECTION_SHA256 = "5d36b3cfcd0cea0f080eddd4844ea0d886bface91136c14f62f930005aa613b2"
PACKET = HERE / "reference-continuation3-execution.json"
V1_PACKET = HERE / "reference-execution.json"
V1_DRIVER = HERE / "reference_job.py"
V1_PACKET_SHA256 = "8b3aa46bb1309d2509805d9df91b7fb94c383aafc0172eb1afafa159a291a584"
V1_DRIVER_SHA256 = "ee08f0b488418636936d5b326150acdf9f567644186fbdf895237d122b83da68"
V1_RESULT_SHA256 = {
    "attempts.jsonl": "28e5c32b237982d55bf7fe43338920123c604139e2f03151798c83b0184f1461",
    "batch-start.json": "0de4a0d826d5c0eef98799ef6bf2a6a392a76b36f28db6c25b4f797587cc0f86",
    "batch-summary.json": "b73a564983ea8e68decbf9af48944e7e2c4273fb9a114f8141aaec81ed885252",
}
PRIOR_PACKET = HERE / "reference-continuation-execution.json"
PRIOR_DRIVER = HERE / "reference_continuation.py"
PRIOR_PACKET_SHA256 = "7e29e0515dd6dbf09e3e13dea74ebe92728e06546bd1f502e1d02f04dfc6098c"
PRIOR_DRIVER_SHA256 = "bdf53bcc8fb416053bcaaa25b8acd7abd547e0dcefc8be282f817714afb703bb"
PRIOR_RESULT_SHA256 = {
    "attempts.jsonl": "ca4904569b02eba45b4fcf8814147ab869bd432e9fa96269ed517f5c6dbf24fd",
    "batch-summary.json": "1593d74dd99ec08fda4aa654082123510fb42b3b264ca38a38a13ef249a9a9ca",
}
SECOND_PACKET = HERE / "reference-continuation2-execution.json"
SECOND_DRIVER = HERE / "reference_continuation2.py"
SECOND_PACKET_SHA256 = "e78abc7b9b0b61365e8a0c4bdea71484977fbefeb1f0dae904a6fb4f19c241d6"
SECOND_DRIVER_SHA256 = "4e63dd89313bb1ab83a5750973a473d773b61ed891b5c99cf542f0b092e67987"
SECOND_RESULT_SHA256 = {
    "attempts.jsonl": "54b8670183e0f3282a0e9b1c2cf3dd33477d7ca5aa93dae393d6816c56dba349",
    "batch-summary.json": "41d7a3cb9f7341d7ffe252288d05d5067d8add698296a98d72c293a33ceecd39",
}
RESULTS_NAME = "results-continuation-3"
FIRST_ORDINAL = 117
CORES = [0, 1, 2, 3]
WALL_SECONDS = 20
CPU_SECONDS = 80
MEMORY_BYTES = 30_000_000_000
OUTER_SECONDS = 30
CLEANUP_SECONDS = 2
BATCH_SECONDS = 7200
MIN_START_SECONDS = 35
STARTUP_SECONDS = 6
POLL_SECONDS = 0.02
EXPECTED_REQUESTS = 156
MAX_CHILD_SCAN_RETRIES = 3
PIDFD_SIGNAL_PROCESS_GROUP = 1 << 2


class BatchBudgetBeforeLaunch(Exception):
    pass


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def verify_pin(pin):
    path = Path(pin.get("resolved_path") or pin["path"])
    if not path.is_file() or path.stat().st_size != pin["bytes"] or digest(path) != pin["sha256"]:
        raise RuntimeError(f"pinned file drift: {path}")


def comparator_pins(comparator):
    for key in ("binary", "wrapper"):
        if key in comparator:
            yield comparator[key]
    yield from comparator.get("binary_dynamic_dependencies", [])
    yield from comparator.get("launcher_dynamic_dependencies", [])
    for command in comparator.get("launcher_commands", {}).values():
        yield {"resolved_path": command["resolved_path"], "bytes": command["bytes"],
               "sha256": command["sha256"]}


def all_comparator_pins(job):
    for comparator in job["comparator_pins"].values():
        yield from comparator_pins(comparator)


def check_schedule(frozen, reconstructed):
    if frozen != reconstructed:
        raise RuntimeError("frozen selection differs from source")
    if frozen["sample_size"] != 64 or frozen["sentinel_size"] != 4:
        raise RuntimeError("case cohort drift")
    cases = frozen["cases"]
    if (len(cases) != 68 or len({case["identity"] for case in cases}) != 68 or
            Counter(case["cohort"] for case in cases) != {"sample": 64, "sentinel": 4}):
        raise RuntimeError("case identity drift")
    rows = frozen["reference_job"]["requests"]
    if len(rows) != 272 or len({r["request"]["run_id"] for r in rows}) != 272:
        raise RuntimeError("request identity drift")
    case_by_id = {case["case_id"]: case for case in cases}
    for ordinal, row in enumerate(rows, 1):
        req = row["request"]
        case = case_by_id[row["case_id"]]
        if (row["ordinal"] != ordinal or row["case_sha256"] != case["sha256"] or
                row["solver"] not in ("cvc5", "z3") or row["repetition"] not in (1, 2) or
                req["run_id"] != f'{case["case_id"]}-r{row["repetition"]}-{row["solver"]}' or
                req["physical_cores"] != CORES or req["wall_seconds"] != WALL_SECONDS or
                req["cpu_seconds"] != CPU_SECONDS or req["memory_bytes"] != MEMORY_BYTES or
                req["supervisor_deadline_seconds"] != OUTER_SECONDS or
                req["cleanup_seconds"] != CLEANUP_SECONDS):
            raise RuntimeError(f"request drift at ordinal {ordinal}")
    return rows


def packet_and_selection(reconstruct=True):
    if digest(selection.FROZEN) != SELECTION_SHA256:
        raise RuntimeError("selection hash drift")
    frozen = locations.resolve_paths(json.loads(selection.FROZEN.read_text()))
    if reconstruct:
        selection.M08 = Path(frozen["source"]["m08"]["path"])
        check_schedule(frozen, locations.resolve_paths(selection.build()))
    else:
        check_schedule(frozen, frozen)
    packet = locations.resolve_paths(json.loads(PACKET.read_text()))
    v1_packet = locations.resolve_paths(json.loads(V1_PACKET.read_text()))
    if (packet["selection_sha256"] != SELECTION_SHA256 or
            packet["driver_sha256"] != digest(__file__) or
            packet["v1_packet_sha256"] != V1_PACKET_SHA256 or
            digest(V1_PACKET) != V1_PACKET_SHA256 or
            packet["v1_driver_sha256"] != V1_DRIVER_SHA256 or
            digest(V1_DRIVER) != V1_DRIVER_SHA256 or
            packet["prior_packet_sha256"] != PRIOR_PACKET_SHA256 or
            digest(PRIOR_PACKET) != PRIOR_PACKET_SHA256 or
            packet["prior_driver_sha256"] != PRIOR_DRIVER_SHA256 or
            digest(PRIOR_DRIVER) != PRIOR_DRIVER_SHA256 or
            packet["second_packet_sha256"] != SECOND_PACKET_SHA256 or
            digest(SECOND_PACKET) != SECOND_PACKET_SHA256 or
            packet["second_driver_sha256"] != SECOND_DRIVER_SHA256 or
            digest(SECOND_DRIVER) != SECOND_DRIVER_SHA256 or
            packet["first_ordinal"] != FIRST_ORDINAL or
            packet["request_ids"] != [row["request"]["run_id"]
                                      for row in frozen["reference_job"]["requests"][FIRST_ORDINAL - 1:]] or
            packet["effective_request_transform"] != {
                "output_dir_from": str(Path(frozen["reference_job"]["root"]) / "results"),
                "output_dir_to": str(Path(frozen["reference_job"]["root"]) / RESULTS_NAME),
                "affinity_marker_name": "comparator-affinity.json",
            } or
            packet["affinity_shim_sha256"] != frozen["reference_job"]["affinity_shim"]["sha256"] or
            packet["adapter_sha256"] != frozen["reference_job"]["adapter_sha256"] or
            packet["limits"] != frozen["reference_job"]["limits"] or
            packet["runtime_pins"] != v1_packet["runtime_pins"] or
            packet["outer_seconds"] != OUTER_SECONDS):
        raise RuntimeError("execution packet drift")
    verify_v1_archive(packet, frozen)
    verify_prior_archive(packet, frozen)
    verify_second_archive(packet, frozen)
    return packet, frozen


def verify_v1_archive(packet, frozen):
    root = Path(frozen["reference_job"]["root"])
    if root.is_symlink() or not root.is_dir() or root.stat().st_uid != os.getuid():
        raise RuntimeError("v1 archive root unowned or linked")
    actual = {}
    directories = []
    archive = root / "results"
    if archive.is_symlink() or not archive.is_dir() or archive.stat().st_uid != os.getuid():
        raise RuntimeError("v1 result root unowned or linked")
    for path in archive.rglob("*"):
        if path.is_symlink() or path.stat().st_uid != os.getuid():
            raise RuntimeError(f"v1 archive linked or unowned: {path}")
        if path.is_file():
            actual[str(path.relative_to(archive))] = {"bytes": path.stat().st_size,
                                                       "sha256": digest(path)}
        elif path.is_dir():
            directories.append(str(path.relative_to(archive)))
        else:
            raise RuntimeError(f"unexpected v1 archive entry: {path}")
    if actual != packet["v1_result_files"] or sorted(directories) != packet["v1_result_dirs"]:
        raise RuntimeError("v1 archive files drift")
    if any(actual.get(name, {}).get("sha256") != sha for name, sha in V1_RESULT_SHA256.items()):
        raise RuntimeError("v1 incident ledger or summary drift")
    v1.BENCH = Path(frozen["implementation"]["runner_files"][0]["path"]).parent
    v1_report = v1.audit(frozen, root)
    ids = [row["request"]["run_id"] for row in frozen["reference_job"]["requests"]]
    if (v1_report["scheduled"] != ids or v1_report["finished"] != ids[:5] or
            v1_report["reserved_unfinished"] != ids[5:6] or
            v1_report["unstarted"] != ids[6:]):
        raise RuntimeError("v1 reservation partition drift")
    for run_id in ids[:6]:
        observation = locations.resolve_paths(json.loads((archive / run_id / "batch-observation.json").read_text()))
        scope = observation.get("owned_cgroup")
        if scope is None or run.cgroup_state(Path(scope))["populated"] is not False:
            raise RuntimeError(f"live or unknown v1 owned scope: {run_id}")
        identity = observation.get("runexec_identity")
        if identity and any_owned_group_member(identity):
            raise RuntimeError(f"live v1 owned process: {run_id}")
    output = root / RESULTS_NAME
    if os.path.lexists(output):
        if output.is_symlink() or not output.is_dir() or output.stat().st_uid != os.getuid():
            raise RuntimeError("continuation output linked or unowned")
    return v1_report


def verify_prior_archive(packet, frozen):
    if digest(PRIOR_PACKET) != PRIOR_PACKET_SHA256 or digest(PRIOR_DRIVER) != PRIOR_DRIVER_SHA256:
        raise RuntimeError("prior continuation source drift")
    _, prior_frozen = prior.packet_and_selection(reconstruct=False)
    if prior_frozen != frozen:
        raise RuntimeError("prior continuation selection drift")
    root = Path(frozen["reference_job"]["root"])
    archive = root / "results-continuation"
    owned_directory(archive)
    actual = {}
    directories = []
    for path in archive.rglob("*"):
        if path.is_symlink() or path.stat().st_uid != os.getuid():
            raise RuntimeError(f"prior archive linked or unowned: {path}")
        if path.is_file():
            actual[str(path.relative_to(archive))] = {"bytes": path.stat().st_size,
                                                       "sha256": digest(path)}
        elif path.is_dir():
            directories.append(str(path.relative_to(archive)))
        else:
            raise RuntimeError(f"unexpected prior archive entry: {path}")
    if actual != packet["prior_result_files"] or sorted(directories) != packet["prior_result_dirs"]:
        raise RuntimeError("prior archive files drift")
    if any(actual.get(name, {}).get("sha256") != sha for name, sha in PRIOR_RESULT_SHA256.items()):
        raise RuntimeError("prior incident ledger or summary drift")
    prior.BENCH = Path(frozen["implementation"]["runner_files"][0]["path"]).parent
    report = prior.audit(frozen, root)
    ids = [row["request"]["run_id"] for row in frozen["reference_job"]["requests"]]
    if (report["scheduled"] != ids[6:] or report["finished"] != ids[6:74] or
            report["reserved_unfinished"] != ids[74:75] or report["unstarted"] != ids[75:]):
        raise RuntimeError("prior continuation partition drift")
    for run_id in ids[6:75]:
        observation = locations.resolve_paths(json.loads((archive / run_id / "batch-observation.json").read_text()))
        scope = observation.get("owned_cgroup")
        if scope is None or run.cgroup_state(Path(scope))["populated"] is not False:
            raise RuntimeError(f"live or unknown prior owned scope: {run_id}")
        identity = observation.get("runexec_identity")
        if identity and any_owned_group_member(identity):
            raise RuntimeError(f"live prior owned process: {run_id}")
    return report


def verify_second_archive(packet, frozen):
    if digest(SECOND_PACKET) != SECOND_PACKET_SHA256 or digest(SECOND_DRIVER) != SECOND_DRIVER_SHA256:
        raise RuntimeError("second continuation source drift")
    _, second_frozen = second.packet_and_selection(reconstruct=False)
    if second_frozen != frozen:
        raise RuntimeError("second continuation selection drift")
    root = Path(frozen["reference_job"]["root"])
    archive = root / "results-continuation-2"
    owned_directory(archive)
    actual = {}
    directories = []
    for path in archive.rglob("*"):
        if path.is_symlink() or path.stat().st_uid != os.getuid():
            raise RuntimeError(f"second archive linked or unowned: {path}")
        if path.is_file():
            actual[str(path.relative_to(archive))] = {"bytes": path.stat().st_size,
                                                       "sha256": digest(path)}
        elif path.is_dir():
            directories.append(str(path.relative_to(archive)))
        else:
            raise RuntimeError(f"unexpected second archive entry: {path}")
    if actual != packet["second_result_files"] or sorted(directories) != packet["second_result_dirs"]:
        raise RuntimeError("second archive files drift")
    if any(actual.get(name, {}).get("sha256") != sha for name, sha in SECOND_RESULT_SHA256.items()):
        raise RuntimeError("second incident ledger or summary drift")
    second.BENCH = Path(frozen["implementation"]["runner_files"][0]["path"]).parent
    report = second.audit(frozen, root)
    ids = [row["request"]["run_id"] for row in frozen["reference_job"]["requests"]]
    if (report["scheduled"] != ids[75:] or report["finished"] != ids[75:115] or
            report["reserved_unfinished"] != ids[115:116] or report["unstarted"] != ids[116:]):
        raise RuntimeError("second continuation partition drift")
    for run_id in ids[75:116]:
        observation = locations.resolve_paths(json.loads((archive / run_id / "batch-observation.json").read_text()))
        scope = observation.get("owned_cgroup")
        if scope is None or run.cgroup_state(Path(scope))["populated"] is not False:
            raise RuntimeError(f"live or unknown second owned scope: {run_id}")
        identity = observation.get("runexec_identity")
        if identity and any_owned_group_member(identity):
            raise RuntimeError(f"live second owned process: {run_id}")
    return report


def any_owned_group_member(identity):
    for candidate in Path("/proc").iterdir():
        if not candidate.name.isdecimal():
            continue
        member = proc_identity(int(candidate.name))
        if (member and member["pgid"] == identity["pgid"] and
                member["session_id"] == identity["session_id"] and
                member["start_ticks"] >= identity["start_ticks"]):
            return True
    return False


def owned_directory(path):
    if path.is_symlink() or not path.is_dir() or path.stat().st_uid != os.getuid():
        raise RuntimeError(f"unowned or linked directory: {path}")


def verify_prepared_inputs(frozen):
    job = frozen["reference_job"]
    root = Path(job["root"])
    owned_directory(root.parent)
    owned_directory(root)
    payloads = root / "payloads"
    cases = frozen["cases"]
    owned_directory(payloads)
    if any(path.is_symlink() or path.stat().st_uid != os.getuid() for path in payloads.rglob("*")):
        raise RuntimeError("payload tree is linked or unowned")
    for case in cases:
        target = payloads / case["identity"]
        verify_pin({"path": str(target), "bytes": case["bytes"], "sha256": case["sha256"]})
    run_root = root / "runs"
    owned_directory(run_root)
    for row in job["requests"]:
        req = row["request"]
        cwd = Path(req["cwd"])
        if cwd.parent != run_root or req["env"].get("TMPDIR") != str(cwd):
            raise RuntimeError("working directory drift")
        owned_directory(cwd)
        if any(cwd.iterdir()):
            raise RuntimeError(f"working directory occupied: {cwd}")
        if req["argv"][-1] != str(payloads / next(c["identity"] for c in cases if c["case_id"] == row["case_id"])):
            raise RuntimeError("original argv payload path drift")
        run.validate_request(req)
    return root


def verify_static_pins(packet, frozen):
    job = frozen["reference_job"]
    for pin in frozen["source"].values():
        verify_pin(pin)
    for pin in (job["affinity_shim"], job["outer_supervisor"], *all_comparator_pins(job)):
        verify_pin(pin)
    for pin in frozen["implementation"]["runner_files"]:
        verify_pin(pin)
    verify_runtime_pins(packet)
    for name in ("selection", "score", "locations"):
        key = name + "_py_sha256"
        name += ".py"
        if digest(HERE / name) != frozen["implementation"][key]:
            raise RuntimeError(f"{name} drift")
    if hashlib.sha256((BENCH / "run.py").read_bytes() + (BENCH / "exec_solver.py").read_bytes()).hexdigest() != job["adapter_sha256"]:
        raise RuntimeError("adapter revision drift")
    if BATCH_SECONDS != packet["limits"]["batch_elapsed_seconds"] or MIN_START_SECONDS != packet["limits"]["minimum_remaining_to_launch_seconds"]:
        raise RuntimeError("batch limit drift")


def preflight():
    packet, frozen = packet_and_selection()
    verify_static_pins(packet, frozen)
    root = verify_prepared_inputs(frozen)
    if os.path.lexists(root / RESULTS_NAME):
        raise RuntimeError("continuation result root already exists")
    if not shutil.which("runexec"):
        raise RuntimeError("runexec unavailable")
    env = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR",
                                           "XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS") if key in os.environ}
    host = run.cgroup_preflight(CORES, env)
    version = subprocess.run(["runexec", "--version"], stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, timeout=2, check=True).stdout.strip()
    if version != packet["runtime_pins"]["runexec_version"]:
        raise RuntimeError("BenchExec version drift")
    load = os.getloadavg()
    return {"packet": packet, "frozen": frozen, "root": root,
            "host": host, "runexec_version": version, "host_load": load,
            "effective_affinity": sorted(os.sched_getaffinity(0))}


def verify_runtime_pins(packet):
    runtime = packet["runtime_pins"]
    for key in ("python", "runexec", "taskset"):
        verify_pin(runtime[key])
    if (Path(sys.executable).resolve() != Path(runtime["python"]["path"]) or
            Path(shutil.which("runexec") or "").resolve() != Path(runtime["runexec"]["path"]) or
            Path(shutil.which("taskset") or "").resolve() != Path(runtime["taskset"]["path"])):
        raise RuntimeError("runtime executable path drift")
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        raise RuntimeError("pidfd ownership support unavailable")
    kernel = tuple(int(part) for part in os.uname().release.split(".")[:2])
    if kernel < (6, 9):
        raise RuntimeError("pidfd process-group signaling unavailable")


def verify_launch_pins(row, frozen, packet, packet_sha256):
    verify_v1_archive(packet, frozen)
    verify_prior_archive(packet, frozen)
    verify_second_archive(packet, frozen)
    job = frozen["reference_job"]
    req = row["request"]
    if (row["ordinal"] < FIRST_ORDINAL or row["ordinal"] > 272 or
            packet["request_ids"][row["ordinal"] - FIRST_ORDINAL] != req["run_id"] or
            req["output_dir"] != str(Path(job["root"]) / "results") or
            req["env"].get("TMPDIR") != req["cwd"] or
            Path(req["cwd"]).parent != Path(job["root"]) / "runs"):
        raise RuntimeError("continuation launch identity drift")
    owned_directory(Path(job["root"]).parent)
    verify_output_paths(req, Path(job["root"]))
    if any(Path(req["cwd"]).iterdir()):
        raise RuntimeError(f"working directory occupied: {req['cwd']}")
    run.validate_request(req)
    case = next(case for case in frozen["cases"] if case["case_id"] == row["case_id"])
    verify_pin({"path": row["request"]["argv"][-1], "bytes": case["bytes"],
                "sha256": case["sha256"]})
    for pin in comparator_pins(job["comparator_pins"][row["solver"]]):
        verify_pin(pin)
    verify_pin(job["affinity_shim"])
    for pin in frozen["implementation"]["runner_files"]:
        verify_pin(pin)
    verify_runtime_pins(packet)
    if (digest(__file__) != packet["driver_sha256"] or
            digest(selection.FROZEN) != SELECTION_SHA256 or digest(PACKET) != packet_sha256 or
            digest(HERE / "selection.py") != frozen["implementation"]["selection_py_sha256"] or
            hashlib.sha256((BENCH / "run.py").read_bytes() +
                            (BENCH / "exec_solver.py").read_bytes()).hexdigest() != job["adapter_sha256"]):
        raise RuntimeError("execution pin changed during batch")


def verify_output_paths(req, root):
    for path in (root, Path(req["cwd"]).parent, Path(req["cwd"]),
                 root / RESULTS_NAME, root / RESULTS_NAME / "requests",
                 root / RESULTS_NAME / "adapter-stdout"):
        owned_directory(path)


def append_fsync(path, row):
    created = not path.exists()
    with path.open("a") as output:
        output.write(json.dumps(row, sort_keys=True) + "\n")
        output.flush()
        os.fsync(output.fileno())
    if created:
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)


def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def durable_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("x") as output:
        json.dump(value, output, indent=2, sort_keys=True)
        output.write("\n")
        output.flush()
        os.fsync(output.fileno())
    temporary.replace(path)
    fsync_directory(path.parent)


def sync_artifacts(job_dir, stdout_path, stderr_path):
    for path in (stdout_path, stderr_path, *job_dir.iterdir()):
        if path.is_file():
            with path.open("rb") as source:
                os.fsync(source.fileno())
    fsync_directory(job_dir)
    fsync_directory(stdout_path.parent)


def ledger_rows(path):
    if not path.exists():
        return []
    with path.open() as source:
        return [json.loads(line) for line in source if line.strip()]


def audit(frozen, root):
    rows = frozen["reference_job"]["requests"][FIRST_ORDINAL - 1:]
    ids = [row["request"]["run_id"] for row in rows]
    result_root = root / RESULTS_NAME
    if os.path.lexists(result_root):
        owned_directory(result_root)
        for path in result_root.rglob("*"):
            if path.is_symlink() or path.stat().st_uid != os.getuid():
                raise RuntimeError(f"linked or unowned continuation artifact: {path}")
    ledger = ledger_rows(result_root / "attempts.jsonl")
    start = result_root / "batch-start.json"
    if os.path.lexists(result_root) and not start.is_file():
        raise RuntimeError("continuation output without batch start")
    if start.is_file():
        header = locations.resolve_paths(json.loads(start.read_text()))
        if (header.get("selection_sha256") != SELECTION_SHA256 or
                header.get("packet_sha256") != digest(PACKET) or
                header.get("driver_sha256") != digest(__file__)):
            raise RuntimeError("batch pin contradiction")
    reserved = []
    finished = []
    for entry in ledger:
        if entry.get("state") == "reserved":
            if (len(finished) != len(reserved) or len(reserved) == len(ids) or
                    entry.get("run_id") != ids[len(reserved)] or
                    entry.get("ordinal") != len(reserved) + FIRST_ORDINAL):
                raise RuntimeError("reservation order or identity contradiction")
            reserved.append(entry["run_id"])
        elif entry.get("state") == "finished":
            if (entry.get("run_id") not in reserved or entry["run_id"] in finished or
                    entry.get("ordinal") != len(finished) + FIRST_ORDINAL):
                raise RuntimeError("finish without unique reservation")
            finished.append(entry["run_id"])
        else:
            raise RuntimeError("invalid ledger state")
    if finished != reserved[:len(finished)]:
        raise RuntimeError("finished entries not an ordered prefix")
    if os.path.lexists(result_root):
        cleanup_marker = result_root / ".cleanup-failed"
        if cleanup_marker.exists() and (not reserved or reserved[-1] in finished or
                                        cleanup_marker.read_text() != reserved[-1] + "\n"):
            raise RuntimeError("contradictory continuation cleanup marker")
        allowed = {"batch-start.json", "batch-summary.json", "attempts.jsonl",
                   "requests", "adapter-stdout", *reserved}
        if cleanup_marker.exists():
            allowed.add(cleanup_marker.name)
        if {path.name for path in result_root.iterdir()} - allowed:
            raise RuntimeError("unexpected continuation output")
        for folder, suffixes in (("requests", (".original.json", ".effective.json")),
                                 ("adapter-stdout", (".stdout", ".stderr"))):
            directory = result_root / folder
            owned_directory(directory)
            permitted = {run_id + suffix for run_id in reserved for suffix in suffixes}
            if {path.name for path in directory.iterdir()} - permitted:
                raise RuntimeError(f"unexpected continuation {folder} artifact")
    row_by_id = {row["request"]["run_id"]: row for row in rows}
    for run_id in finished:
        job_dir = root / RESULTS_NAME / run_id
        expected_job_files = {path.name for path in artifact_paths(root, run_id).values()
                              if path.parent == job_dir} | {"batch-observation.json"}
        if {path.name for path in job_dir.iterdir()} != expected_job_files:
            raise RuntimeError(f"finished row artifact set drift: {run_id}")
        if (not (job_dir / "batch-observation.json").is_file() or
                any(not path.is_file() for path in artifact_paths(root, run_id).values())):
            raise RuntimeError(f"finished row missing artifacts: {run_id}")
        observation = locations.resolve_paths(json.loads((job_dir / "batch-observation.json").read_text()))
        result = locations.resolve_paths(json.loads((job_dir / "result.json").read_text()))
        affinity = locations.resolve_paths(json.loads((job_dir / "comparator-affinity.json").read_text()))
        if (not observation.get("valid_envelope") or not envelope_valid(
                row_by_id[run_id], root, frozen["reference_job"], observation, result, affinity) or
                observation.get("artifact_sha256") != artifact_hashes(root, run_id)):
            raise RuntimeError(f"finished row contradicts observation: {run_id}")
    for row in rows[:len(reserved)]:
        run_id = row["request"]["run_id"]
        request = root / RESULTS_NAME / "requests" / f"{run_id}.original.json"
        effective = root / RESULTS_NAME / "requests" / f"{run_id}.effective.json"
        if not request.is_file() or locations.resolve_paths(json.loads(request.read_text())) != row["request"]:
            raise RuntimeError(f"reserved original request contradiction: {run_id}")
        if not effective.is_file() or locations.resolve_paths(json.loads(effective.read_text())) != effective_request(
                row["request"], root, frozen["reference_job"]):
            raise RuntimeError(f"reserved effective request contradiction: {run_id}")
    for run_id in ids[len(reserved):]:
        if (os.path.lexists(result_root / run_id) or
                os.path.lexists(result_root / "requests" / f"{run_id}.original.json") or
                os.path.lexists(result_root / "requests" / f"{run_id}.effective.json") or
                os.path.lexists(result_root / "adapter-stdout" / f"{run_id}.stdout") or
                os.path.lexists(result_root / "adapter-stdout" / f"{run_id}.stderr")):
            raise RuntimeError(f"unreserved output exists: {run_id}")
    report = {"scheduled": ids, "finished": finished,
              "reserved_unfinished": reserved[len(finished):], "unstarted": ids[len(reserved):]}
    summary = result_root / "batch-summary.json"
    if summary.is_file():
        saved = locations.resolve_paths(json.loads(summary.read_text()))
        if any(saved.get(key) != value for key, value in report.items()):
            raise RuntimeError("continuation summary partition contradiction")
    return report


def joint_audit(packet, frozen):
    v1_report = verify_v1_archive(packet, frozen)
    prior_report = verify_prior_archive(packet, frozen)
    second_report = verify_second_archive(packet, frozen)
    continuation = audit(frozen, Path(frozen["reference_job"]["root"]))
    ids = v1_report["scheduled"]
    partition = (v1_report["finished"] + v1_report["reserved_unfinished"] +
                 prior_report["finished"] + prior_report["reserved_unfinished"] +
                 second_report["finished"] + second_report["reserved_unfinished"] +
                 continuation["finished"] + continuation["reserved_unfinished"] +
                 continuation["unstarted"])
    if partition != ids or len(set(partition)) != 272:
        raise RuntimeError("joint reference partition contradiction")
    return {"scheduled": ids, "v1_finished": v1_report["finished"],
            "v1_reserved_unfinished": v1_report["reserved_unfinished"],
            "prior_finished": prior_report["finished"],
            "prior_reserved_unfinished": prior_report["reserved_unfinished"],
            "second_finished": second_report["finished"],
            "second_reserved_unfinished": second_report["reserved_unfinished"],
            "continuation_finished": continuation["finished"],
            "continuation_reserved_unfinished": continuation["reserved_unfinished"],
            "unstarted": continuation["unstarted"]}


def direct_children(pid):
    try:
        return [int(value) for value in Path(f"/proc/{pid}/task/{pid}/children").read_text().split()]
    except OSError as exc:
        if (exc.errno == errno.ESRCH or
                exc.errno in (errno.ENOENT, errno.ENODEV) and
                definitely_absent(Path(f"/proc/{pid}"))):
            return []
        raise


def definitely_absent(path):
    try:
        path.stat()
        return False
    except (FileNotFoundError, NotADirectoryError):
        return True


def proc_membership(pid):
    path = Path(f"/proc/{pid}/cgroup")
    try:
        return path.read_text()
    except OSError as exc:
        if exc.errno == errno.ESRCH:
            return None
        if (exc.errno in (errno.ENOENT, errno.ENODEV) and
                definitely_absent(Path(f"/proc/{pid}"))):
            return None
        raise


def marker_scope(marker, runexec_identity, previous_scope):
    try:
        identity = marker.lstat()
    except FileNotFoundError:
        return None, None
    if not stat.S_ISREG(identity.st_mode) or identity.st_uid != os.getuid():
        raise RuntimeError(f"unowned or nonregular scope marker: {marker}")
    try:
        value = locations.resolve_paths(json.loads(marker.read_text()))
    except (FileNotFoundError, ValueError):
        return None, None
    if (not isinstance(value, dict) or type(value.get("pid")) is not int or
            value["pid"] <= 0 or type(value.get("membership")) is not str):
        return None, None
    scope = run.scope_from_membership(value["membership"])
    if scope is None:
        return None, None
    live = proc_identity(value["pid"], require_live=True)
    if live is not None and runexec_identity is not None and (
            live["parent_pid"] != runexec_identity["pid"] or
            live["pgid"] != live["pid"] or
            live["session_id"] != runexec_identity["session_id"] or
            live["start_ticks"] < runexec_identity["start_ticks"]):
        raise RuntimeError("scope marker PID outside captured runner child")
    runner_live = None
    if runexec_identity is not None:
        expected_runner = {key: item for key, item in runexec_identity.items()
                           if key != "pidfd"}
        runner_live = proc_identity(runexec_identity["pid"], require_live=True)
        if runner_live is not None:
            if runner_live != expected_runner:
                raise RuntimeError("captured runner PID identity changed")
            runner_membership = proc_membership(runexec_identity["pid"])
            if runner_membership is not None and run.scope_from_membership(runner_membership) != scope:
                raise RuntimeError("runner and shim scope memberships differ")
            if proc_identity(runexec_identity["pid"], require_live=True) != runner_live:
                runner_live = None
            elif runner_membership is None:
                runner_live = None
    if previous_scope is None:
        if live is None or runner_live is None:
            return None, None
        membership = proc_membership(value["pid"])
        if membership is None:
            return None, None
        if membership != value["membership"]:
            raise RuntimeError("scope marker membership differs from live process")
        if proc_identity(value["pid"], require_live=True) != live:
            return None, None
    return scope, {"pid": value["pid"], "membership": value["membership"]}


def scope_for(pid, marker, runexec_identity=None, previous_scope=None):
    child_scope = None
    for child in direct_children(pid):
        membership = proc_membership(child)
        if membership is None:
            continue
        candidate = run.scope_from_membership(membership)
        if candidate is not None:
            if child_scope is not None and candidate != child_scope:
                raise RuntimeError("discovered runner scopes differ")
            child_scope = candidate
    marked_scope, marker_evidence = marker_scope(marker, runexec_identity,
                                                 previous_scope or child_scope)
    if child_scope is not None and marked_scope is not None and child_scope != marked_scope:
        raise RuntimeError("runner and shim scopes differ")
    return child_scope or marked_scope, marker_evidence


def owned_threads(scope):
    if scope is None:
        return []
    try:
        identity = scope.lstat()
    except OSError as exc:
        state = run.cgroup_state(scope)
        if exc.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
            return []
        exc.add_note(f"owned_threads stat scope={scope} state={state}")
        raise
    if not stat.S_ISDIR(identity.st_mode):
        raise RuntimeError(f"linked or non-directory owned scope: {scope}")

    def disappeared_child(exc, child, failed_path):
        if (exc.errno not in (errno.ENOENT, errno.ENODEV) or
                exc.filename is None or Path(exc.filename) != failed_path):
            return False
        try:
            child.lstat()
        except FileNotFoundError:
            pass
        else:
            return False
        try:
            current = scope.lstat()
        except OSError as root_exc:
            state = run.cgroup_state(scope)
            if root_exc.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
                return None
            root_exc.add_note(f"owned_threads stat scope={scope} state={state}")
            raise
        if (not stat.S_ISDIR(current.st_mode) or
                (current.st_dev, current.st_ino) != (identity.st_dev, identity.st_ino)):
            raise RuntimeError(f"owned scope identity changed: {scope}")
        try:
            events = [line.split() for line in (scope / "cgroup.events").read_text().splitlines()]
            (scope / "cgroup.threads").read_text()
        except OSError as root_exc:
            state = run.cgroup_state(scope)
            if root_exc.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
                return None
            root_exc.add_note(f"owned_threads read scope={scope} state={state}")
            raise
        if (any(len(line) != 2 for line in events) or
                len(dict(events)) != len(events) or
                dict(events).get("populated") not in ("0", "1")):
            raise RuntimeError(f"owned scope events unreadable: {scope}")
        return True

    for attempt in range(MAX_CHILD_SCAN_RETRIES + 1):
        threads = set()
        pending = [scope]
        vanished = None
        while pending:
            current = pending.pop()
            try:
                entries = os.scandir(current)
            except OSError as exc:
                if current != scope:
                    lost = disappeared_child(exc, current, current)
                    if lost is None:
                        return []
                    if lost:
                        vanished = exc
                        break
                state = run.cgroup_state(scope)
                if current == scope and exc.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
                    return []
                exc.add_note(f"owned_threads scandir path={current} scope={scope} state={state}")
                raise
            with entries:
                for entry in entries:
                    if entry.is_symlink():
                        raise RuntimeError(f"linked cgroup entry: {entry.path}")
                    if entry.is_dir(follow_symlinks=False):
                        pending.append(Path(entry.path))
                    elif entry.name == "cgroup.threads":
                        try:
                            lines = Path(entry.path).read_text().splitlines()
                        except OSError as exc:
                            if current != scope:
                                lost = disappeared_child(exc, current, Path(entry.path))
                                if lost is None:
                                    return []
                                if lost:
                                    vanished = exc
                                    break
                            state = run.cgroup_state(scope)
                            if current == scope and exc.errno in (errno.ENOENT, errno.ENODEV) and state["populated"] is False:
                                return []
                            exc.add_note(f"owned_threads read path={entry.path} scope={scope} state={state}")
                            raise
                        if any(not tid.isdecimal() or int(tid) <= 0 for tid in lines):
                            raise ValueError(f"malformed cgroup.threads: {entry.path}")
                        threads.update(int(tid) for tid in lines)
                    elif entry.name.startswith("benchmark_"):
                        raise RuntimeError(f"unidentified benchmark cgroup entry: {entry.path}")
                if vanished is not None:
                    break
        if vanished is None:
            return sorted(threads)
        if attempt == MAX_CHILD_SCAN_RETRIES:
            vanished.add_note(f"owned_threads child disappeared through {MAX_CHILD_SCAN_RETRIES + 1} scans")
            raise vanished


def thread_affinity(tid, scope):
    try:
        return sorted(os.sched_getaffinity(tid))
    except OSError as exc:
        if (exc.errno in (errno.ENOENT, errno.ENODEV, errno.ESRCH) and
                definitely_absent(Path(f"/proc/{tid}"))):
            return None
        if exc.errno in (errno.ENOENT, errno.ENODEV) and run.cgroup_state(scope)["populated"] is False:
            return None
        raise


def sample_live_scope(scope, samples):
    if scope is None:
        return True
    for tid in owned_threads(scope):
        affinity = thread_affinity(tid, scope)
        if affinity is None:
            continue
        if affinity != CORES:
            return False
        if len(samples) < 32:
            samples.append({"tid": tid, "affinity": affinity})
    return True


def accept_scope_sample(previous_scope, candidate, samples):
    if candidate is not None and previous_scope is not None and candidate != previous_scope:
        return previous_scope, "scope_changed"
    scope = candidate or previous_scope
    if not sample_live_scope(scope, samples):
        return scope, "invalid_affinity"
    return scope, None


def proc_identity(pid, require_live=False):
    try:
        raw = Path(f"/proc/{pid}/stat").read_text()
        fields = raw[raw.rfind(") ") + 2:].split()
        if (int(raw.split(" (", 1)[0]) != pid or len(fields) < 20 or
                require_live and fields[0] in ("Z", "X", "x")):
            return None
        return {"pid": pid, "parent_pid": int(fields[1]), "pgid": int(fields[2]),
                "session_id": int(fields[3]), "start_ticks": int(fields[19])}
    except (FileNotFoundError, ValueError, IndexError):
        return None
    except OSError as exc:
        if (exc.errno == errno.ESRCH or
                exc.errno in (errno.ENOENT, errno.ENODEV) and
                definitely_absent(Path(f"/proc/{pid}"))):
            return None
        raise


def matching_runexec_child(pid, job_dir):
    try:
        argv = [os.fsdecode(value) for value in Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0") if value]
    except OSError as exc:
        if (exc.errno == errno.ESRCH or
                exc.errno in (errno.ENOENT, errno.ENODEV) and
                definitely_absent(Path(f"/proc/{pid}"))):
            return False
        raise
    return ("--no-container" in argv and "--output" in argv and
            argv.index("--output") + 1 < len(argv) and
            argv[argv.index("--output") + 1] == str(job_dir / "tool.output"))


def capture_runexec(process, job_dir, current):
    if current is not None:
        return current
    for pid in direct_children(process.pid):
        if not matching_runexec_child(pid, job_dir):
            continue
        before = proc_identity(pid)
        if (before is None or before["parent_pid"] != process.pid or
                before["pgid"] != pid or before["session_id"] != pid):
            continue
        try:
            pidfd = os.pidfd_open(pid)
        except ProcessLookupError:
            continue
        after = proc_identity(pid)
        if after != before or pid not in direct_children(process.pid):
            os.close(pidfd)
            continue
        return {**before, "pidfd": pidfd}
    return None


def capture_adapter(process):
    before = proc_identity(process.pid)
    if (before is None or before["parent_pid"] != os.getpid() or
            before["pgid"] != process.pid or before["session_id"] != process.pid):
        return None
    try:
        pidfd = os.pidfd_open(process.pid)
    except ProcessLookupError:
        return None
    if proc_identity(process.pid) != before:
        os.close(pidfd)
        return None
    return {**before, "pidfd": pidfd}


def owned_group_alive(identity):
    if identity is None:
        return None
    try:
        signal.pidfd_send_signal(identity["pidfd"], 0, None, PIDFD_SIGNAL_PROCESS_GROUP)
        return True
    except ProcessLookupError:
        return False


def signal_owned_group(identity, signum, errors):
    if identity is None:
        return
    try:
        signal.pidfd_send_signal(identity["pidfd"], signum, None, PIDFD_SIGNAL_PROCESS_GROUP)
    except ProcessLookupError:
        pass
    except OSError as exc:
        errors.append(f"owned group signal failed: {exc}")


def stop_owned(process, scope, runexec_identity=None, adapter_identity=None):
    started = time.monotonic()
    until = started + CLEANUP_SECONDS
    errors = []
    try:
        error = run.kill_owned_scope(scope)
    except OSError as exc:
        error = f"cgroup kill failed: {exc}"
    if error:
        errors.append(error)
    for sig in (signal.SIGTERM, signal.SIGKILL):
        if owned_group_alive(runexec_identity):
            signal_owned_group(runexec_identity, sig, errors)
        if owned_group_alive(adapter_identity):
            signal_owned_group(adapter_identity, sig, errors)
        if sig == signal.SIGTERM:
            grace = min(until, time.monotonic() + 0.25)
            while time.monotonic() < grace:
                if (process.poll() is not None and not owned_group_alive(adapter_identity) and
                        not owned_group_alive(runexec_identity)):
                    break
                time.sleep(min(POLL_SECONDS, max(0, grace - time.monotonic())))
    try:
        process.wait(timeout=max(0, until - time.monotonic()))
    except subprocess.TimeoutExpired:
        errors.append("adapter not reaped")
    state = run.cgroup_state(scope)
    child_group_alive = owned_group_alive(runexec_identity)
    adapter_group_alive = owned_group_alive(adapter_identity)
    failed = (process.poll() is None or adapter_group_alive is True or child_group_alive is True or
              (scope is None and runexec_identity is None) or state["populated"] is not False or
              bool(state["pids"]) or bool(errors) or scope is None or
              time.monotonic() > until)
    return {"cgroup_after_cleanup": state, "cleanup_errors": errors,
            "runexec_group_after_cleanup": child_group_alive,
            "adapter_group_after_cleanup": adapter_group_alive,
            "cleanup_elapsed_seconds": time.monotonic() - started, "cleanup_failed": failed}


def classify(result, observation):
    if observation["outer_interruption"] or observation["cleanup"]["cleanup_failed"]:
        return "stop"
    supervisor = result.get("supervisor", {})
    outcome = result.get("outcome", {})
    metrics = outcome.get("metrics", {})
    if (result.get("error") or supervisor.get("supervisor_error") or
            supervisor.get("cleanup_failed") or supervisor.get("supervisor_deadline_hit") or
            supervisor.get("interrupted") or supervisor.get("cleanup_intervened") or
            not outcome.get("accounting_valid") or not outcome.get("tool_output_header_valid") or
            not all(metrics.get(key, {}).get("available") for key in ("cpu", "wall", "peak_memory")) or
            outcome.get("execution_status") not in ("completed", "protocol_error", "timeout", "memout", "crash")):
        return "stop"
    if outcome["execution_status"] == "completed" and not outcome.get("valid_completed_run"):
        return "stop"
    return "continue"


def effective_request(req, root, job):
    marker = root / RESULTS_NAME / req["run_id"] / "comparator-affinity.json"
    return {**req, "output_dir": str(root / RESULTS_NAME), "argv": [sys.executable, job["affinity_shim"]["path"],
                             str(marker), ",".join(map(str, CORES)), *req["argv"]]}


def artifact_paths(root, run_id):
    job_dir = root / RESULTS_NAME / run_id
    return {
        "request": job_dir / "request.json",
        "runner_stdout": job_dir / "runner.stdout",
        "runner_stderr": job_dir / "runner.stderr",
        "runner_identity": job_dir / "runner.identity",
        "tool_output": job_dir / "tool.output",
        "tool_cgroup": job_dir / "tool.cgroup",
        "result": job_dir / "result.json",
        "affinity": job_dir / "comparator-affinity.json",
        "adapter_stdout": root / RESULTS_NAME / "adapter-stdout" / f"{run_id}.stdout",
        "adapter_stderr": root / RESULTS_NAME / "adapter-stdout" / f"{run_id}.stderr",
    }


def artifact_hashes(root, run_id):
    return {key: digest(path) for key, path in artifact_paths(root, run_id).items()}


def read_adapter_json(path):
    if not os.path.lexists(path):
        return None, {"path": str(path), "operation": "read_json",
                      "type": "MissingArtifact", "errno": None, "message": "artifact absent"}
    try:
        if path.is_symlink():
            raise RuntimeError("linked adapter artifact")
        value = locations.resolve_paths(json.loads(path.read_text()))
        if not isinstance(value, dict):
            raise ValueError("adapter artifact must be an object")
        return value, None
    except (OSError, ValueError, RuntimeError) as exc:
        return None, artifact_failure(path, "decode_json", exc)


def artifact_failure(path, operation, exc):
    return {"path": str(path), "operation": operation, "type": type(exc).__name__,
            "errno": exc.errno if isinstance(exc, OSError) else None,
            "message": str(exc)}


def final_scope_candidate(pid, marker, runexec_identity, scope, interruption):
    try:
        candidate, evidence = scope_for(pid, marker, runexec_identity, scope)
        return candidate, evidence, None
    except Exception as exc:
        if interruption is None:
            raise
        return None, None, artifact_failure(marker, "post_interruption_scope", exc)


def final_runexec_identity(process, job_dir, current, interruption):
    try:
        return capture_runexec(process, job_dir, current), None
    except Exception as exc:
        if interruption is None:
            raise
        return current, artifact_failure(job_dir / "runner.identity", "post_interruption_runner", exc)


def envelope_valid(row, root, job, observation, result, affinity):
    req = row["request"]
    run_id = req["run_id"]
    job_dir = root / RESULTS_NAME / run_id
    effective = effective_request(req, root, job)
    supervisor = result.get("supervisor", {})
    outcome = result.get("outcome", {})
    scope = observation.get("owned_cgroup")
    marker_evidence = observation.get("scope_marker")
    cleanup = observation.get("cleanup", {})
    if (observation.get("run_id") != run_id or observation.get("ordinal") != row["ordinal"] or
            observation.get("original_request") != req or
            observation.get("effective_request") != effective or
            observation.get("result_path") != str(job_dir / "result.json") or
            observation.get("outer_interruption") is not None or
            observation.get("adapter_returncode") != (0 if outcome.get("valid_completed_run") else 1) or
            not scope or not marker_evidence or not observation.get("affinity_samples") or
            cleanup.get("cleanup_failed") is not False or cleanup.get("cleanup_errors") or
            cleanup.get("cgroup_after_cleanup", {}).get("populated") is not False or
            cleanup["cgroup_after_cleanup"].get("pids") or
            cleanup["cgroup_after_cleanup"].get("path") != scope or
            cleanup.get("runexec_group_after_cleanup") is True or
            cleanup.get("adapter_group_after_cleanup") is True or
            not observation.get("affinity_ok") or
            result.get("run_id") != run_id or
            result.get("adapter_revision_sha256") != job["adapter_sha256"] or
            result.get("solver_argv") != effective["argv"] or result.get("solver_env") != effective["env"] or
            supervisor.get("owned_cgroup") != scope or
            supervisor.get("cgroup_identity_source") not in ("runexec", "solver shim") or
            supervisor.get("survivor_process_group") is not None or supervisor.get("cleanup_errors") or
            supervisor.get("cgroup_after_cleanup", {}).get("populated") is not False or
            supervisor["cgroup_after_cleanup"].get("pids") or
            supervisor["cgroup_after_cleanup"].get("path") != scope or
            affinity.get("expected_affinity") != CORES or affinity.get("observed_affinity") != CORES or
            affinity.get("comparator_argv") != req["argv"] or
            affinity.get("pid") != marker_evidence["pid"] or
            affinity.get("cgroup") != marker_evidence["membership"] or
            run.scope_from_membership(affinity.get("cgroup", "")) != Path(scope) or
            any(sample.get("affinity") != CORES for sample in observation.get("affinity_samples", [])) or
            classify(result, observation) != "continue"):
        return False
    try:
        if any(path.is_symlink() or not path.is_file()
               for path in artifact_paths(root, run_id).values()):
            return False
        tool_marker = locations.resolve_paths(json.loads((job_dir / "tool.cgroup").read_text()))
        if (not isinstance(tool_marker, dict) or type(tool_marker.get("pid")) is not int or
                tool_marker.get("pid") != marker_evidence["pid"] or
                tool_marker.get("membership") != marker_evidence["membership"]):
            return False
        if locations.resolve_paths(json.loads((job_dir / "request.json").read_text())) != effective:
            return False
        launch_argv = [sys.executable, str(BENCH / "exec_solver.py"), str(job_dir / "request.json")]
        parsed = run.parse_result((job_dir / "runner.stdout").read_bytes(),
                                  supervisor["runner_returncode"],
                                  (job_dir / "tool.output").read_bytes(), launch_argv)
        return parsed == outcome
    except (OSError, ValueError, KeyError, TypeError):
        return False


def execute_one(row, root, deadline, job, adapter_path=None):
    req = row["request"]
    run_id = req["run_id"]
    result_root = root / RESULTS_NAME
    job_dir = result_root / run_id
    if (row["ordinal"] < FIRST_ORDINAL or
            any(entry.get("run_id") == run_id for entry in ledger_rows(root / "results" / "attempts.jsonl")) or
            any(entry.get("run_id") == run_id for entry in ledger_rows(root / "results-continuation" / "attempts.jsonl")) or
            any(entry.get("run_id") == run_id for entry in ledger_rows(root / "results-continuation-2" / "attempts.jsonl")) or
            os.path.lexists(job_dir) or any(entry.get("run_id") == run_id for entry in ledger_rows(result_root / "attempts.jsonl"))):
        raise RuntimeError(f"spent run ID: {run_id}")
    verify_output_paths(req, root)
    marker = job_dir / "comparator-affinity.json"
    effective = effective_request(req, root, job)
    requests_dir = result_root / "requests"
    durable_json(requests_dir / f"{run_id}.original.json", req)
    durable_json(requests_dir / f"{run_id}.effective.json", effective)
    append_fsync(result_root / "attempts.jsonl", {"state": "reserved", "run_id": run_id,
                                              "ordinal": row["ordinal"], "monotonic": time.monotonic()})
    stdout_path = result_root / "adapter-stdout" / f"{run_id}.stdout"
    stderr_path = result_root / "adapter-stdout" / f"{run_id}.stderr"
    scope = None
    scope_marker = None
    process = None
    interruption = None
    affinity_samples = []
    cleanup = None
    state = None
    runexec_identity = None
    adapter_identity = None
    started = None
    failure_detail = None
    secondary_errors = []
    try:
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            started = time.monotonic()
            if deadline - started < MIN_START_SECONDS:
                raise BatchBudgetBeforeLaunch
            process = subprocess.Popen([sys.executable, str(adapter_path or BENCH / "run.py"),
                                        str(requests_dir / f"{run_id}.effective.json")],
                                       stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                       start_new_session=True)
            adapter_identity = capture_adapter(process)
            launch = None
            while process.poll() is None:
                runexec_identity = capture_runexec(process, job_dir, runexec_identity)
                candidate, evidence = scope_for(process.pid, job_dir / "tool.cgroup",
                                                runexec_identity, scope)
                scope, interruption = accept_scope_sample(scope, candidate, affinity_samples)
                if interruption:
                    break
                if evidence is not None:
                    if scope_marker is not None and evidence != scope_marker:
                        interruption = "scope_marker_changed"
                        break
                    scope_marker = evidence
                identity = job_dir / "runner.identity"
                if launch is None and identity.exists():
                    launch = locations.resolve_paths(json.loads(identity.read_text()))["launched_monotonic"]
                now = time.monotonic()
                if now >= deadline - CLEANUP_SECONDS:
                    interruption = "batch_deadline"
                elif launch is None and now - started >= STARTUP_SECONDS:
                    interruption = "startup_deadline"
                elif now - started >= OUTER_SECONDS:
                    interruption = "outer_deadline"
                if interruption:
                    break
                time.sleep(POLL_SECONDS)
            runexec_identity, secondary = final_runexec_identity(
                process, job_dir, runexec_identity, interruption)
            if secondary is not None:
                secondary_errors.append(secondary)
            if interruption is None or scope is None:
                candidate, evidence, secondary = final_scope_candidate(
                    process.pid, job_dir / "tool.cgroup", runexec_identity, scope, interruption)
                if secondary is not None:
                    secondary_errors.append(secondary)
                if candidate is not None:
                    if scope is not None and candidate != scope:
                        interruption = "scope_changed"
                    else:
                        scope = candidate
                if evidence is not None:
                    if scope_marker is not None and evidence != scope_marker:
                        if interruption is None:
                            interruption = "scope_marker_changed"
                    else:
                        scope_marker = evidence
            if not interruption and time.monotonic() - started >= OUTER_SECONDS:
                interruption = "outer_deadline"
            state = run.cgroup_state(scope)
            if (interruption or process.poll() is None or state["populated"] is not False or
                    owned_group_alive(runexec_identity) or owned_group_alive(adapter_identity)):
                cleanup = stop_owned(process, scope, runexec_identity, adapter_identity)
            else:
                cleanup = {"cgroup_after_cleanup": state, "cleanup_errors": [],
                           "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                           "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                           "cleanup_elapsed_seconds": 0.0, "cleanup_failed": scope is None}
    except BatchBudgetBeforeLaunch:
        interruption = "batch_budget_before_launch"
    except BaseException as exc:
        interruption = f"driver_error:{type(exc).__name__}:{exc}"
        failure_detail = {"type": type(exc).__name__, "message": str(exc),
                          "errno": exc.errno if isinstance(exc, OSError) else None,
                          "filename": exc.filename if isinstance(exc, OSError) else None,
                          "notes": getattr(exc, "__notes__", []),
                          "owned_cgroup_at_failure": run.cgroup_state(scope),
                          "frames": [{"file": frame.filename, "line": frame.lineno,
                                      "function": frame.name}
                                     for frame in traceback.extract_tb(exc.__traceback__)]}
        if process is not None and cleanup is None:
            capture_error = None
            try:
                runexec_identity = capture_runexec(process, job_dir, runexec_identity)
            except BaseException as capture_exc:
                capture_error = f"identity capture failed: {type(capture_exc).__name__}: {capture_exc}"
            try:
                cleanup = stop_owned(process, scope, runexec_identity, adapter_identity)
            except BaseException as cleanup_exc:
                cleanup = {"cgroup_after_cleanup": run.cgroup_state(scope),
                           "cleanup_errors": [f"{type(cleanup_exc).__name__}: {cleanup_exc}"],
                           "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                           "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                           "cleanup_elapsed_seconds": None, "cleanup_failed": True}
            if capture_error:
                cleanup["cleanup_errors"].append(capture_error)
                cleanup["cleanup_failed"] = True
    if cleanup is None:
        cleanup = {"cgroup_after_cleanup": run.cgroup_state(scope), "cleanup_errors": ["no process"],
                   "runexec_group_after_cleanup": owned_group_alive(runexec_identity),
                   "adapter_group_after_cleanup": owned_group_alive(adapter_identity),
                   "cleanup_elapsed_seconds": 0.0, "cleanup_failed": True}
    result_path = job_dir / "result.json"
    result, result_error = read_adapter_json(result_path)
    affinity, affinity_error = read_adapter_json(marker)
    artifact_errors = [error for error in (result_error, affinity_error) if error] + secondary_errors
    if artifact_errors and interruption is None:
        interruption = "adapter_artifact_error"
    result = result or {}
    try:
        affinity_ok = (affinity is not None and affinity.get("expected_affinity") == CORES and
                       affinity.get("observed_affinity") == CORES and
                       affinity.get("comparator_argv") == req["argv"] and
                       scope_marker is not None and affinity.get("pid") == scope_marker["pid"] and
                       affinity.get("cgroup") == scope_marker["membership"] and
                       run.scope_from_membership(affinity.get("cgroup", "")) == scope)
    except Exception as exc:
        affinity_ok = False
        artifact_errors.append(artifact_failure(marker, "validate_affinity", exc))
    observation = {"run_id": run_id, "ordinal": row["ordinal"],
                   "original_request": req, "effective_request": effective,
                   "adapter_returncode": process.returncode if process else None,
                   "outer_interruption": interruption, "owned_cgroup": str(scope) if scope else None,
                   "scope_marker": scope_marker,
                   "runexec_identity": ({key: value for key, value in runexec_identity.items()
                                         if key != "pidfd"} if runexec_identity else None),
                   "cleanup": cleanup, "affinity_ok": affinity_ok,
                   "affinity_samples": affinity_samples,
                   "driver_failure": failure_detail,
                   "artifact_errors": artifact_errors,
                   "cgroup_pre_cleanup": state if process else None,
                   "result_path": str(result_path) if result and not result_error else None}
    try:
        observation["valid_envelope"] = envelope_valid(row, root, job, observation, result, affinity or {})
    except Exception as exc:
        artifact_errors.append(artifact_failure(result_path, "validate_envelope", exc))
        observation["valid_envelope"] = False
    if artifact_errors and observation["outer_interruption"] is None:
        observation["outer_interruption"] = "adapter_artifact_error"
    if observation["valid_envelope"]:
        try:
            observation["artifact_sha256"] = artifact_hashes(root, run_id)
        except Exception as exc:
            artifact_errors.append(artifact_failure(job_dir, "hash_artifacts", exc))
            observation["outer_interruption"] = "adapter_artifact_error"
            observation["valid_envelope"] = False
    job_dir.mkdir(mode=0o700, exist_ok=True)
    durable_json(job_dir / "batch-observation.json", observation)
    sync_artifacts(job_dir, stdout_path, stderr_path)
    if observation["valid_envelope"]:
        append_fsync(result_root / "attempts.jsonl", {"state": "finished", "run_id": run_id,
                                                  "ordinal": row["ordinal"], "monotonic": time.monotonic()})
    if runexec_identity is not None:
        os.close(runexec_identity["pidfd"])
    if adapter_identity is not None:
        os.close(adapter_identity["pidfd"])
    return observation


def execute(preflight_result):
    frozen = preflight_result["frozen"]
    root = preflight_result["root"]
    result_root = root / RESULTS_NAME
    verify_v1_archive(preflight_result["packet"], frozen)
    verify_prior_archive(preflight_result["packet"], frozen)
    verify_second_archive(preflight_result["packet"], frozen)
    if os.path.lexists(result_root):
        raise RuntimeError("existing continuation results or spent reservations; audit before any continuation")
    result_root.mkdir(mode=0o700)
    for name in ("requests", "adapter-stdout"):
        (result_root / name).mkdir(mode=0o700)
    durable_json(result_root / "batch-start.json", {
        "selection_sha256": SELECTION_SHA256, "packet_sha256": digest(PACKET),
        "driver_sha256": digest(__file__), "host": preflight_result["host"],
        "host_load": preflight_result["host_load"],
        "effective_affinity": preflight_result["effective_affinity"],
        "runexec_version": preflight_result["runexec_version"], "started_at": run.utc_now()})
    deadline = time.monotonic() + BATCH_SECONDS
    reason = "complete"
    try:
        for row in frozen["reference_job"]["requests"][FIRST_ORDINAL - 1:]:
            if deadline - time.monotonic() < MIN_START_SECONDS:
                reason = "batch_budget"
                break
            verify_launch_pins(row, frozen, preflight_result["packet"],
                               locations.resolve_paths(json.loads((result_root / "batch-start.json").read_text()))["packet_sha256"])
            if deadline - time.monotonic() < MIN_START_SECONDS:
                reason = "batch_budget"
                break
            observation = execute_one(row, root, deadline, frozen["reference_job"])
            if not observation["valid_envelope"]:
                reason = ("batch_budget" if observation["outer_interruption"] == "batch_budget_before_launch"
                          else "invalid_or_unfinished")
                break
    except BaseException as exc:
        reason = f"driver_exception:{type(exc).__name__}:{exc}"
    summary = audit(frozen, root)
    summary["reason"] = reason
    summary["elapsed_seconds"] = time.monotonic() - (deadline - BATCH_SECONDS)
    if summary["elapsed_seconds"] > BATCH_SECONDS:
        summary["reason"] = "batch_budget_exceeded"
    durable_json(result_root / "batch-summary.json", summary)
    joint_audit(preflight_result["packet"], frozen)
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("preflight", "execute", "audit"))
    args = parser.parse_args()
    if args.action == "audit":
        packet, frozen = packet_and_selection(reconstruct=False)
        verify_static_pins(packet, frozen)
        result = joint_audit(packet, frozen)
    else:
        ready = preflight()
        result = ({"state": "preflight_passed_no_launch", "requests": EXPECTED_REQUESTS,
                   "host": ready["host"]} if args.action == "preflight" else execute(ready))
    print(json.dumps(result, sort_keys=True))
    return 1 if args.action == "execute" and result["reason"] not in ("complete", "batch_budget") else 0


if __name__ == "__main__":
    sys.exit(main())
