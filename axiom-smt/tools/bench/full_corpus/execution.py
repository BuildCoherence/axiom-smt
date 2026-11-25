#!/usr/bin/env python3
"""Execute and audit an instantiated full-corpus schedule."""

from collections import defaultdict, deque
from contextlib import contextmanager
import errno
import fcntl
import hashlib
import json
import math
import multiprocessing
from multiprocessing.connection import wait
import os
from pathlib import Path
import signal
import stat
import sys
import time

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path.insert(0, str(BENCH))
import run
sys.path.insert(0, str(BENCH / "checkpoint"))
import reference_job

ARTIFACTS = ("request.json", "result.json", "runner.stdout", "runner.stderr", "tool.output",
             "tool.cgroup", "runner.identity", "comparator-affinity.json")
TERM_GRACE_SECONDS = 0.25
PASSES = {"census": (1,), "panel": (2, 3)}


def digest(path):
    sha = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            sha.update(block)
    return sha.hexdigest()


def fsync_directory(path):
    descriptor = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def durable_json(path, value):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + ".tmp")
    with temporary.open("x") as output:
        json.dump(value, output, sort_keys=True, separators=(",", ":"))
        output.write("\n")
        output.flush()
        os.fsync(output.fileno())
    temporary.replace(path)
    fsync_directory(path.parent)


def append_fsync(path, value):
    path = Path(path)
    created = not path.exists()
    with path.open("a") as output:
        output.write(json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n")
        output.flush()
        os.fsync(output.fileno())
    if created:
        fsync_directory(path.parent)


def durable_copy(source, destination):
    payload = Path(source).read_bytes()
    if destination.exists():
        if destination.is_symlink() or destination.read_bytes() != payload:
            raise RuntimeError("retained continuation packet differs")
        return
    with destination.open("xb") as output:
        output.write(payload)
        output.flush()
        os.fsync(output.fileno())
    fsync_directory(destination.parent)


def verify_pin(pin):
    path = Path(pin.get("resolved_path") or pin["path"])
    if (path.is_symlink() or not path.is_file() or path.stat().st_size != pin["bytes"]
            or digest(path) != pin["sha256"]):
        raise RuntimeError(f"pinned file drift: {path}")


def _pin_path(pin):
    return Path(pin.get("resolved_path") or pin["path"]).resolve()


def _closure_paths(value):
    if isinstance(value, dict):
        if "sha256" in value and ("resolved_path" in value or "path" in value):
            yield value.get("resolved_path") or value["path"]
        for child in value.values():
            yield from _closure_paths(child)
    elif isinstance(value, list):
        for child in value:
            yield from _closure_paths(child)


def solver_closure(prepared, row):
    manifest = prepared["manifest"]
    solver = row["solver"]
    argv = row["request"]["argv"]
    paths = {argv[0], argv[1], argv[4]}
    paths.update(part for part in argv[5:-1] if Path(part).is_absolute() and Path(part).is_file())
    if manifest.get("runtime_pins"):
        paths.update(pin["path"] for pin in manifest["runtime_pins"].values()
                     if isinstance(pin, dict) and "path" in pin)
        paths.update((str(BENCH / "run.py"), str(BENCH / "exec_solver.py"),
                      str(BENCH / "checkpoint" / "reference_job.py"),
                      str(BENCH / "checkpoint" / "selection.py"), str(HERE / "execution.py")))
    comparators = prepared["template"].get("comparators", {})
    if solver in ("cvc5", "z3") and solver in comparators.get("m08_binary_closure", {}):
        paths.update(_closure_paths(comparators["m08_binary_closure"][solver]))
    elif solver in ("yices2", "opensmt") and solver in comparators.get("qualified_closure", {}):
        paths.update(_closure_paths(comparators["qualified_binaries"][solver]))
        qualified = comparators["qualified_closure"][solver]
        paths.update(_closure_paths(qualified))
        paths.add(qualified["reader"])
    elif solver == "axiom" and manifest.get("candidate_pins"):
        paths.update(pin["path"] for pin in manifest["candidate_pins"].values())
    pins = manifest["file_pins"]
    closure = []
    for path in sorted({_pin_path({"path": path}) for path in paths}):
        matches = [pin for pin in pins if _pin_path(pin) == path]
        if len(matches) != 1:
            raise RuntimeError(f"missing or duplicate closure pin: {path}")
        closure.append(matches[0])
    return closure


def solver_binary_path(prepared, row):
    solver = row["solver"]
    if solver in prepared["template"].get("comparators", {}).get("m08_binary_closure", {}):
        return _pin_path(prepared["template"]["comparators"]["m08_binary_closure"][solver]["binary"])
    return Path(row["request"]["argv"][4]).resolve()


def rows_by_id(prepared):
    template_rows = prepared["template"]["schedule"]["rows"]
    manifest_rows = prepared["manifest"]["requests"]
    if (len(template_rows) != len(manifest_rows) or
            [row["run_id"] for row in manifest_rows] != [row["run_id"] for row in template_rows] or
            len({row["run_id"] for row in manifest_rows}) != len(manifest_rows)):
        raise RuntimeError("instantiated schedule differs from frozen template")
    for frozen, row in zip(template_rows, manifest_rows):
        if any(row.get(key) != frozen[key] for key in frozen):
            raise RuntimeError(f"instantiated row differs: {frozen['run_id']}")
        if not run.RUN_ID.fullmatch(row["run_id"]) or row["run_id"] in (".", ".."):
            raise RuntimeError("unsafe run ID")
    return {row["run_id"]: row for row in manifest_rows}


def verify_prepared(prepared):
    if (digest(prepared["manifest_path"]) != prepared["manifest_sha256"] or
            digest(prepared["template_path"]) != prepared["template_sha256"] or
            json.loads(Path(prepared["manifest_path"]).read_text()) != prepared["manifest"] or
            json.loads(Path(prepared["template_path"]).read_text()) != prepared["template"]):
        raise RuntimeError("prepared packet differs from pinned files")
    if prepared["case_by_id"] != {case["case_id"]: case for case in prepared["template"]["cases"]}:
        raise RuntimeError("prepared case map differs from frozen template")


def verify_launch_pins(prepared, row):
    if digest(prepared["manifest_path"]) != prepared["manifest_sha256"]:
        raise RuntimeError("instantiated manifest changed")
    if digest(prepared["template_path"]) != prepared["template_sha256"]:
        raise RuntimeError("frozen template changed")
    closure = solver_closure(prepared, row)
    runtime = prepared["manifest"].get("runtime_pins")
    if runtime and runtime["python"]["path"] != sys.executable:
        raise RuntimeError("runtime Python launch path differs")
    for pin in closure:
        verify_pin(pin)
    request = row["request"]
    if (len(request["argv"]) < 6 or
            Path(request["argv"][2]) != Path(prepared["root"]) / "results" / row["run_id"] /
            "comparator-affinity.json" or
            request["argv"][3] != ",".join(map(str, request["physical_cores"]))):
        raise RuntimeError("affinity wrapper argv differs")
    case = prepared["case_by_id"][row["case_id"]]
    original = Path(row["request"]["argv"][-1])
    verify_pin({"path": str(original), "bytes": case["bytes"], "sha256": case["sha256"]})
    return closure


def _metrics_valid(outcome):
    metrics = outcome.get("metrics", {})
    return all(metrics.get(key, {}).get("available") is True and
               type(metrics[key].get("value")) in (int, float) and
               math.isfinite(metrics[key]["value"]) and metrics[key]["value"] >= 0
               for key in ("wall", "cpu", "peak_memory"))


def classify_result(result, request, lane, convention, marker):
    supervisor = result.get("supervisor", {})
    outcome = result.get("outcome", {})
    cleanup = supervisor.get("cgroup_after_cleanup", {})
    scope = supervisor.get("owned_cgroup")
    if (result.get("error") or result.get("run_id") != request["run_id"] or
            result.get("solver_argv") != request["argv"] or
            result.get("solver_env") != request["env"] or
            result.get("adapter_revision_sha256") != hashlib.sha256(
                (BENCH / "run.py").read_bytes() + (BENCH / "exec_solver.py").read_bytes()).hexdigest() or
            not scope or supervisor.get("supervisor_error") or
            supervisor.get("supervisor_deadline_hit") or supervisor.get("interrupted") or
            supervisor.get("cleanup_intervened") or supervisor.get("cleanup_failed") or
            supervisor.get("runner_returncode") != 0 or
            supervisor.get("survivor_process_group") or supervisor.get("cleanup_errors") or
            cleanup.get("path") != scope or cleanup.get("populated") is not False or cleanup.get("pids") or
            outcome.get("accounting_valid") is not True or
            outcome.get("tool_output_header_valid") is not True or not _metrics_valid(outcome)):
        return {"valid_finished": False, "failure_category": "invalid_harness",
                "execution_status": "invalid_harness", "protocol": "not_executed", "logical": None}
    if (marker.get("expected_affinity") != lane or marker.get("observed_affinity") != lane or
            marker.get("comparator_argv") != request["argv"][4:] or
            run.scope_from_membership(marker.get("cgroup", "")) != Path(scope)):
        return {"valid_finished": False, "failure_category": "scope_or_affinity",
                "execution_status": "invalid_harness", "protocol": "not_executed", "logical": None}
    response = outcome.get("solver_response_kind")
    execution = outcome.get("execution_status")
    exit_code = outcome.get("tool_returnvalue")
    if execution in ("timeout", "memout", "crash"):
        return {"valid_finished": True, "failure_category": None,
                "execution_status": execution, "protocol": response or "malformed", "logical": None}
    if response == "status" and outcome.get("valid_completed_run") is True and exit_code in convention["status_exit_codes"]:
        return {"valid_finished": True, "failure_category": None,
                "execution_status": "completed", "protocol": "status",
                "logical": outcome["logical_result"]}
    for response_name, key in (("unsupported", "unsupported_exit_codes"),
                               ("error", "error_exit_codes")):
        if response == response_name and exit_code in convention[key] and outcome.get("tool_exitsignal") is None:
            return {"valid_finished": True, "failure_category": None,
                    "execution_status": "completed", "protocol": response_name, "logical": None}
    return {"valid_finished": False, "failure_category": "invalid_protocol",
            "execution_status": "protocol_error", "protocol": response or "malformed", "logical": None}


def run_one(row, lane, result_root, convention, closure, binary_path):
    request = row["request"]
    for pin in closure:
        verify_pin(pin)
    result = run.run_job(request)
    job_dir = Path(result_root) / row["run_id"]
    marker_path = job_dir / "comparator-affinity.json"
    try:
        marker = json.loads(marker_path.read_text())
    except (OSError, ValueError):
        marker = {}
    classified = classify_result(result, request, lane, convention, marker)
    paths = {name: job_dir / name for name in ARTIFACTS}
    if any(not path.is_file() or path.is_symlink() for path in paths.values()):
        classified = {"valid_finished": False, "failure_category": "missing_artifact",
                      "execution_status": "invalid_harness", "protocol": "not_executed", "logical": None}
    hashes = {}
    for name, path in paths.items():
        if path.is_file():
            with path.open("rb") as artifact:
                os.fsync(artifact.fileno())
            hashes[name] = digest(path)
    record = {"run_id": row["run_id"], "ordinal": row["ordinal"], "solver": row["solver"],
              "case_id": row["case_id"], "stage": row["stage"], "pass": row["pass"],
              "shard": row["shard"], "lane": lane, "request": request,
              "result": result, "classification": classified, "artifact_sha256": hashes,
              "input_sha256": digest(request["argv"][-1]),
              "tool_sha256": digest(binary_path),
              "tool_closure_sha256": {str(_pin_path(pin)): digest(_pin_path(pin)) for pin in closure},
              "scope_observation": marker}
    durable_json(job_dir / "full-corpus-record.json", record)
    fsync_directory(job_dir)
    return {**classified, "record_sha256": digest(job_dir / "full-corpus-record.json")}


def ledger_events(path):
    if not path.exists():
        return []
    result = []
    with path.open() as source:
        for number, line in enumerate(source, 1):
            try:
                event = json.loads(line)
            except ValueError as exc:
                raise RuntimeError(f"invalid ledger line {number}") from exc
            if not isinstance(event, dict):
                raise RuntimeError(f"invalid ledger line {number}")
            result.append(event)
    return result


def validate_continuation_packet(prepared, packet, *, prior_ledger_sha256,
                                 prior_batch_sha256, budget_limit, budget_spent,
                                 current_phase, untouched, expected, error):
    phase = packet.get("phase")
    if (phase not in PASSES or
            current_phase == "panel" and phase != "panel" or
            phase == "panel" and any(expected[run_id]["pass"] == 1 for run_id in untouched) or
            packet.get("schema") != "axiom-qf-uf-full-continuation-v1" or
            packet.get("manifest_sha256") != prepared["manifest_sha256"] or
            packet.get("template_sha256") != prepared["template_sha256"] or
            packet.get("prior_batch_sha256") != prior_batch_sha256 or
            packet.get("prior_ledger_sha256") != prior_ledger_sha256 or
            type(packet.get("new_total_budget_seconds")) is not int or
            not budget_spent < packet["new_total_budget_seconds"] <= budget_limit or
            packet.get("allowed_run_ids") != untouched):
        raise RuntimeError(error)
    return phase


def audit(prepared, *, continuation=None):
    verify_prepared(prepared)
    expected = rows_by_id(prepared)
    root = Path(prepared["root"])
    result_root = root / "results"
    if result_root.is_symlink():
        raise RuntimeError("linked result directory")
    events = ledger_events(result_root / "attempts.jsonl")
    prefix_hashes = []
    prefix = hashlib.sha256()
    if events:
        with (result_root / "attempts.jsonl").open("rb") as ledger:
            for raw in ledger:
                prefix_hashes.append(prefix.hexdigest())
                prefix.update(raw)
    batch_start = result_root / "batch-start.json"
    if result_root.exists():
        if batch_start.is_symlink() or not batch_start.is_file():
            raise RuntimeError("missing original batch packet")
        packet = json.loads(batch_start.read_text())
        if (packet.get("manifest_sha256") != prepared["manifest_sha256"] or
                packet.get("template_sha256") != prepared["template_sha256"] or
                packet.get("lanes") != prepared["lanes"] or
                packet.get("phase") != "census" or
                packet.get("budget_seconds") !=
                prepared["template"]["base_limits"]["whole_campaign_wall_seconds"] or
                packet.get("shared_host_affinity_is_proxy") is not True):
            raise RuntimeError("original batch packet differs")
    reserved = {}
    finished = set()
    invalid_protocol = set()
    terminal = set()
    terminal_events = {}
    cleanup_confirmed = set()
    allowed = set(expected)
    phase = "census"
    budget_limit = prepared["template"]["base_limits"]["whole_campaign_wall_seconds"]
    total_spent = 0.0
    shard_spent = defaultdict(float)
    batch_open = result_root.exists()
    batch_reserved_shards = set()

    def schedule_for(batch_allowed, batch_phase):
        ordered = {}
        remaining = {}
        for stage_pass, lanes in _shard_queues(prepared, batch_allowed, batch_phase):
            remaining[stage_pass] = 0
            for lane_index, shards in enumerate(lanes):
                identities = [row["run_id"] for _, rows in shards for row in rows]
                ordered[stage_pass, lane_index] = identities
                remaining[stage_pass] += len(identities)
        return ordered, {key: 0 for key in ordered}, remaining

    ordered, cursor, remaining = schedule_for(allowed, phase)
    for event, prefix_sha256 in zip(events, prefix_hashes):
        run_id = event.get("run_id")
        state = event.get("state")
        if state == "batch_stop":
            elapsed = event.get("elapsed_seconds")
            shards = event.get("shard_elapsed_seconds")
            known_shards = {row["shard"] for row in expected.values()}
            if (not batch_open or event.get("phase") != phase or
                    type(elapsed) not in (int, float) or not math.isfinite(elapsed) or
                    elapsed < 0 or not isinstance(shards, dict) or
                    set(shards) != batch_reserved_shards or
                    any(name not in known_shards or type(value) not in (int, float) or
                        not math.isfinite(value) or value < 0 or value > elapsed
                        for name, value in shards.items())):
                raise RuntimeError("invalid batch budget record")
            total_spent += elapsed
            for name, value in shards.items():
                shard_spent[name] += value
            batch_open = False
            continue
        if state == "continuation":
            packet_sha256 = event.get("packet_sha256")
            if not isinstance(packet_sha256, str) or len(packet_sha256) != 64:
                raise RuntimeError("invalid continuation event")
            packet_path = result_root / "continuations" / f"{packet_sha256}.json"
            if packet_path.is_symlink() or not packet_path.is_file() or digest(packet_path) != packet_sha256:
                raise RuntimeError("missing retained continuation packet")
            packet = json.loads(packet_path.read_text())
            untouched = [identity for identity in expected if identity not in reserved]
            if batch_open or event.get("prior_ledger_sha256") != prefix_sha256:
                raise RuntimeError("retained continuation admission differs")
            next_phase = validate_continuation_packet(
                prepared, packet, prior_ledger_sha256=prefix_sha256,
                prior_batch_sha256=digest(batch_start), budget_limit=budget_limit,
                budget_spent=total_spent, current_phase=phase, untouched=untouched,
                expected=expected, error="retained continuation admission differs")
            allowed = set(untouched)
            phase = next_phase
            budget_limit = packet["new_total_budget_seconds"]
            ordered, cursor, remaining = schedule_for(allowed, phase)
            batch_open = True
            batch_reserved_shards = set()
            continue
        if not batch_open:
            raise RuntimeError("reservation after batch stop without continuation")
        if run_id not in expected or state not in (
                "reserved", "finished", "invalid_protocol", "cleanup_confirmed"):
            raise RuntimeError("unknown ledger event")
        row = expected[run_id]
        if (event.get("ordinal") != row["ordinal"] or
                event.get("shard") != row["shard"] or
                event.get("lane") != int(row["shard"].split("-")[-1]) % len(prepared["lanes"])):
            raise RuntimeError(f"ledger ordinal differs: {run_id}")
        if state == "reserved":
            if run_id in reserved or run_id in finished or run_id not in allowed:
                raise RuntimeError(f"duplicate reservation: {run_id}")
            key = (row["pass"], event["lane"])
            position = cursor.get(key)
            if (position is None or position >= len(ordered[key]) or
                    ordered[key][position] != run_id or
                    any(remaining.get(earlier, 0) for earlier in range(1, row["pass"]))):
                raise RuntimeError(f"reservation order or pass barrier differs: {run_id}")
            cursor[key] += 1
            reserved[run_id] = event
            batch_reserved_shards.add(row["shard"])
            allowed.remove(run_id)
        elif run_id not in reserved or run_id in terminal or run_id in cleanup_confirmed:
            raise RuntimeError(f"terminal event without one reservation: {run_id}")
        elif state == "cleanup_confirmed":
            cleanup_confirmed.add(run_id)
            remaining[row["pass"]] -= 1
        else:
            terminal.add(run_id)
            terminal_events[run_id] = event
            remaining[row["pass"]] -= 1
            if state == "finished":
                finished.add(run_id)
            else:
                invalid_protocol.add(run_id)
    records = {}
    for run_id in reserved:
        path = result_root / run_id / "full-corpus-record.json"
        if path.exists():
            record = json.loads(path.read_text())
            if record.get("run_id") != run_id or record.get("request") != expected[run_id]["request"]:
                raise RuntimeError(f"retained record differs: {run_id}")
            if (record.get("input_sha256") != prepared["case_by_id"][expected[run_id]["case_id"]]["sha256"] or
                    record.get("solver") != expected[run_id]["solver"] or
                    record.get("shard") != expected[run_id]["shard"] or
                    record.get("lane") != prepared["lanes"][reserved[run_id]["lane"]]):
                raise RuntimeError(f"retained identity differs: {run_id}")
            closure = solver_closure(prepared, expected[run_id])
            expected_closure = {str(_pin_path(pin)): pin["sha256"] for pin in closure}
            binary = solver_binary_path(prepared, expected[run_id])
            if (record.get("tool_closure_sha256") != expected_closure or
                    record.get("tool_sha256") != expected_closure.get(str(binary))):
                raise RuntimeError(f"retained comparator pin differs: {run_id}")
            for name, expected_hash in record.get("artifact_sha256", {}).items():
                if name not in ARTIFACTS or digest(result_root / run_id / name) != expected_hash:
                    raise RuntimeError(f"retained artifact differs: {run_id}/{name}")
            complete_artifacts = set(record.get("artifact_sha256", {})) == set(ARTIFACTS)
            if run_id in finished and (not complete_artifacts or
                    digest(path) != terminal_events[run_id]["record_sha256"]):
                raise RuntimeError(f"finished record differs: {run_id}")
            if run_id in invalid_protocol and (not complete_artifacts or
                    digest(path) != terminal_events[run_id]["record_sha256"] or
                    record["classification"].get("valid_finished") is not False or
                    record["classification"].get("failure_category") != "invalid_protocol"):
                raise RuntimeError(f"invalid protocol terminal record differs: {run_id}")
            if record["classification"].get("failure_category") == "invalid_protocol" and not complete_artifacts:
                raise RuntimeError(f"invalid protocol record lacks raw evidence: {run_id}")
            if complete_artifacts:
                request_path = result_root / run_id / "request.json"
                result_path = result_root / run_id / "result.json"
                if (json.loads(request_path.read_text()) != record["request"] or
                        json.loads(result_path.read_text()) != record["result"]):
                    raise RuntimeError(f"retained request/result differs: {run_id}")
                job_dir = result_root / run_id
                python_pin = prepared["manifest"].get("runtime_pins", {}).get("python")
                runtime_python = python_pin["path"] if python_pin else record["request"]["argv"][0]
                launch_argv = [runtime_python, str(BENCH / "exec_solver.py"), str(request_path)]
                replayed = run.parse_result((job_dir / "runner.stdout").read_bytes(),
                                            record["result"]["supervisor"]["runner_returncode"],
                                            (job_dir / "tool.output").read_bytes(), launch_argv)
                if replayed != record["result"]["outcome"]:
                    raise RuntimeError(f"retained accounting differs: {run_id}")
                classification = classify_result(record["result"], record["request"],
                                                 record["lane"], prepared["manifest"]["response_conventions"]
                                                 [record["solver"]], record["scope_observation"])
                if classification != record["classification"]:
                    raise RuntimeError(f"retained classification differs: {run_id}")
            records[run_id] = record
        if run_id in finished and (run_id not in records or
                                   records[run_id]["classification"]["valid_finished"] is not True):
            raise RuntimeError(f"finished ledger without valid evidence: {run_id}")
        if run_id in invalid_protocol and run_id not in records:
            raise RuntimeError(f"invalid protocol terminal without retained evidence: {run_id}")
    if result_root.exists():
        for child in result_root.iterdir():
            if child.is_dir() and child.name in expected and child.name not in reserved:
                raise RuntimeError(f"unreserved result directory: {child.name}")
    untouched = [run_id for run_id in expected if run_id not in reserved]
    unfinished = [run_id for run_id in expected if run_id in reserved and run_id not in finished]
    done = [run_id for run_id in expected if run_id in finished]
    return {"partition": {"valid_finished": done, "reserved_unfinished": unfinished,
                           "untouched": untouched}, "records": records,
            "invalid_protocol": sorted(invalid_protocol),
            "cleanup_confirmed": sorted(cleanup_confirmed),
            "ledger_sha256": digest(result_root / "attempts.jsonl") if events else None,
            "phase": phase, "batch_open": batch_open,
            "campaign_budget_used_seconds": total_spent,
            "shard_budget_used_seconds": dict(shard_spent),
            "budget_limit_seconds": budget_limit,
            "complete": len(done) == len(expected)}


def _continuation(prepared, path, prior):
    packet = json.loads(Path(path).read_text())
    if prior["batch_open"]:
        raise RuntimeError("continuation packet differs from untouched partition or finite budget")
    validate_continuation_packet(
        prepared, packet, prior_ledger_sha256=prior["ledger_sha256"],
        prior_batch_sha256=digest(Path(prepared["root"]) / "results" / "batch-start.json"),
        budget_limit=prior["budget_limit_seconds"],
        budget_spent=prior["campaign_budget_used_seconds"],
        current_phase=prior["phase"], untouched=prior["partition"]["untouched"],
        expected=rows_by_id(prepared),
        error="continuation packet differs from untouched partition or finite budget")
    confirmed = set(prior["cleanup_confirmed"]) | set(prior["invalid_protocol"])
    for run_id in prior["partition"]["reserved_unfinished"]:
        if run_id not in confirmed:
            raise RuntimeError(f"prior worker cleanup unverified: {run_id}")
        job_dir = Path(prepared["root"]) / "results" / run_id
        marker = job_dir / "tool.cgroup"
        if marker.is_symlink():
            raise RuntimeError(f"prior scope marker linked: {run_id}")
        if marker.is_file():
            scope, source = run.owned_scope(-1, marker)
            if scope is None or source != "solver shim":
                raise RuntimeError(f"prior scope identity unavailable: {run_id}")
            state = run.cgroup_state(scope)
            if state["populated"] is not False or state["pids"] or state.get("error"):
                raise RuntimeError(f"prior worker scope still populated: {run_id}")
        elif marker.exists() or (job_dir / "runner.identity").exists():
            raise RuntimeError(f"prior scope identity unavailable: {run_id}")
    return packet


def _shard_queues(prepared, allowed, phase=None):
    rows = prepared["manifest"]["requests"]
    lane_count = len(prepared["lanes"])
    for stage_pass in PASSES[phase] if phase else (1, 2, 3):
        lane_shards = [defaultdict(list) for _ in range(lane_count)]
        for row in rows:
            if row["pass"] != stage_pass or row["run_id"] not in allowed:
                continue
            shard_number = int(row["shard"].split("-")[-1])
            lane_shards[shard_number % lane_count][row["shard"]].append(row)
        yield stage_pass, [deque((name, deque(group)) for name, group in sorted(groups.items()))
                           for groups in lane_shards]


def _run_worker(row, lane, result_root, convention, closure, binary_path, sender):
    try:
        sender.send({"result": run_one(row, lane, result_root, convention, closure, binary_path)})
    except BaseException as exc:
        sender.send({"error": f"{type(exc).__name__}:{exc}"})
    finally:
        sender.close()


def _start_worker(context, row, lane, result_root, convention, closure, binary_path, until):
    receiver, sender = context.Pipe(duplex=False)
    process = context.Process(target=_run_worker,
                              args=(row, lane, result_root, convention, closure, binary_path, sender))
    try:
        process.start()
    except BaseException:
        receiver.close()
        sender.close()
        raise
    sender.close()
    return {"process": process, "receiver": receiver, "row": row, "until": until}


def _worker_result(entry, cleanup_seconds):
    receiver = entry["receiver"]
    try:
        message = receiver.recv()
    except EOFError:
        message = {"error": "worker exited without a result"}
    finally:
        receiver.close()
    process = entry["process"]
    process.join(timeout=cleanup_seconds)
    if process.is_alive():
        return {"error": "worker retained after sending result"}
    exitcode = process.exitcode
    if exitcode != 0:
        return {"error": f"worker exited {exitcode}"}
    return message


def _worker_scope(result_root, row, identity):
    job_dir = result_root / row["run_id"]
    marker = job_dir / "tool.cgroup"
    runner_marker = job_dir / "runner.identity"
    if job_dir.is_symlink() or marker.is_symlink() or runner_marker.is_symlink():
        return None, True
    if identity is not None or marker.is_file():
        scope, source = run.owned_scope(identity["pid"] if identity is not None else -1, marker)
        if scope is not None and source in ("runexec", "solver shim"):
            return scope, True
    return None, marker.exists() or runner_marker.exists()


def _stop_workers(active, result_root, cleanup_seconds):
    entries = list(active.values())
    owned = {}
    errors = []
    for entry in entries:
        row = entry["row"]
        job_dir = result_root / row["run_id"]
        try:
            identity = reference_job.capture_runexec(entry["process"], job_dir, None)
        except OSError as exc:
            identity = None
            errors.append(f"{row['run_id']}: runexec identity unavailable: {exc}")
        owned[row["run_id"]] = (identity, *_worker_scope(result_root, row, identity))
    for entry in entries:
        if entry["process"].is_alive():
            try:
                entry["process"].terminate()
            except ProcessLookupError:
                pass
    until = time.monotonic() + cleanup_seconds
    grace = min(until, time.monotonic() + min(TERM_GRACE_SECONDS, cleanup_seconds / 2))
    for entry in entries:
        entry["process"].join(timeout=max(0, grace - time.monotonic()))
    for entry in entries:
        row = entry["row"]
        identity, scope, launched = owned[row["run_id"]]
        if scope is None:
            scope, observed_launch = _worker_scope(result_root, row, identity)
            launched = launched or observed_launch
        if identity is not None:
            try:
                if reference_job.owned_group_alive(identity):
                    reference_job.signal_owned_group(identity, signal.SIGTERM, errors)
            except OSError as exc:
                errors.append(f"{row['run_id']}: owned group probe failed: {exc}")
        if scope is not None and run.cgroup_state(scope)["populated"] is not False:
            error = run.kill_owned_scope(scope)
            if error:
                errors.append(f"{row['run_id']}: {error}")
        process = entry["process"]
        if process.is_alive():
            try:
                process.kill()
            except ProcessLookupError:
                pass
            process.join(timeout=max(0, until - time.monotonic()))
        group_alive = False
        if identity is not None:
            try:
                group_alive = reference_job.owned_group_alive(identity)
                if group_alive:
                    reference_job.signal_owned_group(identity, signal.SIGKILL, errors)
                    group_alive = reference_job.owned_group_alive(identity)
            except OSError as exc:
                group_alive = True
                errors.append(f"{row['run_id']}: owned group probe failed: {exc}")
        state = run.cgroup_state(scope)
        scope_clean = ((state["populated"] is False and not state["pids"])
                       if scope is not None else not launched and identity is None)
        if (process.is_alive() or not scope_clean or group_alive or
                (scope is not None and state.get("error"))):
            errors.append(f"{row['run_id']}: incomplete owned cleanup")
        if not process.is_alive():
            process.close()
        if identity is not None:
            os.close(identity["pidfd"])
        entry["receiver"].close()
    if errors:
        durable_json(result_root / ".cleanup-failed", {"errors": errors,
                     "run_ids": [entry["row"]["run_id"] for entry in entries]})
    return errors


@contextmanager
def campaign_lock(root):
    root = Path(root)
    if not root.is_dir() or root.is_symlink() or root.stat().st_uid != os.getuid():
        raise RuntimeError("campaign root is unsafe for locking")
    descriptor = os.open(root / ".campaign.lock",
                         os.O_CREAT | os.O_RDWR | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
    try:
        info = os.fstat(descriptor)
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_nlink != 1:
            raise RuntimeError("campaign lock file is unsafe")
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as error:
            if error.errno in (errno.EAGAIN, errno.EWOULDBLOCK):
                raise RuntimeError("campaign execution already active") from error
            raise
        yield
    finally:
        os.close(descriptor)


def execute(prepared, *, phase="census", continuation=None):
    with campaign_lock(prepared["root"]):
        return _execute_locked(prepared, phase=phase, continuation=continuation)


def _execute_locked(prepared, *, phase, continuation=None):
    verify_prepared(prepared)
    if phase not in PASSES or (continuation is None and phase != "census"):
        raise RuntimeError("panel execution requires a frozen continuation")
    expected = rows_by_id(prepared)
    result_root = Path(prepared["root"]) / "results"
    if result_root.is_symlink():
        raise RuntimeError("linked result directory")
    lanes = prepared["lanes"]
    if len(lanes) not in (1, 2) or any(len(lane) != 4 for lane in lanes) or len(set(sum(lanes, []))) != 4 * len(lanes):
        raise RuntimeError("invalid lane topology")
    verify_launch_pins(prepared, next(iter(expected.values())))
    if continuation is None:
        if result_root.exists():
            raise RuntimeError("results already exist; continuation packet required")
        result_root.mkdir(mode=0o700)
        prior = None
        allowed = set(expected)
        budget_limit = prepared["template"]["base_limits"]["whole_campaign_wall_seconds"]
        spent_shards = {}
        spent_total = 0.0
    else:
        prior = audit(prepared)
        packet = _continuation(prepared, continuation, prior)
        if packet["phase"] != phase:
            raise RuntimeError("requested phase differs from frozen continuation")
        allowed = set(packet["allowed_run_ids"])
        budget_limit = packet["new_total_budget_seconds"]
        spent_total = prior["campaign_budget_used_seconds"]
        spent_shards = prior["shard_budget_used_seconds"]
        continuation_sha256 = digest(continuation)
        if (result_root / ".cleanup-failed").exists() or (result_root / ".allocation-failed").exists():
            raise RuntimeError("prior cleanup or allocation failure blocks continuation")
        copies = result_root / "continuations"
        if copies.is_symlink():
            raise RuntimeError("linked continuation directory")
        copies.mkdir(mode=0o700, exist_ok=True)
        durable_copy(continuation, copies / f"{continuation_sha256}.json")
        append_fsync(result_root / "attempts.jsonl",
                     {"state": "continuation", "packet_sha256": continuation_sha256,
                      "prior_ledger_sha256": prior["ledger_sha256"]})
    batch_start = result_root / "batch-start.json"
    if continuation is None:
        durable_json(batch_start, {"manifest_sha256": prepared["manifest_sha256"],
                                  "template_sha256": prepared["template_sha256"],
                                  "host": prepared["host"], "lanes": lanes,
                                  "phase": phase,
                                  "shared_host_affinity_is_proxy": True,
                                  "started_at": run.utc_now(), "budget_seconds": budget_limit})
    batch_started = time.monotonic()
    budget = budget_limit - spent_total
    deadline = batch_started + budget
    shard_limit = prepared["template"]["base_limits"]["per_shard_wall_seconds"]
    allocation = prepared["template"]["base_limits"]["max_invocation_allocation_seconds"]
    cleanup_seconds = prepared["template"]["base_limits"].get("cleanup_seconds", run.DEFAULT_CLEANUP_SECONDS)
    reason = "complete"
    context = multiprocessing.get_context("fork")
    active = {}
    shard_started = {}
    shard_completed = {}
    try:
        for _, queues in _shard_queues(prepared, allowed, phase):
            shard_deadlines = {}
            while any(queues) or active:
                for lane_index, shards in enumerate(queues):
                    if lane_index in active or not shards or reason != "complete":
                        continue
                    shard_name, pending = shards[0]
                    if shard_name not in shard_deadlines:
                        remaining_shard = shard_limit - spent_shards.get(shard_name, 0)
                        if remaining_shard < allocation:
                            reason = "budget_exhausted"
                            break
                        shard_deadlines[shard_name] = time.monotonic() + remaining_shard
                    if min(deadline, shard_deadlines[shard_name]) - time.monotonic() < allocation:
                        reason = "budget_exhausted"
                        break
                    row = pending[0]
                    try:
                        closure = verify_launch_pins(prepared, row)
                        if continuation is not None and digest(continuation) != continuation_sha256:
                            raise RuntimeError("continuation packet changed")
                        if row["run_id"] not in allowed or row["request"]["physical_cores"] != lanes[lane_index]:
                            raise RuntimeError("run not allowed on assigned lane")
                        run.validate_request(row["request"])
                    except BaseException as exc:
                        reason = f"prelaunch:{type(exc).__name__}:{exc}"
                        break
                    append_fsync(result_root / "attempts.jsonl",
                                 {"state": "reserved", "run_id": row["run_id"],
                                  "ordinal": row["ordinal"], "lane": lane_index,
                                  "shard": shard_name})
                    shard_started.setdefault(
                        shard_name, shard_deadlines[shard_name] -
                        (shard_limit - spent_shards.get(shard_name, 0)))
                    pending.popleft()
                    if not pending:
                        shards.popleft()
                    try:
                        active[lane_index] = _start_worker(
                            context, row, lanes[lane_index], result_root,
                            prepared["manifest"]["response_conventions"][row["solver"]],
                            closure, solver_binary_path(prepared, row),
                            min(deadline, shard_deadlines[shard_name], time.monotonic() + allocation))
                    except BaseException as exc:
                        durable_json(result_root / ".allocation-failed",
                                     {"run_id": row["run_id"], "error": f"{type(exc).__name__}:{exc}"})
                        reason = f"worker_start:{type(exc).__name__}:{exc}"
                        break
                if reason != "complete" or not active:
                    break
                timeout = max(0, min(entry["until"] for entry in active.values()) - time.monotonic())
                ready = wait([entry["receiver"] for entry in active.values()], timeout=timeout)
                if not ready:
                    reason = "budget_exhausted"
                    break
                for receiver in ready:
                    lane_index, entry = next((lane, value) for lane, value in active.items()
                                             if value["receiver"] is receiver)
                    message = _worker_result(entry, max(0, min(cleanup_seconds,
                                                 entry["until"] - time.monotonic())))
                    if "error" in message:
                        reason = f"worker:{message['error']}"
                        break
                    row = entry["row"]
                    classification = message["result"]
                    try:
                        verify_launch_pins(prepared, row)
                    except BaseException as exc:
                        reason = f"postlaunch_pin:{type(exc).__name__}:{exc}"
                        break
                    if classification["valid_finished"]:
                        append_fsync(result_root / "attempts.jsonl",
                                     {"state": "finished", "run_id": row["run_id"],
                                      "ordinal": row["ordinal"], "lane": lane_index,
                                      "shard": row["shard"],
                                      "record_sha256": classification["record_sha256"]})
                    elif classification["failure_category"] == "invalid_protocol":
                        append_fsync(result_root / "attempts.jsonl",
                                     {"state": "invalid_protocol", "run_id": row["run_id"],
                                      "ordinal": row["ordinal"], "lane": lane_index,
                                      "shard": row["shard"],
                                      "record_sha256": classification["record_sha256"]})
                    else:
                        reason = classification["failure_category"]
                        break
                    active.pop(lane_index)
                    entry["process"].close()
                    if (not any(name == row["shard"] for lane in queues for name, _ in lane) and
                            not any(worker["row"]["shard"] == row["shard"]
                                    for worker in active.values())):
                        shard_completed[row["shard"]] = time.monotonic()
                if reason != "complete":
                    break
            if reason != "complete":
                break
    finally:
        if active:
            errors = _stop_workers(active, result_root, cleanup_seconds)
            if errors:
                reason = f"cleanup_failed:{'; '.join(errors)}"
            else:
                for lane_index, entry in sorted(active.items()):
                    row = entry["row"]
                    append_fsync(result_root / "attempts.jsonl",
                                 {"state": "cleanup_confirmed", "run_id": row["run_id"],
                                  "ordinal": row["ordinal"], "lane": lane_index,
                                  "shard": row["shard"]})
    if not (result_root / ".cleanup-failed").exists() and not (result_root / ".allocation-failed").exists():
        stopped = time.monotonic()
        append_fsync(result_root / "attempts.jsonl", {
            "state": "batch_stop", "phase": phase,
            "elapsed_seconds": stopped - batch_started,
            "shard_elapsed_seconds": {
                name: shard_completed.get(name, stopped) - started
                for name, started in shard_started.items()}})
    report = audit(prepared)
    report["reason"] = reason
    report["batch_budget_seconds"] = budget
    durable_json(result_root / "batch-summary.json", {key: value for key, value in report.items() if key != "records"})
    return report
