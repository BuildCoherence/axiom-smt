from collections import defaultdict
import math


WALL_LIMIT_SECONDS = 20
UNSOLVED_PAR2_SECONDS = 2 * WALL_LIMIT_SECONDS
SOLVED_STATUSES = {"sat", "unsat"}


def _metric(result, name):
    metric = result["metrics"][name]
    value = metric["value"]
    if (not metric["available"] or type(value) not in (int, float)
            or not math.isfinite(value) or value < 0):
        raise ValueError(f"missing or invalid {name}")
    return value


def score_attempt(result, expected_status):
    if not result["accounting_valid"] or not result["tool_output_header_valid"]:
        raise ValueError("invalid process accounting or tool output header")
    wall = _metric(result, "wall")
    cpu = _metric(result, "cpu")
    peak = _metric(result, "peak_memory")
    execution = result["execution_status"]
    logical = result["logical_result"]
    if expected_status not in SOLVED_STATUSES:
        raise ValueError("case lacks independently validated expected status")
    if execution == "completed":
        if not result["valid_completed_run"] or logical not in SOLVED_STATUSES | {"unknown"}:
            raise ValueError("completed result lacks a valid answer")
        if logical in SOLVED_STATUSES and logical != expected_status:
            raise ValueError("completed answer disagrees with validated expected status")
        solved = logical == expected_status
    elif execution in ("protocol_error", "timeout", "memout", "crash"):
        solved = False
    else:
        raise ValueError(f"unrecognized execution category: {execution}")
    return {"solved": solved, "par2_wall_seconds": wall if solved else UNSOLVED_PAR2_SECONDS,
            "wall_seconds": wall, "cpu_seconds": cpu, "peak_memory_bytes": peak,
            "execution_status": execution}


def score_reference_job(frozen, results, expected):
    requests = frozen["reference_job"]["requests"]
    ids = {row["request"]["run_id"] for row in requests}
    if len(ids) != len(requests) or set(results) - ids:
        raise ValueError("result identity outside frozen reference schedule")
    cases = {case["case_id"]: case for case in frozen["cases"]}
    totals = defaultdict(lambda: {"solved": 0, "par2_wall_seconds": 0.0,
                                  "raw_wall_seconds": 0.0, "raw_cpu_seconds": 0.0,
                                  "peak_memory_bytes": 0, "sum_peak_memory_bytes": 0,
                                  "cases": 0})
    missing_results = []
    unresolved = []
    for row in requests:
        run_id = row["request"]["run_id"]
        if run_id not in results:
            missing_results.append(run_id)
            continue
        case = cases[row["case_id"]]
        if expected.get(row["case_id"]) not in SOLVED_STATUSES:
            unresolved.append(run_id)
            continue
        scored = score_attempt(results[run_id], expected[row["case_id"]])
        group = (row["solver"], row["repetition"], case["cohort"])
        total = totals[group]
        total["cases"] += 1
        total["solved"] += int(scored["solved"])
        total["par2_wall_seconds"] += scored["par2_wall_seconds"]
        total["raw_wall_seconds"] += scored["wall_seconds"]
        total["raw_cpu_seconds"] += scored["cpu_seconds"]
        total["peak_memory_bytes"] = max(total["peak_memory_bytes"], scored["peak_memory_bytes"])
        total["sum_peak_memory_bytes"] += scored["peak_memory_bytes"]
    return {"complete": not missing_results and not unresolved,
            "missing_results": missing_results, "unresolved": unresolved,
            "groups": [{"solver": solver, "repetition": repetition, "cohort": cohort, **value}
                       for (solver, repetition, cohort), value in sorted(totals.items())]}
