#!/usr/bin/env python3
"""Admit selected inputs and assemble matched Single Query limit campaigns."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
import gzip
from itertools import combinations
import json
import math
import os
from pathlib import Path
import shlex
import subprocess
from typing import Any, Callable

import reference_fleet as fleet
from materialize_2026_selection import canonical_json
from smtcomp_2026_selection_sources import (
    OFFICIAL_COMMIT, SEEDS, SOURCE_SHA256, SOURCE_URL_PREFIX,
)


LIMITS = (60, 1200)
VIEWS = ("sequential", "parallel", "sat", "unsat", "24")
ANSWERS = {"sat", "unsat"}
MEASURED = {"completed", "timeout", "memout", "crash", "malformed"}
FAULTS = {"unavailable", "pin_drift", "input_unavailable", "input_pin_drift",
          "harness_error", "harness_timeout", "artifact_veto", "unsupported"}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _hash(value: Any) -> str:
    return fleet.digest_bytes(fleet.canonical(value))


def _pin(path: str | Path, sha256: str) -> None:
    _require(isinstance(sha256, str) and fleet.SHA256.fullmatch(sha256) is not None,
             "invalid SHA256 pin")
    _require(fleet.pinned_file(path, sha256) is None, f"missing or drifted pin: {path}")


def admit(manifest_path: Path, selected_ids: list[str], *, logic: str = "QF_UF",
          transforms: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    """Bind the complete selected logic population to original and execution bytes."""
    manifest_path = Path(manifest_path).absolute()
    manifest = json.loads(manifest_path.read_text())
    _require(manifest.get("schema") == "axiom-smtcomp-2026-selection-v1" and
             manifest.get("official_commit") == OFFICIAL_COMMIT and
             manifest.get("official_sources") ==
             {name: {"url": SOURCE_URL_PREFIX + name, "sha256": sha}
              for name, sha in SOURCE_SHA256.items()}, "selection source identity differs")
    benchmarks = manifest["benchmarks"]
    _require(fleet.digest_bytes(canonical_json(benchmarks)) == manifest.get("selection_sha256"),
             "selection benchmark hash differs")
    selected = {row["id"]: row for row in benchmarks}
    _require(len(selected) == len(benchmarks), "duplicate manifest identity")
    expected = {key for key, row in selected.items()
                if key.startswith(f"non-incremental/{logic}/") and "SingleQuery" in row["tracks"]}
    _require(expected and len(selected_ids) == len(set(selected_ids)) and
             set(selected_ids) == expected, "selected identities do not reconcile exactly")
    _pin(fleet.DIVISIONS, fleet.DIVISIONS_SHA256)
    divisions = json.loads(fleet.DIVISIONS.read_text())["SingleQuery"]
    division = next((name for name, logics in divisions.items() if logic in logics), None)
    _require(division is not None, "unmapped logic")
    receipts = {r["original_id"]: r for r in transforms or []}
    _require(transforms is None or (len(receipts) == len(transforms) and
             set(receipts) == expected), "transform identities differ")
    members = []
    for key in sorted(expected):
        row = selected[key]
        _require(row["status"] in (*ANSWERS, "unknown") and
                 row["tracks"]["SingleQuery"]["division"] == division,
                 "selected status or division differs")
        parts = key.split("/")
        _require(all(part and part not in (".", "..") and "\\" not in part
                     for part in parts), "unsafe selected identity")
        original = manifest_path.parent / "inputs" / key
        _pin(original, row["input"]["sha256"])
        _require(original.stat().st_size == row["input"]["bytes"], "original byte count differs")
        receipt = receipts.get(key)
        path, sha = str(original), row["input"]["sha256"]
        if receipt is not None:
            _require(receipt.get("original_sha256") == sha, "transform original hash differs")
            scrambler = receipt["scrambler"]
            _pin(scrambler["binary"], scrambler["binary_sha256"])
            seed = scrambler["seed"]
            _require(type(seed) is int and seed in manifest.get("seeds", []) and
                     seed in SEEDS and scrambler["argv"] ==
                     [scrambler["binary"], "-term_annot", "pattern", "-seed", str(seed)],
                     "transform seed or argv differs")
            path, sha = receipt["scrambled_path"], receipt["scrambled_sha256"]
            _require(Path(path).resolve() != original.resolve(), "transform reuses original path")
            _pin(path, sha)
        members.append({"id": "case-" + fleet.digest_bytes(key.encode()), "official_id": key,
                        "logic": logic, "official_division": division, "status": row["status"],
                        "original_path": str(original), "original_sha256": row["input"]["sha256"],
                        "path": path, "sha256": sha, "transform": receipt})
    return {"schema": "axiom-x11-admission-v1", "manifest_path": str(manifest_path),
            "manifest_sha256": fleet.digest_file(manifest_path), "logic": logic,
            "official_division": division, "population": f"{logic}-only diagnostic subset",
            "variant": "scrambled" if transforms is not None else "original",
            "selected_count": len(members), "unknown_selected": sum(
                m["status"] == "unknown" for m in members), "members": members,
            "full_division_claim": False, "best_overall_claim": False}


def transform_receipts(manifest_path: Path, selected_ids: list[str], scrambled_root: Path,
                       scrambler: Path, seed: int) -> list[dict[str, Any]]:
    """Replay the pinned scrambler against existing copies without invoking a solver."""
    admission = admit(manifest_path, selected_ids)
    scrambler = scrambler.absolute()
    _require(seed in SEEDS, "unregistered scramble seed")
    pin = fleet.digest_file(scrambler)
    _pin(scrambler, pin)
    argv = [str(scrambler), "-term_annot", "pattern", "-seed", str(seed)]
    receipts = []
    for member in admission["members"]:
        original = Path(member["original_path"])
        scrambled = scrambled_root.absolute() / member["official_id"]
        with original.open("rb") as source:
            replay = subprocess.run(argv, stdin=source, capture_output=True, check=True)
        sha = fleet.digest_bytes(replay.stdout)
        _pin(scrambled, sha)
        receipts.append({"original_id": member["official_id"],
                         "original_sha256": member["original_sha256"],
                         "scrambled_path": str(scrambled), "scrambled_sha256": sha,
                         "scrambler": {"binary": str(scrambler), "binary_sha256": pin,
                                       "argv": argv, "seed": seed},
                         "verification": "replayed-byte-identical"})
    _pin(scrambler, pin)
    return receipts


def campaign_plan(admission: dict[str, Any], solvers: dict[str, Any], bindings: dict[str, str],
                  candidate: str, build_receipt: dict[str, Any], resources: dict[str, Any], *,
                  required_leaders: list[str], published_fallback: Any = None,
                  published_source_dir: Path | None = None) -> dict[str, Any]:
    """Freeze candidate, fleet and a counterbalanced complete two-limit schedule."""
    _require(candidate in solvers and len(solvers) >= 2, "candidate and references required")
    _require(resources.keys() == {"cores", "memory_bytes"}, "fixed resources differ")
    members = admission["members"]
    _require(members and len({m["id"] for m in members}) == len(members), "empty or duplicate members")
    cases = [{k: m[k] for k in ("id", "path", "sha256", "official_id")} |
             {"format": "smt2"} for m in members]
    job = {"fleet": solvers, "bindings": bindings, "cases": cases,
           "limits": {**resources, "wall_seconds": LIMITS[0], "cpu_seconds": LIMITS[0]}}
    fleet.validate_job(job)
    _require(all(s["format"] == "smt2" for s in solvers.values()), "incompatible solver format")
    _require(build_receipt.get("binary_sha256") == solvers[candidate]["binary_sha256"] and
             build_receipt.get("config_sha256") == _hash(solvers[candidate]) and
             build_receipt.get("source_closure") and
             type(build_receipt.get("effective_features")) is list and
             build_receipt.get("actual_checker_level") in {"Full", "Lemma", "Trusted"} and
             type(build_receipt.get("supported_logics")) is list,
             "candidate build receipt is incomplete")
    for source in build_receipt["source_closure"]:
        _pin(source["path"], source["sha256"])
    _require(type(required_leaders) is list and all(isinstance(n, str) and n
             for n in required_leaders), "explicit leader coverage required")
    if published_source_dir is not None:
        original_job = deepcopy(job)
        for case, member in zip(original_job["cases"], members):
            case.update(path=member["original_path"], sha256=member["original_sha256"])
        evidence, _, published_rows = fleet.published_evidence(
            original_job, admission["manifest_path"], published_source_dir)
        published_fallback = {"evidence": evidence, "rows": [
            {"track": track, "official_id": case,
             "solver": solver, **row} for (track, case, solver), row in sorted(published_rows.items())]}
        required_leaders = sorted(set(required_leaders) | set(
            fleet.published_leaders([admission["official_division"]]).values()))
    names = sorted(solvers)
    schedule = []
    for index, case in enumerate(cases):
        order = names[index % len(names):] + names[:index % len(names)]
        if (index // len(names)) % 2:
            order.reverse()
        limits = LIMITS if index % 2 == 0 else tuple(reversed(LIMITS))
        for limit in limits:
            for name in order if limit == limits[0] else reversed(order):
                schedule.append({"case": case["id"], "solver": name, "limit": limit})
    plan = deepcopy({"schema": "axiom-x11-plan-v1", "admission": admission, "job": job,
                     "candidate": candidate, "build_receipt": build_receipt,
                     "required_leaders": required_leaders, "published_fallback": published_fallback,
                     "schedule": schedule})
    plan["plan_sha256"] = _hash(plan)
    return plan


def run_campaign(plan: dict[str, Any], output_root: Path, *,
                 runner: Callable | None = None) -> dict[str, Any]:
    """Execute real fresh requests through the fleet and retain each runner directory."""
    _require(plan["plan_sha256"] == _hash({k: v for k, v in plan.items()
                                         if k != "plan_sha256"}), "plan drift")
    output_root = Path(output_root)
    _require(output_root.is_absolute() and not output_root.exists(), "output must be unused and absolute")
    originals = admit(Path(plan["admission"]["manifest_path"]),
                      [m["official_id"] for m in plan["admission"]["members"]],
                      logic=plan["admission"]["logic"], transforms=(
                          [m["transform"] for m in plan["admission"]["members"]]
                          if plan["admission"]["variant"] == "scrambled" else None))
    _require(originals == plan["admission"], "admission drift")
    for source in plan["build_receipt"]["source_closure"]:
        _pin(source["path"], source["sha256"])
    output_root.mkdir(mode=0o700)
    (output_root / "requests").mkdir()
    manifest_path = output_root / "manifest.json"
    evidence_kind = "measured" if runner is None else "fixture"
    manifest_path.write_bytes(fleet.canonical({"plan": plan, "evidence_kind": evidence_kind,
                                             "requests": []}) + b"\n")
    active = output_root / "active"
    execute = runner or fleet.run_job
    rows = []
    cases = {c["id"]: c for c in plan["job"]["cases"]}
    for index, scheduled in enumerate(plan["schedule"]):
        name, case_id, limit = (scheduled[k] for k in ("solver", "case", "limit"))
        job = {"fleet": {name: plan["job"]["fleet"][name]},
               "bindings": {name: plan["job"]["bindings"][name]}, "cases": [cases[case_id]],
               "limits": {**plan["job"]["limits"], "wall_seconds": limit, "cpu_seconds": limit}}
        summary = execute(job, active)
        retained = output_root / "requests" / str(index)
        os.rename(active, retained)
        for relative in summary["records"]:
            path = retained / relative
            try:
                qualification = json.loads(path.read_text())
            except (ValueError, UnicodeError):
                qualification = None
            rows.append({**scheduled, "qualification": qualification,
                         "qualification_path": str(path),
                         "qualification_sha256": fleet.digest_file(path),
                         "evidence_kind": evidence_kind})
        if summary["records"] and any(isinstance(row["qualification"], dict) and
                row["qualification"].get("status") in ("harness_error", "harness_timeout")
                for row in rows[-len(summary["records"]):]):
            break
    manifest_path.write_bytes(fleet.canonical({"plan": plan, "evidence_kind": evidence_kind,
        "requests": [{k: r[k] for k in ("case", "solver", "limit", "qualification_path", "qualification_sha256")}
                     for r in rows]}) + b"\n")
    manifest_sha256 = fleet.digest_file(manifest_path)
    for row in rows:
        row.update(manifest_path=str(manifest_path), manifest_sha256=manifest_sha256)
    with gzip.open(output_root / "rows.tsv.gz", "wt") as target:
        target.write("case\tsolver\tlimit\tqualification_json\n")
        for row in rows:
            target.write(f"{row['case']}\t{row['solver']}\t{row['limit']}\t" +
                         json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")
    report = campaign_report(plan, rows)
    (output_root / "summary.json").write_bytes(fleet.canonical(report) + b"\n")
    (output_root / "independent-score.json").write_bytes(fleet.canonical(report["audit"]) + b"\n")
    return report


def _number(value: Any) -> bool:
    try:
        return type(value) in (int, float) and math.isfinite(value) and value >= 0
    except OverflowError:
        return False


def _parse_runner_evidence(adapter: Any) -> tuple[dict[str, str], bytes, list[str]]:
    _require(isinstance(adapter, dict), "invalid runner record")
    command = adapter["command"]
    _require(isinstance(command, list) and command and
             all(isinstance(arg, str) and arg and "\0" not in arg for arg in command),
             "invalid runner command")
    _require(command.count("--") == 1, "invalid runner command separator")
    separator = command.index("--")
    _require(separator > 0 and separator + 1 < len(command), "missing runner executable")
    options = command[:separator]
    resources = {}
    fixed_command = list(command)
    for flag in ("--timelimit", "--walltimelimit", "--memlimit"):
        _require(options.count(flag) == 1, f"missing or duplicate {flag}")
        index = options.index(flag)
        _require(index + 1 < len(options) and not options[index + 1].startswith("--"),
                 f"missing value for {flag}")
        resources[flag] = options[index + 1]
        if flag != "--memlimit":
            fixed_command[index + 1] = "{limit}s"
    supervisor, outcome = adapter["supervisor"], adapter["outcome"]
    _require(isinstance(supervisor, dict) and isinstance(outcome, dict),
             "invalid runner accounting")
    cleanup, metrics, fields = (supervisor["cgroup_after_cleanup"],
                                outcome["metrics"], outcome["runner_fields"])
    _require(isinstance(cleanup, dict) and isinstance(metrics, dict) and
             isinstance(fields, dict) and isinstance(cleanup.get("pids", []), list),
             "invalid runner accounting structure")
    _require(type(supervisor["runner_returncode"]) is int and
             type(cleanup["populated"]) is bool, "invalid supervisor accounting")
    for name in ("wall", "cpu", "peak_memory"):
        metric = metrics[name]
        _require(isinstance(metric, dict) and metric.get("available") is True and
                 _number(metric.get("value")), f"invalid {name} accounting")
    _require(all(isinstance(k, str) and isinstance(v, str) for k, v in fields.items()),
             "invalid runner fields")
    for name in ("returnvalue", "exitsignal"):
        if name in fields:
            _require(fields[name].isascii() and fields[name].isdigit() and
                     (name != "exitsignal" or int(fields[name]) > 0), f"invalid {name}")
    _require(("returnvalue" in fields) != ("exitsignal" in fields), "invalid tool exit status")
    for name, unit, metric_name in (("walltime", "s", "wall"), ("cputime", "s", "cpu"),
                                   ("memory", "B", "peak_memory")):
        if name in fields:
            errors = []
            parsed = fleet.run.metric(fields, name, unit, errors)
            _require(not errors and _number(parsed["value"]) and
                     parsed["value"] == metrics[metric_name]["value"], f"invalid {name}")
    prefix = shlex.join(command[separator + 1:]).encode() + fleet.run.OUTPUT_SEPARATOR
    return resources, prefix, fixed_command


def _runner_evidence(row: dict[str, Any], qualification: dict[str, Any]) -> list[str]:
    request = qualification["request"]
    _pin(row["qualification_path"], row["qualification_sha256"])
    path = Path(row["qualification_path"])
    _require(json.loads(path.read_text()) == qualification, "qualification content drift")
    root = path.parent
    _pin(root / "tool.output", qualification["output_sha256"])
    adapter = json.loads((root / "result.json").read_text())
    resources, prefix, fixed_command = _parse_runner_evidence(adapter)
    raw_request = json.loads((root / "request.json").read_text())
    _require(raw_request["argv"] == request["argv"] and raw_request["env"] == request["env"] and
             raw_request["physical_cores"] == request["limits"]["cores"] and
             all(raw_request[k] == request["limits"][k] for k in
                 ("wall_seconds", "cpu_seconds", "memory_bytes")) and
             adapter["solver_argv"] == request["argv"] and adapter["solver_env"] == request["env"] and
             adapter["adapter_revision_sha256"] == request["adapter_revision_sha256"] and
             _hash(adapter["command"]) == request["runner_argv_sha256"], "runner request drift")
    supervisor, outcome = adapter["supervisor"], adapter["outcome"]
    _require(not adapter.get("error") and outcome["accounting_valid"] is True and
             outcome["tool_output_header_valid"] is True and supervisor["runner_returncode"] == 0 and
             supervisor["cgroup_after_cleanup"]["populated"] is False and
             not supervisor["cgroup_after_cleanup"].get("pids") and
             not any(supervisor.get(f) for f in ("cleanup_failed", "cleanup_intervened",
                 "interrupted", "supervisor_deadline_hit", "supervisor_error")), "invalid runner evidence")
    for name, field in (("wall", "wall_seconds"), ("cpu", "cpu_seconds"), ("peak_memory", "peak_memory_bytes")):
        _require(outcome["metrics"][name]["available"] is True and
                 outcome["metrics"][name]["value"] == qualification[field], "runner accounting drift")
    _require(resources["--timelimit"] == f"{request['limits']['cpu_seconds']}s" and
             resources["--walltimelimit"] == f"{request['limits']['wall_seconds']}s" and
             resources["--memlimit"] == f"{request['limits']['memory_bytes']}B",
             "runner resource drift")
    output = (root / "tool.output").read_bytes()
    _require(output.startswith(prefix) and fleet.classify_output("smt2", output[len(prefix):],
             outcome["runner_fields"]) == (qualification["status"], qualification["logical"]),
             "runner answer drift")
    return fixed_command


def join_matrix(plan: dict[str, Any], rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Retain all observed rows and mark every missing, duplicate or drifted request."""
    expected = {(m["id"], s, limit) for m in plan["admission"]["members"]
                for s in plan["job"]["fleet"] for limit in LIMITS}
    grouped = defaultdict(list)
    issues = []
    cases = {c["id"]: c for c in plan["job"]["cases"]}
    manifests = {}
    paths = Counter(row.get("qualification_path") for row in rows if isinstance(row, dict) and
                    isinstance(row.get("qualification_path"), str))
    commands = {}
    for index, row in enumerate(rows):
        if (not isinstance(row, dict) or type(row.get("case")) is not str or
                type(row.get("solver")) is not str or type(row.get("limit")) is not int):
            issues.append({"row": index, "reason": "malformed_record"})
            continue
        key = (row.get("case"), row.get("solver"), row.get("limit"))
        grouped[key].append(row)
        if key not in expected:
            issues.append({"key": list(key), "reason": "unexpected"})
    accepted = {}
    runtime = None
    for key in sorted(expected):
        items = grouped[key]
        reason = None
        if len(items) != 1:
            reason = "missing" if not items else "duplicate"
        else:
            row = items[0]
            try:
                q, request = row["qualification"], row["qualification"]["request"]
                case = cases[key[0]]
                solver = plan["job"]["fleet"][key[1]]
                limits = {**plan["job"]["limits"], "wall_seconds": key[2], "cpu_seconds": key[2]}
                argv = [plan["job"]["bindings"][key[1]], *(arg.replace("{input}", case["path"])
                                                          for arg in solver["arguments"])]
                if (row.get("evidence_kind") not in {"measured", "fixture"} or
                        paths.get(row.get("qualification_path"), 0) != 1):
                    reason = "reused_or_missing_request_evidence"
                elif (request["case"] != key[0] or request["solver"] != key[1] or
                        request["binary"] != argv[0] or request["binary_sha256"] != solver["binary_sha256"] or
                        request["config_sha256"] != _hash(solver) or request["input_sha256"] != case["sha256"] or
                        request["limits"] != limits or request["resources_sha256"] != _hash(limits) or
                        request["argv"] != argv or request["command_sha256"] !=
                        _hash({"argv": argv, "env": request["env"]})):
                    reason = "request_drift"
                elif q["status"] not in MEASURED or q.get("artifact_validation") in {"invalid", "unvalidated", "malformed"}:
                    reason = q["status"] if q["status"] in FAULTS else "invalid_terminal"
                elif any(not _number(q.get(field)) for field in
                         ("wall_seconds", "cpu_seconds", "peak_memory_bytes")):
                    reason = "invalid_accounting"
                elif (q["runner_returncode"] != 0 or
                      q["status"] == "malformed" or
                      (q["status"] == "completed" and q["logical"] not in (*ANSWERS, "unknown")) or
                      (q["status"] != "completed" and q["logical"] is not None)):
                    reason = "invalid_output"
                elif runtime is not None and runtime != request["runtime"]:
                    reason = "runtime_drift"
                elif request["runtime"]["version"] != fleet.BENCH_EXEC_VERSION:
                    reason = "runtime_drift"
                elif request["adapter_revision_sha256"] != request["runtime"]["adapter_revision_sha256"]:
                    reason = "adapter_drift"
                else:
                    runtime = request["runtime"]
                    manifest_key = (row["manifest_path"], row["manifest_sha256"])
                    if manifest_key not in manifests:
                        _pin(*manifest_key)
                        manifest = json.loads(Path(row["manifest_path"]).read_text())
                        _require(manifest["plan"] == plan, "execution plan drift")
                        manifests[manifest_key] = (manifest["evidence_kind"], {
                            (r["case"], r["solver"], r["limit"]): r for r in manifest["requests"]})
                    kind, retained = manifests[manifest_key]
                    _require(kind == row["evidence_kind"] and retained.get(key) ==
                             {k: row[k] for k in ("case", "solver", "limit", "qualification_path", "qualification_sha256")},
                             "execution manifest drift")
                    if row["evidence_kind"] == "measured" or (Path(row["qualification_path"]).parent / "result.json").exists():
                        commands[key] = _runner_evidence(row, q)
            except (KeyError, TypeError, ValueError, OSError, StopIteration):
                reason = "malformed_record"
        if reason:
            issues.append({"key": list(key), "reason": reason})
        else:
            accepted[key] = items[0]["qualification"]
    for member in plan["admission"]["members"]:
        for name in plan["job"]["fleet"]:
            keys = [(member["id"], name, limit) for limit in LIMITS]
            if all(key in accepted for key in keys):
                requests = [accepted[key]["request"] for key in keys]
                fixed = [{k: v for k, v in r.items() if k not in
                          {"limits", "resources_sha256", "runner_argv_sha256"}} for r in requests]
                if fixed[0] != fixed[1] or (all(k in commands for k in keys) and
                                           commands[keys[0]] != commands[keys[1]]):
                    issues.append({"key": [member["id"], name], "reason": "paired_drift"})
                    for key in keys:
                        del accepted[key]
    return {"expected": len(expected), "observed": len(rows), "issues": issues,
            "complete": not issues and len(rows) == len(expected), "accepted": accepted}


def _diagnostics(plan: dict[str, Any], joined: dict[str, Any], limit: int) -> dict[str, Any]:
    from best_overall_score import (
        SCHEMA, diagnostic_points, score, status_resolution, validate_input, view_contribution,
    )

    admission = plan["admission"]
    label = f"{admission['official_division']} [{admission['population']}]"
    members = admission["members"]
    names = sorted(plan["job"]["fleet"])
    data = {"schema": SCHEMA, "population": admission["population"],
            "benchmarks": [{"track": "SingleQuery", "division": label, "logic": m["logic"],
                            "id": m["official_id"], "status": m["status"],
                            "official_division": m["official_division"]} for m in members],
            "entrants": [{"track": "SingleQuery", "division": label, "solver": n,
                          "team": n, "competitive": True} for n in names],
            "outcomes": [], "limits": {"SingleQuery": {"wall_seconds": limit,
                         "cores": len(plan["job"]["limits"]["cores"])}}}
    for m in members:
        for name in names:
            q = joined["accepted"].get((m["id"], name, limit), {})
            data["outcomes"].append({"track": "SingleQuery", "id": m["official_id"],
                "solver": name, "answer": q.get("logical") or "unknown",
                "wall_seconds": q.get("wall_seconds", 0), "cpu_seconds": q.get("cpu_seconds", 0)})
    benchmarks, entrants, outcomes = validate_input(data)
    removed_identities, truth_by_identity = status_resolution(benchmarks, entrants, outcomes)
    scored = score(data)
    removed = {identity for _, identity in removed_identities}
    truth = {identity: value for (_, identity), value in truth_by_identity.items()}
    retained = [m for m in members if m["official_id"] not in removed]
    results = {}
    contributions = {}
    for view in VIEWS:
        results[view], contributions[view] = {}, {}
        visible = [m for m in retained if view not in ANSWERS or truth[m["official_id"]] == view]
        for name in names:
            totals = {"errors": 0, "correct": 0, "solved": 0, "wall_seconds": 0.0,
                      "cpu_seconds": 0.0, "solved_wall_seconds": 0.0,
                      "solved_cpu_seconds": 0.0, "par2_seconds": 0.0}
            per_instance = {}
            for m in visible:
                q = joined["accepted"].get((m["id"], name, limit), {})
                identity = ("SingleQuery", m["official_id"])
                outcome = outcomes[(*identity, name)]
                item = view_contribution("SingleQuery", view, benchmarks[identity], outcome,
                                         truth[m["official_id"]], limit)
                for field in ("errors", "correct", "wall_seconds", "cpu_seconds", "par2_seconds"):
                    totals[field] += item[field]
                totals["solved"] += int(item["solved"])
                if item["solved"]:
                    totals["solved_wall_seconds"] += item["wall_seconds"]
                    totals["solved_cpu_seconds"] += item["cpu_seconds"]
                per_instance[m["official_id"]] = {k: item[k] for k in
                    ("errors", "correct", "solved", "wall_seconds", "cpu_seconds", "par2_seconds")} | {
                    "status": q.get("status", "missing"), "logical": q.get("logical")}
            denominator = len(retained)
            totals["denominator"] = denominator
            totals["diagnostic_points"] = diagnostic_points(totals["correct"], totals["errors"], denominator)
            results[view][name] = totals
            contributions[view][name] = per_instance
    return {"selected_count": len(members), "retained_count": len(retained),
            "known_status_errors": {name: sum(m["status"] in ANSWERS and
                (q := joined["accepted"].get((m["id"], name, limit), {})).get("logical") in ANSWERS and
                q["logical"] != m["status"] for m in members) for name in names},
            "removed_disagreements": sorted(removed), "truth": truth, "views": results,
            "contributions": contributions, "scorer_input": data, "scorer_output": scored,
            "status_counts": {name: dict(Counter(joined["accepted"].get(
                (m["id"], name, limit), {}).get("status", "missing") for m in members)) for name in names}}


def _order(left: dict[str, Any], right: dict[str, Any], view: str) -> int:
    time = "cpu_seconds" if view == "sequential" else "wall_seconds"
    a, b = (-left["diagnostic_points"], left[time]), (-right["diagnostic_points"], right[time])
    return (a > b) - (a < b)


def campaign_report(plan: dict[str, Any], rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Join, score and independently audit a frozen diagnostic population."""
    joined = join_matrix(plan, rows)
    if plan["plan_sha256"] != _hash({k: v for k, v in plan.items() if k != "plan_sha256"}):
        joined["issues"].append({"reason": "plan_drift"})
        joined["complete"] = False
    limits = {str(limit): _diagnostics(plan, joined, limit) for limit in LIMITS}
    orders, changes = {}, []
    for view in VIEWS:
        orders[view] = []
        for left, right in combinations(sorted(plan["job"]["fleet"]), 2):
            pair = {"left": left, "right": right}
            for limit in LIMITS:
                stats = limits[str(limit)]["views"][view]
                pair[str(limit)] = _order(stats[left], stats[right], view)
            orders[view].append(pair)
            if pair["60"] != pair["1200"]:
                witnesses = []
                for member in plan["admission"]["members"]:
                    key = member["official_id"]
                    before = {name: limits["60"]["contributions"][view][name].get(key)
                              for name in (left, right)}
                    after = {name: limits["1200"]["contributions"][view][name].get(key)
                             for name in (left, right)}
                    if before != after:
                        witnesses.append({"official_id": key, "60": before, "1200": after})
                changes.append({"view": view, **pair, "kind": "reversal" if
                                pair["60"] * pair["1200"] == -1 else "tie_transition",
                                "witnesses": witnesses})
    audit = independent_audit(plan, rows)
    mismatches = []
    for limit in LIMITS:
        a, b = limits[str(limit)], audit["limits"][str(limit)]
        for field in ("selected_count", "retained_count", "removed_disagreements", "known_status_errors", "status_counts", "views"):
            if a[field] != b[field]:
                mismatches.append(f"{limit}/{field}")
        for view, result in a["scorer_output"].get("standings", {}).get("SingleQuery", {}).items():
            for row in result["divisions"]:
                stats = b["views"][view][row["solver"]]
                if any(row[field] != stats[field] for field in ("errors", "correct", "denominator",
                       "cpu_seconds", "wall_seconds", "par2_seconds")) or row["points"] != stats["diagnostic_points"]:
                    mismatches.append(f"{limit}/{view}/{row['solver']}/scorer")
            time_field = "cpu_seconds" if view == "sequential" else "wall_seconds"
            ranked = sorted(result["divisions"], key=lambda row: (
                -b["views"][view][row["solver"]]["diagnostic_points"],
                b["views"][view][row["solver"]][time_field], row["solver"]))
            if [r["solver"] for r in result["ranking"]] != [r["solver"] for r in ranked]:
                mismatches.append(f"{limit}/{view}/scorer_ranking")
    if orders != audit["pairwise_orders"]:
        mismatches.append("pairwise_orders")
    if sorted(joined["accepted"]) != [tuple(key) for key in audit["accepted_keys"]]:
        mismatches.append("accepted_keys")
    missing_leaders = sorted(set(plan["required_leaders"]) -
        {s.get("published_solvers", {}).get("SingleQuery", name)
         for name, s in plan["job"]["fleet"].items()})
    errors = any(count for entry in limits.values() for count in entry["known_status_errors"].values())
    receipt = plan["build_receipt"]
    supported = (plan["admission"]["logic"] in receipt["supported_logics"] and
                 receipt.get("sat_original_query_checked") is True and
                 receipt.get("unsat_runtime_checked") is True and
                 receipt["actual_checker_level"] != "Trusted")
    measured = bool(rows) and all(isinstance(r, dict) and r.get("evidence_kind") == "measured" for r in rows)
    verified = (joined["complete"] and not mismatches and not errors and not missing_leaders and
                not plan["admission"]["unknown_selected"] and supported and measured)
    residue = sorted(m["official_id"] for m in plan["admission"]["members"] if any(
        not limits["60"]["contributions"]["parallel"][name].get(m["official_id"], {}).get("solved")
        for name in plan["job"]["fleet"]))
    report = {"schema": "axiom-x11-report-v1", "population": plan["admission"]["population"],
        "plan_sha256": plan["plan_sha256"], "candidate": plan["candidate"],
        "solvers": sorted(plan["job"]["fleet"]), "variant": plan["admission"]["variant"],
        "official_division": plan["admission"]["official_division"],
        "full_division_claim": False, "best_overall_claim": False,
        "matrix": {k: v for k, v in joined.items() if k != "accepted"},
        "raw_status_counts": dict(Counter(r["qualification"]["status"]
            if isinstance(r, dict) and isinstance(r.get("qualification"), dict) and
            isinstance(r["qualification"].get("status"), str) else "malformed_record" for r in rows)),
        "limits": limits, "pairwise_orders": orders, "changes": changes,
        "audit": audit, "audit_matches": not mismatches, "audit_mismatches": mismatches,
        "missing_leaders": missing_leaders, "published_fallback": plan["published_fallback"],
        "candidate_supported": supported, "evidence_kind": "measured" if measured else "fixture",
        "verified": verified, "route_recommendation": None,
        "budget": {"fresh_60_union_residue": residue,
                   "long_residue_reservation_seconds": LIMITS[1] * len(residue) * len(plan["job"]["fleet"]),
                   "long_requests_required": len(plan["admission"]["members"]) * len(plan["job"]["fleet"])}}
    if verified:
        report["route_recommendation"] = ("use 1200 seconds" if any(
            c["kind"] == "reversal" for c in changes) else "none observed for this frozen population/fleet/variant")
    return report


def independent_audit(plan: dict[str, Any], rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Recompute Single Query contributions and orders directly from raw qualifications."""
    import hashlib

    def digest(value: Any) -> str:
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    def numeric(value: Any) -> bool:
        try:
            return type(value) in (int, float) and math.isfinite(value) and value >= 0
        except OverflowError:
            return False

    members, solvers = plan["admission"]["members"], sorted(plan["job"]["fleet"])
    cases = {c["id"]: c for c in plan["job"]["cases"]}
    observations = defaultdict(list)
    paths = Counter(r.get("qualification_path") for r in rows if isinstance(r, dict) and
                    isinstance(r.get("qualification_path"), str))
    for row in rows:
        if (not isinstance(row, dict) or type(row.get("case")) is not str or
            type(row.get("solver")) is not str or type(row.get("limit")) is not int):
            continue
        observations[(row.get("case"), row.get("solver"), row.get("limit"))].append(row)
    accepted = {}
    commands = {}
    manifests = {}
    runtime = None
    for m in sorted(members, key=lambda m: m["id"]):
        for name in solvers:
            for limit in (60, 1200):
                key = (m["id"], name, limit)
                if len(observations[key]) != 1:
                    continue
                row = observations[key][0]
                try:
                    q, r = row["qualification"], row["qualification"]["request"]
                    solver, case = plan["job"]["fleet"][name], cases[m["id"]]
                    resources = dict(plan["job"]["limits"], wall_seconds=limit, cpu_seconds=limit)
                    argv = [plan["job"]["bindings"][name]] + [a.replace("{input}", case["path"])
                                                               for a in solver["arguments"]]
                    if (row.get("evidence_kind") not in {"measured", "fixture"} or
                        paths.get(row.get("qualification_path"), 0) != 1 or
                        r["case"] != m["id"] or r["solver"] != name or r["binary"] != argv[0] or
                        r["binary_sha256"] != solver["binary_sha256"] or r["config_sha256"] != digest(solver) or
                        r["input_sha256"] != case["sha256"] or r["limits"] != resources or
                        r["resources_sha256"] != digest(resources) or r["argv"] != argv or
                        r["command_sha256"] != digest({"argv": argv, "env": r["env"]}) or
                        q["status"] not in {"completed", "timeout", "memout", "crash"} or
                        q.get("artifact_validation") in {"invalid", "unvalidated", "malformed"} or
                        any(not numeric(q.get(f)) for f in ("wall_seconds", "cpu_seconds", "peak_memory_bytes")) or
                        q["runner_returncode"] != 0 or
                        (q["status"] == "completed" and q["logical"] not in {"sat", "unsat", "unknown"}) or
                        (q["status"] != "completed" and q["logical"] is not None) or
                        (runtime is not None and runtime != r["runtime"]) or
                        r["runtime"]["version"] != fleet.BENCH_EXEC_VERSION or
                        r["adapter_revision_sha256"] != r["runtime"]["adapter_revision_sha256"]):
                        continue
                    runtime = r["runtime"]
                    manifest_key = (row["manifest_path"], row["manifest_sha256"])
                    if manifest_key not in manifests:
                        manifest_path = Path(row["manifest_path"])
                        manifest = json.loads(manifest_path.read_text())
                        if (hashlib.sha256(manifest_path.read_bytes()).hexdigest() != row["manifest_sha256"] or
                            manifest["plan"] != plan):
                            continue
                        manifests[manifest_key] = (manifest["evidence_kind"], {
                            (r["case"], r["solver"], r["limit"]): r for r in manifest["requests"]})
                    kind, retained_requests = manifests[manifest_key]
                    if (kind != row["evidence_kind"] or retained_requests.get(key) !=
                        {f: row[f] for f in ("case", "solver", "limit", "qualification_path", "qualification_sha256")}):
                        continue
                    if row["evidence_kind"] == "measured" or (Path(row["qualification_path"]).parent / "result.json").exists():
                        path = Path(row["qualification_path"])
                        if (hashlib.sha256(path.read_bytes()).hexdigest() != row["qualification_sha256"] or
                            json.loads(path.read_text()) != q or
                            hashlib.sha256((path.parent / "tool.output").read_bytes()).hexdigest() != q["output_sha256"]):
                            continue
                        adapter = json.loads((path.parent / "result.json").read_text())
                        resource_args, prefix, fixed_command = _parse_runner_evidence(adapter)
                        raw_request = json.loads((path.parent / "request.json").read_text())
                        if (raw_request["argv"] != r["argv"] or raw_request["env"] != r["env"] or
                            raw_request["physical_cores"] != r["limits"]["cores"] or
                            any(raw_request[f] != r["limits"][f] for f in
                                ("wall_seconds", "cpu_seconds", "memory_bytes")) or
                            adapter["solver_argv"] != r["argv"] or adapter["solver_env"] != r["env"] or
                            adapter["adapter_revision_sha256"] != r["adapter_revision_sha256"] or
                            digest(adapter["command"]) != r["runner_argv_sha256"]):
                            continue
                        s, o = adapter["supervisor"], adapter["outcome"]
                        if (adapter.get("error") or o["accounting_valid"] is not True or
                            o["tool_output_header_valid"] is not True or
                            s["runner_returncode"] != 0 or
                            s["cgroup_after_cleanup"]["populated"] is not False or
                            s["cgroup_after_cleanup"].get("pids") or any(s.get(f) for f in
                            ("cleanup_failed", "cleanup_intervened", "interrupted", "supervisor_deadline_hit", "supervisor_error"))):
                            continue
                        if any(o["metrics"][f]["available"] is not True or
                               o["metrics"][f]["value"] != q[k] for f, k in
                               (("wall", "wall_seconds"), ("cpu", "cpu_seconds"), ("peak_memory", "peak_memory_bytes"))):
                            continue
                        if (resource_args["--timelimit"] != f"{r['limits']['cpu_seconds']}s" or
                            resource_args["--walltimelimit"] != f"{r['limits']['wall_seconds']}s" or
                            resource_args["--memlimit"] != f"{r['limits']['memory_bytes']}B"):
                            continue
                        output_bytes = (path.parent / "tool.output").read_bytes()
                        if not output_bytes.startswith(prefix):
                            continue
                        fields = o["runner_fields"]
                        reason = fields.get("terminationreason")
                        lines = [line.strip() for line in output_bytes[len(prefix):].decode(
                            "utf-8", "replace").splitlines() if line.strip()]
                        if reason in {"walltime", "cputime", "softtimelimit"}:
                            status, logical = "timeout", None
                        elif reason == "memory":
                            status, logical = "memout", None
                        elif reason is not None or "exitsignal" in fields or int(fields["returnvalue"]) != 0:
                            status, logical = "crash", None
                        elif len(lines) == 1 and lines[0] in {"sat", "unsat", "unknown"}:
                            status, logical = "completed", lines[0]
                        else:
                            continue
                        if (q["status"], q["logical"]) != (status, logical):
                            continue
                        commands[key] = fixed_command
                    accepted[key] = q
                except (KeyError, TypeError, OSError, ValueError):
                    continue
            pair = [(m["id"], name, t) for t in (60, 1200)]
            if all(k in accepted for k in pair):
                fixed = [{k: v for k, v in accepted[p]["request"].items() if k not in
                          {"limits", "resources_sha256", "runner_argv_sha256"}} for p in pair]
                if fixed[0] != fixed[1] or (all(k in commands for k in pair) and
                                           commands[pair[0]] != commands[pair[1]]):
                    for p in pair:
                        del accepted[p]
    output = {}
    for limit in (60, 1200):
        sound = set(solvers)
        for m in members:
            if m["status"] in {"sat", "unsat"}:
                for name in solvers:
                    answer = accepted.get((m["id"], name, limit), {}).get("logical")
                    if answer in {"sat", "unsat"} and answer != m["status"]:
                        sound.discard(name)
        removed, truth = [], {}
        for m in members:
            status = m["status"]
            if status == "unknown":
                answers = {accepted.get((m["id"], n, limit), {}).get("logical") for n in sound}
                if "sat" in answers and "unsat" in answers:
                    removed.append(m["official_id"])
                status = "sat" if "sat" in answers else "unsat" if "unsat" in answers else "unknown"
            truth[m["official_id"]] = status
        retained = [m for m in members if m["official_id"] not in removed]
        views = {}
        for view in ("sequential", "parallel", "sat", "unsat", "24"):
            views[view] = {}
            for name in solvers:
                stats = {"errors": 0, "correct": 0, "solved": 0, "wall_seconds": 0.0,
                         "cpu_seconds": 0.0, "solved_wall_seconds": 0.0,
                         "solved_cpu_seconds": 0.0, "par2_seconds": 0.0}
                for m in retained:
                    if view in {"sat", "unsat"} and truth[m["official_id"]] != view:
                        continue
                    q = accepted.get((m["id"], name, limit), {})
                    wall, cpu, answer = q.get("wall_seconds", 0), q.get("cpu_seconds", 0), q.get("logical")
                    if wall > limit or (view == "sequential" and cpu > limit) or (view == "24" and wall > 24):
                        stats["par2_seconds"] += 2 * limit
                        continue
                    if answer in {"sat", "unsat"}:
                        stats["wall_seconds"] += wall
                        stats["cpu_seconds"] += cpu
                        wrong = truth[m["official_id"]] in {"sat", "unsat"} and answer != truth[m["official_id"]]
                        if wrong:
                            stats["errors"] += 1
                            stats["par2_seconds"] += 2 * limit
                        else:
                            stats["correct"] += 1
                            stats["solved"] += 1
                            stats["solved_wall_seconds"] += wall
                            stats["solved_cpu_seconds"] += cpu
                            stats["par2_seconds"] += wall
                    else:
                        stats["par2_seconds"] += 2 * limit
                denominator = len(retained)
                stats["denominator"] = denominator
                stats["diagnostic_points"] = ((-2 if stats["errors"] else
                    (stats["correct"] / denominator) ** 2) * math.log10(denominator)) if denominator else 0.0
                views[view][name] = stats
        output[str(limit)] = {"selected_count": len(members), "retained_count": len(retained),
                              "status_counts": {name: dict(Counter(accepted.get(
                                  (m["id"], name, limit), {}).get("status", "missing") for m in members)) for name in solvers},
                              "known_status_errors": {name: sum(m["status"] in {"sat", "unsat"} and
                                  accepted.get((m["id"], name, limit), {}).get("logical") in {"sat", "unsat"} and
                                  accepted[(m["id"], name, limit)]["logical"] != m["status"]
                                  for m in members) for name in solvers},
                              "removed_disagreements": sorted(removed), "views": views}
    orders = {}
    for view in ("sequential", "parallel", "sat", "unsat", "24"):
        orders[view] = []
        time_field = "cpu_seconds" if view == "sequential" else "wall_seconds"
        for i, left in enumerate(solvers):
            for right in solvers[i + 1:]:
                pair = {"left": left, "right": right}
                for limit in (60, 1200):
                    a, b = (output[str(limit)]["views"][view][name] for name in (left, right))
                    ak, bk = (-a["diagnostic_points"], a[time_field]), (-b["diagnostic_points"], b[time_field])
                    pair[str(limit)] = -1 if ak < bk else 1 if ak > bk else 0
                orders[view].append(pair)
    return {"schema": "axiom-x11-independent-score-v1", "expected_records": len(members) * len(solvers) * 2,
            "observed_records": len(rows), "accepted_keys": [list(k) for k in sorted(accepted)],
            "limits": output, "pairwise_orders": orders}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection-manifest", type=Path, required=True)
    parser.add_argument("--selected-set", type=Path, required=True)
    parser.add_argument("--scrambled-root", type=Path, required=True)
    parser.add_argument("--scrambler", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=SEEDS[0])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    _require(args.output.is_absolute() and not args.output.exists(), "output must be unused and absolute")
    keys = ["non-incremental/QF_UF/" + line.strip() for line in args.selected_set.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    receipts = transform_receipts(args.selection_manifest, keys, args.scrambled_root, args.scrambler, args.seed)
    admission = admit(args.selection_manifest, keys, transforms=receipts)
    args.output.mkdir(parents=True, mode=0o700)
    (args.output / "transform-receipts.json").write_bytes(fleet.canonical(receipts) + b"\n")
    (args.output / "admission.json").write_bytes(fleet.canonical(admission) + b"\n")
    print(json.dumps({"selected": admission["selected_count"], "unknown_selected": admission["unknown_selected"],
                      "transforms": len(receipts), "reconciled": True, "solver_launches": 0,
                      "full_division_claim": False, "best_overall_claim": False}, sort_keys=True))


if __name__ == "__main__":
    main()
