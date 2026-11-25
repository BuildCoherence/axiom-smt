"""Score retained, audited full-corpus attempts without launching solvers."""

from collections import Counter, defaultdict
from itertools import combinations
import hashlib
import json
import math
from pathlib import Path
import stat


SOLVED = frozenset(("sat", "unsat"))
VALIDATIONS = {"sat": "valid_original_model", "unsat": "valid_original_proof"}
VALIDATION_STATUSES = frozenset((*VALIDATIONS.values(), "unvalidated", "invalid_model",
                                 "invalid_proof", "not_scheduled"))
METRICS = ("wall", "cpu", "peak_memory")
VALIDATION_STAGE_SCHEMA = "axiom-qf-uf-validation-stage-v1"
VALIDATION_LIMITS = {"original": 16_000_000, "artifact": 4_000_000_000,
                     "receipt": 1_000_000, "output": 1_000_000}
PRODUCER_KINDS = {"sat": "model_production", "unsat": "proof_production"}
CHECKER_KINDS = {"sat": ("original_model_check",),
                 "unsat": ("internal_proof_gate", "external_original_proof_check")}
VERDICTS = {"original_model_check": b"VALID\n", "internal_proof_gate": b"valid\n",
            "external_original_proof_check": b"valid\n"}


def _unique(items, key, label):
    result = {}
    for item in items:
        identity = item[key]
        if identity in result:
            raise ValueError(f"duplicate {label}: {identity}")
        result[identity] = item
    return result


def _number(value, label):
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError(f"invalid {label}")
    return value


def _is_sha256(value):
    return isinstance(value, str) and len(value) == 64 and all(
        char in "0123456789abcdef" for char in value)


def _measurements(record):
    source = record["result"]["outcome"]["metrics"]
    values = {}
    for name in METRICS:
        metric = source[name]
        if metric.get("available") is not True:
            raise ValueError(f"unavailable {name}")
        values[name] = _number(metric.get("value"), name)
    return values


def _sha256(path):
    sha = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            sha.update(block)
    return sha.hexdigest()


def _pinned_file(pin, limit, *, allow_empty=False):
    if (not isinstance(pin, dict) or set(pin) != {"path", "bytes", "sha256"} or
            not isinstance(pin["path"], str) or type(pin["bytes"]) is not int or
            not _is_sha256(pin["sha256"]) or pin["bytes"] < (0 if allow_empty else 1) or
            pin["bytes"] > limit):
        raise ValueError("invalid retained file pin")
    path = Path(pin["path"])
    if not path.is_absolute() or ".." in path.parts:
        raise ValueError("unsafe retained file path")
    current = Path("/")
    for part in path.parts[1:]:
        current /= part
        try:
            mode = current.lstat().st_mode
        except OSError as exc:
            raise ValueError("missing retained file") from exc
        if stat.S_ISLNK(mode):
            raise ValueError("linked retained file path")
    if (not stat.S_ISREG(path.stat().st_mode) or path.stat().st_size != pin["bytes"] or
            _sha256(path) != pin["sha256"]):
        raise ValueError("missing or changed retained file")
    return path


def _json_pin(pin):
    return json.loads(_pinned_file(pin, VALIDATION_LIMITS["receipt"]).read_bytes())


def _stage_receipt(pin, expected_kind, validation, original, artifact, independent_pin):
    receipt = _json_pin(pin)
    if not isinstance(receipt, dict):
        raise ValueError("validation stage receipt is not an object")
    binary = receipt.get("binary_pin")
    if binary != independent_pin or not isinstance(independent_pin, dict):
        raise ValueError("validation binary lacks independent pin")
    _pinned_file(independent_pin, VALIDATION_LIMITS["artifact"])
    argv = receipt.get("argv")
    if (receipt.get("schema") != VALIDATION_STAGE_SCHEMA or
            receipt.get("kind") != expected_kind or
            receipt.get("case_id") != validation["case_id"] or
            receipt.get("census_run_id") != validation["census_run_id"] or
            receipt.get("answer") != validation["answer"] or
            receipt.get("original_pin") != original or
            receipt.get("artifact_pin") != artifact or
            receipt.get("execution_status") != "completed" or
            type(receipt.get("exit_code")) is not int or receipt["exit_code"] != 0 or
            not isinstance(argv, list) or not argv or
            any(not isinstance(arg, str) for arg in argv) or
            argv[0] != independent_pin["path"] or original["path"] not in argv or
            not any(artifact["path"] in arg for arg in argv)):
        raise ValueError("validation stage receipt identity or execution differs")
    stdout_pin = receipt.get("stdout_pin")
    stderr_pin = receipt.get("stderr_pin")
    stdout = _pinned_file(stdout_pin, VALIDATION_LIMITS["output"], allow_empty=True).read_bytes()
    stderr = _pinned_file(stderr_pin, VALIDATION_LIMITS["output"], allow_empty=True).read_bytes()
    expected_output = VERDICTS.get(expected_kind, f"{validation['answer']}\n".encode())
    if stderr or stdout != expected_output:
        raise ValueError("validation verifier output differs")
    return receipt


def _audited_validation(validation, case, validation_pins):
    audit_pin = {"path": validation.get("evidence_path"),
                 "sha256": validation.get("evidence_sha256"),
                 "bytes": validation.get("evidence_bytes")}
    report = _json_pin(audit_pin)
    if not isinstance(report, dict):
        raise ValueError("validation audit is not an object")
    if (not isinstance(validation_pins, dict) or
            set(validation_pins) != {"tools", "cases"} or
            not isinstance(validation_pins["tools"], dict) or
            not ({PRODUCER_KINDS[validation["answer"]]} |
                 set(CHECKER_KINDS[validation["answer"]])) <= set(validation_pins["tools"]) or
            not isinstance(validation_pins["cases"], dict)):
        raise ValueError("missing independent validation pins")
    stages = report.get("stages")
    if not isinstance(stages, list):
        raise ValueError("validation audit stages differ")
    case_pins = validation_pins["cases"].get(validation["case_id"])
    artifact_pin = report.get("artifact_pin")
    producer_pin = report.get("producer_receipt_pin")
    observed_pins = {"audit_sha256": audit_pin["sha256"],
                     "artifact_sha256": artifact_pin.get("sha256") if isinstance(artifact_pin, dict) else None,
                     "producer_receipt_sha256": producer_pin.get("sha256") if isinstance(producer_pin, dict) else None,
                     "checker_receipt_sha256": {
                         stage.get("kind"): (stage["receipt_pin"].get("sha256")
                                             if isinstance(stage.get("receipt_pin"), dict) else None)
                         for stage in stages if isinstance(stage, dict)}}
    if not isinstance(case_pins, dict) or case_pins != observed_pins:
        raise ValueError("validation evidence differs from independent case pins")
    if (report.get("schema") != "axiom-qf-uf-original-validation-audit-v1" or
            report.get("audit_state") != "verified" or
            any(report.get(field) != validation[field] for field in
                ("case_id", "original_sha256", "census_run_id", "answer", "status"))):
        raise ValueError("validation audit identity or state differs")
    original = report.get("original_pin")
    artifact = report.get("artifact_pin")
    if (not isinstance(original, dict) or not isinstance(artifact, dict) or
            original.get("sha256") != case["sha256"] or
            original.get("bytes") != case["bytes"]):
        raise ValueError("validation original or artifact identity differs")
    _pinned_file(original, VALIDATION_LIMITS["original"])
    _pinned_file(artifact, VALIDATION_LIMITS["artifact"])
    producer_kind = PRODUCER_KINDS[validation["answer"]]
    _stage_receipt(report.get("producer_receipt_pin"), producer_kind, validation,
                   original, artifact, validation_pins["tools"][producer_kind])
    expected_stages = set(CHECKER_KINDS[validation["answer"]])
    if ({stage.get("kind") for stage in stages if isinstance(stage, dict)} != expected_stages or
            len(stages) != len(expected_stages)):
        raise ValueError("validation audit stages differ")
    for stage in stages:
        kind = stage["kind"]
        if stage.get("state") != "accepted":
            raise ValueError("validation stage state differs")
        _stage_receipt(stage.get("receipt_pin"), kind, validation, original, artifact,
                       validation_pins["tools"][kind])
    if (validation["answer"] == "unsat" and
            len({validation_pins["tools"][kind]["sha256"] for kind in expected_stages}) != len(stages)):
        raise ValueError("external proof checker is not distinct from proof gate")


def _validation_map(validation_records, cases, rows, records, finished, validation_pins):
    if validation_records is None:
        validation_records = {}
    if isinstance(validation_records, dict):
        if any(not isinstance(value, dict) or key != value.get("case_id")
               for key, value in validation_records.items()):
            raise ValueError("validation map key differs from case ID")
        validations = validation_records
    else:
        validations = _unique(validation_records, "case_id", "validation case")
    census = {(row["case_id"], row["solver"]): row["run_id"] for row in rows.values()
              if row["pass"] == 1}
    accepted = {}
    for case_id, validation in validations.items():
        if case_id not in cases or validation.get("status") not in VALIDATION_STATUSES:
            raise ValueError(f"unknown validation identity/status: {case_id}")
        expected_id = census.get((case_id, "axiom"))
        if (validation.get("original_sha256") != cases[case_id]["sha256"] or
                validation.get("census_run_id") != expected_id or expected_id is None):
            raise ValueError(f"validation original/census binding differs: {case_id}")
        answer = validation.get("answer")
        if answer is not None and answer not in SOLVED:
            raise ValueError(f"invalid validation answer: {case_id}")
        status = validation["status"]
        if status in VALIDATIONS.values():
            if (expected_id not in finished or
                    records[expected_id]["classification"].get("logical") != answer or
                    VALIDATIONS.get(answer) != status):
                raise ValueError(f"validation answer/status binding differs: {case_id}")
            _audited_validation(validation, cases[case_id], validation_pins)
            accepted[case_id] = answer
    return validations, accepted


def _outcome(classification):
    execution = classification.get("execution_status")
    protocol = classification.get("protocol")
    logical = classification.get("logical")
    if execution == "completed" and protocol == "status" and logical in SOLVED | {"unknown"}:
        return logical
    if execution == "completed" and protocol in ("unsupported", "error") and logical is None:
        return protocol
    if execution in ("timeout", "memout", "crash") and logical is None:
        return execution
    raise ValueError("valid finished record has inconsistent outcome")


def _group_key(row, case, stratum):
    return (row["solver"], row["pass"], stratum, case.get(stratum)
            if stratum != "all" else "all")


def _group(keys):
    solver, pass_number, stratum, value = keys
    return {"solver": solver, "pass": pass_number, "stratum": stratum, "value": value,
            "expected": 0, "valid_finished": 0, "reserved_unfinished": 0,
            "unstarted": 0, "invalid_record": 0, "provisional_solved": 0,
            "validated_solved": 0, "contrary_to_validation": 0,
            "validated_cases": 0, "outcomes": Counter(),
            "raw": {"count": 0, "wall_seconds": 0.0, "cpu_seconds": 0.0,
                    "sum_peak_memory_bytes": 0, "max_peak_memory_bytes": 0},
            "all_case_par2": {"cost_count": 0, "sum_seconds": 0.0},
            "validated_case_par2": {"cost_count": 0, "sum_seconds": 0.0}}


def _finalize_group(group):
    group["outcomes"] = dict(sorted(group["outcomes"].items()))
    for field, denominator in (("all_case_par2", group["expected"]),
                               ("validated_case_par2", group["validated_cases"])):
        par2 = group[field]
        par2["denominator"] = denominator
        par2["complete"] = par2["cost_count"] == denominator
        par2["mean_seconds"] = (par2["sum_seconds"] / denominator
                                if denominator and par2["complete"] else None)
    return group


def _paired(rows, entries, solvers):
    by_case_pass = defaultdict(dict)
    expected = defaultdict(set)
    passes = set()
    for row in rows.values():
        key = (row["pass"], row["case_id"])
        expected[key].add(row["solver"])
        passes.add(row["pass"])
        by_case_pass[key][row["solver"]] = entries[row["run_id"]]
    result = []
    for pass_number in sorted(passes):
        for left, right in combinations(solvers, 2):
            common = sorted(case_id for (p, case_id), names in expected.items()
                            if p == pass_number and {left, right} <= names)
            matched = []
            totals = {name: {"wall_seconds": 0.0, "cpu_seconds": 0.0,
                             "sum_peak_memory_bytes": 0, "max_peak_memory_bytes": 0}
                      for name in (left, right)}
            for case_id in common:
                pair = by_case_pass[(pass_number, case_id)]
                a, b = pair[left], pair[right]
                if a["outcome"] not in SOLVED or a["outcome"] != b["outcome"]:
                    continue
                matched.append(case_id)
                for name, entry in ((left, a), (right, b)):
                    metrics = entry["metrics"]
                    total = totals[name]
                    total["wall_seconds"] += metrics["wall"]
                    total["cpu_seconds"] += metrics["cpu"]
                    total["sum_peak_memory_bytes"] += metrics["peak_memory"]
                    total["max_peak_memory_bytes"] = max(total["max_peak_memory_bytes"],
                                                           metrics["peak_memory"])
            result.append({"pass": pass_number, "solvers": [left, right],
                           "expected_common_cases": len(common), "matched_answer_cases": len(matched),
                           "case_ids": matched, "metrics": totals})
    return result


def _variance(values):
    mean = sum(values) / len(values)
    return {"mean": mean, "population_variance":
            sum((value - mean) ** 2 for value in values) / len(values)}


def _repeats(template, rows, entries, solvers):
    panel = template.get("panel", {}).get("case_ids")
    if panel is None:
        panel = sorted({row["case_id"] for row in rows.values() if row["pass"] in (2, 3)})
    if len(panel) != len(set(panel)):
        raise ValueError("duplicate panel case")
    by_identity = {(row["case_id"], row["solver"], row["pass"]): entries[row["run_id"]]
                   for row in rows.values()}
    reports = []
    for solver in solvers:
        cases = []
        for case_id in panel:
            triplet = [by_identity.get((case_id, solver, pass_number)) for pass_number in (1, 2, 3)]
            if any(item is None or item["outcome"] is None for item in triplet):
                continue
            matching_solved = (triplet[0]["outcome"] in SOLVED and
                               len({item["outcome"] for item in triplet}) == 1)
            cases.append({"case_id": case_id,
                          "outcomes": [item["outcome"] for item in triplet],
                          "matching_solved_answer": matching_solved,
                          **{name: _variance([item["metrics"][name] for item in triplet])
                             for name in METRICS}})
        matched = [case for case in cases if case["matching_solved_answer"]]
        reports.append({"solver": solver, "expected_panel_cases": len(panel),
                        "three_finished_cases": len(cases),
                        "matching_three_pass_cases": len(matched), "cases": cases,
                        "mean_matching_answer_population_variance":
                        {name: sum(case[name]["population_variance"] for case in matched) / len(matched)
                         if matched else None for name in METRICS}})
    return reports


def score(template, audit_report, validation_records, validation_pins=None):
    """Return coverage, disagreement, PAR-2, paired timing, and repeat variance."""
    cases = _unique(template["cases"], "case_id", "case")
    rows = _unique(template["schedule"]["rows"], "run_id", "scheduled run")
    if (template.get("population", {}).get("cases", len(cases)) != len(cases) or
            template["schedule"].get("base_request_count", len(rows)) != len(rows)):
        raise ValueError("template population or schedule count differs")
    partition = audit_report["partition"]
    fields = ("valid_finished", "reserved_unfinished", "untouched")
    if any(not isinstance(partition.get(field), list) or
           len(partition[field]) != len(set(partition[field])) for field in fields):
        raise ValueError("duplicate or missing audit partition")
    identities = [run_id for field in fields for run_id in partition[field]]
    if len(identities) != len(rows) or set(identities) != set(rows):
        raise ValueError("audit partition differs from schedule")
    finished = set(partition["valid_finished"])
    unfinished = set(partition["reserved_unfinished"])
    records = audit_report["records"]
    if not isinstance(records, dict) or set(records) - (finished | unfinished) or finished - set(records):
        raise ValueError("audit records differ from reserved partition")
    validation, accepted = _validation_map(validation_records, cases, rows, records, finished,
                                           validation_pins)
    wall_limit = _number(template["base_limits"]["wall_seconds"], "wall limit")
    if wall_limit <= 0:
        raise ValueError("wall limit must be positive")
    unsolved_cost = 2 * wall_limit
    solvers = template.get("request_template", {}).get("solver_order")
    if solvers is None:
        solvers = sorted({row["solver"] for row in rows.values()})
    if len(solvers) != len(set(solvers)) or {row["solver"] for row in rows.values()} != set(solvers):
        raise ValueError("solver order differs from schedule")

    groups = {}
    entries = {}
    by_case = {case_id: {"case_id": case_id, "family": case["family"],
                         "status_label": case["status_label"], "size_bin": case["size_bin"],
                         "validated_answer": accepted.get(case_id), "answers": {"sat": [], "unsat": []},
                         "run_ids": [], "disagreement": False, "label_conflict_run_ids": [],
                         "contrary_to_validation_run_ids": []} for case_id, case in cases.items()}
    for run_id, row in rows.items():
        case_id = row["case_id"]
        if case_id not in cases:
            raise ValueError(f"unknown scheduled case: {case_id}")
        case = cases[case_id]
        state = "valid_finished" if run_id in finished else (
            "reserved_unfinished" if run_id in unfinished else "unstarted")
        entry = {"run_id": run_id, "case_id": case_id, "solver": row["solver"],
                 "pass": row["pass"], "stage": row["stage"], "state": state,
                 "outcome": None, "metrics": None, "provisional_solved": False,
                 "validated_solved": False, "contrary_to_validation": False,
                 "all_case_par2_seconds": None, "validated_case_par2_seconds": None}
        if run_id in records:
            record = records[run_id]
            identity_fields = ("run_id", "ordinal", "case_id", "solver", "pass", "stage", "shard")
            if any(record.get(name) != row[name] for name in identity_fields):
                raise ValueError(f"audited record identity differs: {run_id}")
            classified = record["classification"]
            if state == "valid_finished":
                if classified.get("valid_finished") is not True:
                    raise ValueError(f"finished record is invalid: {run_id}")
                outcome = _outcome(classified)
                metrics = _measurements(record)
                entry["outcome"] = outcome
                entry["metrics"] = metrics
                solved = outcome in SOLVED
                entry["provisional_solved"] = solved
                entry["validated_solved"] = solved and accepted.get(case_id) == outcome
                entry["contrary_to_validation"] = solved and case_id in accepted and not entry["validated_solved"]
                entry["all_case_par2_seconds"] = metrics["wall"] if solved else unsolved_cost
                if case_id in accepted:
                    if entry["validated_solved"]:
                        entry["validated_case_par2_seconds"] = metrics["wall"]
                    elif not solved:
                        entry["validated_case_par2_seconds"] = unsolved_cost
            elif classified.get("valid_finished") is False:
                entry["state"] = "invalid_record"
                entry["failure_category"] = classified.get("failure_category")
        by_case[case_id]["run_ids"].append(run_id)
        if entry["outcome"] in SOLVED:
            by_case[case_id]["answers"][entry["outcome"]].append(run_id)
            if entry["outcome"] != case["status_label"]:
                by_case[case_id]["label_conflict_run_ids"].append(run_id)
            if entry["contrary_to_validation"]:
                by_case[case_id]["contrary_to_validation_run_ids"].append(run_id)
        entries[run_id] = entry
        for stratum in ("all", "family", "status_label", "size_bin"):
            key = _group_key(row, case, stratum)
            group = groups.get(key)
            if group is None:
                group = groups[key] = _group(key)
            group["expected"] += 1
            group["validated_cases"] += case_id in accepted
            group[entry["state"]] += 1
            if entry["outcome"] is None:
                continue
            group["outcomes"][entry["outcome"]] += 1
            group["provisional_solved"] += entry["provisional_solved"]
            group["validated_solved"] += entry["validated_solved"]
            group["contrary_to_validation"] += entry["contrary_to_validation"]
            raw = group["raw"]
            raw["count"] += 1
            raw["wall_seconds"] += entry["metrics"]["wall"]
            raw["cpu_seconds"] += entry["metrics"]["cpu"]
            raw["sum_peak_memory_bytes"] += entry["metrics"]["peak_memory"]
            raw["max_peak_memory_bytes"] = max(raw["max_peak_memory_bytes"],
                                               entry["metrics"]["peak_memory"])
            for field, source in (("all_case_par2", "all_case_par2_seconds"),
                                  ("validated_case_par2", "validated_case_par2_seconds")):
                cost = entry[source]
                if cost is not None:
                    group[field]["cost_count"] += 1
                    group[field]["sum_seconds"] += cost
    for case in by_case.values():
        case["disagreement"] = all(case["answers"].values())
    return {"kind": "full_corpus_score", "case_count": len(cases),
            "request_count": len(rows), "par2_unsolved_seconds": unsolved_cost,
            "audit_complete": audit_report.get("complete") is True and len(finished) == len(rows),
            "validation_records": len(validation), "independently_validated_cases": len(accepted),
            "disagreement_case_ids": [case_id for case_id, case in by_case.items()
                                      if case["disagreement"]],
            "contrary_to_validation_case_ids": [case_id for case_id, case in by_case.items()
                                                 if case["contrary_to_validation_run_ids"]],
            "label_conflict_case_ids": [case_id for case_id, case in by_case.items()
                                        if case["label_conflict_run_ids"]],
            "cases": list(by_case.values()), "entries": list(entries.values()),
            "groups": [_finalize_group(group) for _, group in sorted(groups.items(), key=str)],
            "paired": _paired(rows, entries, solvers),
            "repeat_variance": _repeats(template, rows, entries, solvers)}
