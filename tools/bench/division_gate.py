#!/usr/bin/env python3
"""Evaluate the six Division Entry Gate conditions from retained evidence, failing closed."""

import argparse
from collections import Counter, defaultdict
from datetime import datetime
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import all_logic_admission as admission  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402
from smtcomp_2026_selection_sources import SEEDS  # noqa: E402

INPUT_SCHEMA = "axiom-division-gate-input-v1"
REPORT_SCHEMA = "axiom-division-gate-report-v1"
CONDITIONS = ("admission", "known_status_sweep", "fuzzing", "certificates", "cross_mode", "expected_value")
PASS, FAIL, INCOMPLETE = "pass", "fail", "incomplete"
LEGAL_ANSWERS = ("sat", "unsat", "unknown")
KNOWN = ("sat", "unsat")
SWEEP_SECONDS = 60
SELECTION_SECONDS = 1200
SAMPLE_CAP = 20_000
FUZZ_MINIMUM = 10**6
FULL_STRENGTH = "full"
PILOT_SIZE = 8
RISK_EVENT = "any wrong answer in the division"
RISK_METHODS = ("per-query-binomial-union",)
FUZZ_LEDGER_SCHEMA = "axiom-fuzz-ledger-v1"
STAGE1_SCHEMA = "axiom-stage1-verification-v1"
MODEL_SCHEMA = "axiom-qf-uf-model-validation-v1"
MODEL_FAILURES = {"invalid": "unsatisfying model", "malformed": "malformed model"}
DOLMEN_PARSE_ERROR = 3
UNSOUND_FUZZ_KINDS = ("disagreement", "wrong-answer", "model-invalid", "values-invalid")


def condition(status, reasons=(), evidence=(), required=0, scheduled=0, finished=0):
    return {"status": status, "reasons": list(reasons), "evidence_ids": sorted(set(evidence)),
            "required": required, "scheduled": scheduled, "finished": finished}


def fraction_text(value):
    return f"{value.numerator}/{value.denominator}"


def timestamp(value):
    parsed = datetime.fromisoformat(value)
    if parsed.tzinfo is None:
        raise ValueError(f"timestamp without zone: {value}")
    return parsed


def exact_probability(value, label):
    if not isinstance(value, str):
        raise ValueError(f"{label} must be a decimal or rational string")
    try:
        number = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(f"{label} is not a finite rational: {value}") from error
    if not 0 <= number <= 1:
        raise ValueError(f"{label} outside [0, 1]: {value}")
    return number


def binomial_upper(failures, trials, confidence):
    """One-sided exact (Clopper-Pearson) upper bound on a per-trial failure probability."""
    if trials <= 0:
        return Fraction(1)
    if failures >= trials:
        return Fraction(1)
    alpha = 1 - float(confidence)
    low, high = failures / trials, 1.0
    for _ in range(200):
        middle = (low + high) / 2
        tail = sum(math.comb(trials, i) * middle**i * (1 - middle)**(trials - i) for i in range(failures + 1))
        low, high = (middle, high) if tail > alpha else (low, middle)
    return Fraction(high)


def required_logics(track, division):
    divisions = json.loads(selection.DIVISIONS.read_bytes())
    if division not in divisions.get(track, {}):
        raise ValueError(f"unknown division {track}/{division}")
    return sorted(divisions[track][division])


def read_bound(reference):
    path = Path(reference["path"])
    payload = path.read_bytes()
    if hashlib.sha256(payload).hexdigest() != reference["sha256"]:
        raise ValueError(f"receipt changed since it was bound: {path}")
    return path, payload


def import_fuzz_ledger(reference):
    """Normalize a fuzz campaign's hash-chained cases.jsonl into counted classifications."""
    _, payload = read_bound(reference)
    counts, disagreements = Counter(), []
    for line in payload.splitlines():
        row = json.loads(line)
        claimed = row.pop("row_sha256")
        if row.get("schema") != FUZZ_LEDGER_SCHEMA or hashlib.sha256(
                selection.canonical_json(row)).hexdigest() != claimed:
            raise ValueError(f"fuzz ledger row differs from its hash: {row.get('case_id')}")
        counts[row["classification"]] += 1
        if row["classification"].split(" ")[0] in UNSOUND_FUZZ_KINDS:
            disagreements.append(row["case_id"])
    return {"logic": reference["logic"], "binary_sha256": reference["binary_sha256"],
            "clean": counts["clean"], "classifications": dict(counts), "disagreements": disagreements}


def import_stage1_report(reference):
    _, payload = read_bound(reference)
    report = json.loads(payload)
    if report.get("schema") != STAGE1_SCHEMA:
        raise ValueError("stage-1 verification report schema differs")
    rejected = [lane["id"] for lane in report["lanes"] if lane["state"] != "PASS"]
    return {"strength": report["capability"], "sat_lrat": False, "audited_ids": [],
            "rejected": rejected, "source": reference["sha256"]}


def import_model_report(reference):
    _, payload = read_bound(reference)
    report = json.loads(payload)
    if report.get("schema") != MODEL_SCHEMA:
        raise ValueError("model validation report schema differs")
    state = report["state"]
    if state == "unknown" and (report.get("precheck", {}).get("reason", "").startswith("malformed model")
                               or (report.get("dolmen") or {}).get("exit") == DOLMEN_PARSE_ERROR):
        state = "malformed"
    return {"id": reference["id"], "seed": reference["seed"], "state": state}


def inventory_population(output, track):
    """Population rows from a complete all-logic inventory; an unfinished inventory is refused."""
    summary = json.loads((output / "summary.json").read_bytes())
    protocol = json.loads((output / "protocol.json").read_bytes())
    if not summary["inventory_complete"] or summary["protocol_sha256"] != selection.digest(output / "protocol.json"):
        raise ValueError("inventory is unfinished or was summarized under another protocol")
    _, complete = admission.shard_state(output, protocol)
    collection = "incremental" if track == "Incremental" else "non-incremental"
    rows, total = [], 0
    for path in complete.values():
        for row in admission.read_rows(path):
            total += 1
            if row["collection"] != collection:
                continue
            status = (row["declared"] or {}).get("status", "unknown")
            rows.append({"id": row["id"], "logic": row["logic"], "status": status,
                         "profile": row["command_profile"]["class"], "selected": track in row["selected"]})
    if total != summary["rows"]:
        raise ValueError("inventory rows differ from its summary")
    return rows


def runs_by(gate, stage):
    index = {}
    for run in gate["runs"]:
        if run["stage"] != stage:
            continue
        key = (run["id"], run["seed"])
        if key in index:
            raise ValueError(f"duplicate {stage} run {key}")
        index[key] = run
    return index


def population(gate, logics):
    rows = [row for row in gate["population"] if row["logic"] in logics]
    if len({row["id"] for row in rows}) != len(rows):
        raise ValueError("duplicate population row")
    return rows


def coverage_gaps(rows, logics):
    present = {row["logic"] for row in rows}
    return [f"no evidence population for logic {logic}" for logic in logics if logic not in present]


def admitted(run):
    return (run["execution"] == "complete" and run["answer"] in LEGAL_ANSWERS
            and run["stderr_bytes"] == 0 and not run["memory_overrun"])


def evaluate_admission(gate, logics):
    rows = [row for row in population(gate, logics) if row["profile"] != "outside"]
    runs = runs_by(gate, "admission")
    preparation = sum(run["stage"] == "preparation" for run in gate["runs"])
    failed, unfinished, missing = [], [], []
    for row in rows:
        run = runs.get((row["id"], SEEDS[0]))
        if run is None:
            missing.append(row["id"])
        elif admitted(run):
            continue
        elif run["execution"] in ("timeout", "unstarted", "harness"):
            unfinished.append(row["id"])
        else:
            failed.append(row["id"])
    gaps = coverage_gaps(rows, logics)
    reasons = gaps + [f"{len(failed)} rows crashed, wrote stderr, overran memory or gave no legal status"] * bool(failed)
    reasons += [f"{len(unfinished)} rows returned no answer"] * bool(unfinished)
    reasons += [f"{len(missing)} rows have no solved admission run"] * bool(missing)
    if preparation:
        reasons.append(f"{preparation} no-solve preparation rows are not solved admission evidence")
    status = FAIL if failed else INCOMPLETE if (gaps or unfinished or missing) else PASS
    return condition(status, reasons, failed + unfinished + missing, len(rows),
                     len(rows) - len(missing), len(rows) - len(missing) - len(unfinished))


def sweep_ids(gate, rows, logics):
    known = defaultdict(set)
    for row in rows:
        if row["status"] in KNOWN and row["profile"] != "outside":
            known[row["logic"]].add(row["id"])
    required, reasons = set(), []
    for logic in logics:
        sample = gate["declaration"].get("sweep_samples", {}).get(logic)
        if sample is None:
            required |= known[logic]
            continue
        ids = set(sample["ids"])
        if not ids <= known[logic] or len(ids) != len(sample["ids"]) or len(ids) != min(SAMPLE_CAP, len(known[logic])):
            raise ValueError(f"stratified sample for {logic} is not {SAMPLE_CAP} distinct known-status rows")
        reasons.append(f"{logic}: stratified sample {sample['name']} of {len(ids)}")
        required |= ids
    return required, reasons


def evaluate_sweep(gate, logics):
    rows = population(gate, logics)
    status_of = {row["id"]: row["status"] for row in rows}
    required, reasons = sweep_ids(gate, rows, logics)
    reasons = coverage_gaps(rows, logics) + reasons
    runs = runs_by(gate, "sweep")
    wrong, missing = [], []
    for identity in sorted(required):
        for seed in SEEDS:
            run = runs.get((identity, seed))
            if run is None or run["limit_seconds"] != SWEEP_SECONDS:
                missing.append(f"{identity}@{seed}")
            elif run["answer"] in KNOWN and run["answer"] != status_of[identity]:
                wrong.append(f"{identity}@{seed}")
    wrong += sorted(f"{identity}@{seed}" for (identity, seed), run in runs.items() if seed not in SEEDS
                    and run["answer"] in KNOWN and status_of.get(identity) in KNOWN
                    and run["answer"] != status_of[identity])
    selected = [row["id"] for row in rows if row.get("selected")]
    long_runs = runs_by(gate, "selection-1200")
    unrun = [identity for identity in selected if (identity, SEEDS[0]) not in long_runs
             or long_runs[(identity, SEEDS[0])]["limit_seconds"] != SELECTION_SECONDS]
    wrong += [f"{key[0]}@{SELECTION_SECONDS}s" for key, run in long_runs.items()
              if run["answer"] in KNOWN and status_of.get(key[0]) in KNOWN and run["answer"] != status_of[key[0]]]
    if not selected:
        reasons.append("no selected rows for the 1,200 s run")
    reasons += [f"{len(wrong)} wrong answers"] * bool(wrong)
    reasons += [f"{len(missing)} seed runs missing"] * bool(missing)
    reasons += [f"{len(unrun)} selected rows lack a 1,200 s run"] * bool(unrun)
    complete = not (missing or unrun or not selected or coverage_gaps(rows, logics))
    status = FAIL if wrong else PASS if complete else INCOMPLETE
    scheduled = len(required) * len(SEEDS)
    return condition(status, reasons, wrong + missing + unrun, scheduled + len(selected),
                     scheduled + len(selected), scheduled - len(missing) + len(selected) - len(unrun))


def evaluate_fuzzing(gate, logics):
    soundness = gate["soundness"]
    eligible = set(soundness["eligible_binaries"])
    resolved = set(soundness.get("resolved", ()))
    campaigns = [import_fuzz_ledger(ref) if "path" in ref else ref for ref in gate.get("fuzz", ())]
    reasons, evidence, status, finished = [], [], PASS, 0
    minimum = {logic: max(FUZZ_MINIMUM, gate.get("fuzz_minimum", {}).get(logic, 0)) for logic in logics}
    for logic in logics:
        clean = 0
        for campaign in (c for c in campaigns if c["logic"] == logic):
            unresolved = [case for case in campaign["disagreements"]
                          if campaign["binary_sha256"] in eligible or case not in resolved]
            if unresolved:
                status = FAIL
                reasons.append(f"{logic}: {len(unresolved)} unresolved fuzz disagreements")
                evidence += unresolved
            if campaign["binary_sha256"] in eligible:
                clean += campaign["clean"]
            else:
                reasons.append(f"{logic}: campaign on {campaign['binary_sha256'][:12]} ran a binary outside the "
                               "eligible set; its clean cases do not count")
        finished += clean
        if clean < minimum[logic]:
            reasons.append(f"{logic}: {clean} clean queries since the last soundness fix, {minimum[logic]} required")
            status = FAIL if status == FAIL else INCOMPLETE
    return condition(status, reasons, evidence, sum(minimum.values()), finished, finished)


def evaluate_certificates(gate, logics):
    receipt = gate.get("certificates")
    if receipt is None:
        return condition(INCOMPLETE, ["no Lemma Audit receipt"])
    if "path" in receipt:
        receipt = import_stage1_report(receipt)
    members = {row["id"] for row in population(gate, logics)}
    unsat = {run["id"] for run in gate["runs"] if run["stage"] == "sweep" and run["answer"] == "unsat"
             and run["id"] in members}
    unaudited = sorted(unsat - set(receipt["audited_ids"]))
    reasons = []
    if receipt["rejected"]:
        reasons.append(f"{len(receipt['rejected'])} rejected certificate checks")
    if receipt["strength"] != FULL_STRENGTH or not receipt["sat_lrat"]:
        reasons.append(f"evidence strength {receipt['strength']} without SAT LRAT is not a full-strength audit")
    if unaudited or not unsat:
        reasons.append(f"{len(unaudited)} UNSAT sweep answers lack an audited certificate" if unsat
                       else "no UNSAT sweep answers to audit")
    status = FAIL if receipt["rejected"] else INCOMPLETE if reasons else PASS
    return condition(status, reasons, receipt["rejected"] + unaudited, len(unsat), len(unsat),
                     len(unsat) - len(unaudited))


def evaluate_cross_mode(gate, logics):
    evidence = gate.get("cross_mode", {})
    reasons, failed, status = [], [], PASS

    def block(kind, message, ids=()):
        nonlocal status
        status = FAIL if kind == FAIL or status == FAIL else INCOMPLETE
        reasons.append(message)
        failed.extend(ids)

    if gate["track"] == "Incremental":
        checks = evidence.get("incremental", [])
        mismatched = [f"{c['id']}#{c['check']}" for c in checks if c["incremental"] != c["scratch"]]
        if mismatched:
            block(FAIL, f"{len(mismatched)} incremental answers differ from scratch solving", mismatched)
        if not checks:
            block(INCOMPLETE, "no incremental-versus-scratch sample")
    cores = evidence.get("cores", [])
    satisfiable = [c["id"] for c in cores if "sat" in c["resolve"].values()]
    if satisfiable:
        block(FAIL, f"{len(satisfiable)} satisfiable cores", satisfiable)
    unconfirmed = [c["id"] for c in cores if set(c["resolve"].values()) != {"unsat"} and c["id"] not in satisfiable]
    if unconfirmed:
        block(INCOMPLETE, f"{len(unconfirmed)} cores without unanimous UNSAT re-solve", unconfirmed)
    if not any(c["producer"] == "candidate" for c in cores):
        block(INCOMPLETE, "no candidate-generated core sample")
    sat_runs = {(run["id"], run["seed"]) for run in gate["runs"] if run["stage"] == "sweep" and run["answer"] == "sat"}
    models = [import_model_report(ref) if "path" in ref else ref for ref in evidence.get("models", [])]
    states = {(m["id"], m["seed"]): m["state"] for m in models}
    for state, label in MODEL_FAILURES.items():
        ids = [f"{key[0]}@{key[1]}" for key, value in states.items() if value == state]
        if ids:
            block(FAIL, f"{len(ids)} {label}s", ids)
    if gate["track"] == "ModelValidation":
        unvalidated = sorted(f"{i}@{s}" for i, s in sat_runs if states.get((i, s)) != "valid"
                             and states.get((i, s)) not in MODEL_FAILURES)
        if unvalidated or not sat_runs:
            block(INCOMPLETE, f"{len(unvalidated)} SAT answers lack a valid Dolmen model check", unvalidated)
    else:
        verdicts = {(c["id"], c["seed"]): c["verdict"] for c in evidence.get("sat_certifier", [])}
        rejected = sorted(f"{i}@{s}" for (i, s), verdict in verdicts.items() if verdict != "pass")
        if rejected:
            block(FAIL, f"{len(rejected)} SAT answers rejected by the Answer Certifier", rejected)
        unchecked = sorted(f"{i}@{s}" for i, s in sat_runs if (i, s) not in verdicts
                           and states.get((i, s)) not in ("valid", *MODEL_FAILURES))
        if unchecked or not sat_runs:
            block(INCOMPLETE, f"{len(unchecked)} SAT answers lack an Answer Certifier or Dolmen model check",
                  unchecked)
    return condition(status, reasons, failed, len(sat_runs) + len(cores), len(sat_runs) + len(cores),
                     len(sat_runs) + len(cores) - len(failed))


def declaration_errors(gate, observed):
    declaration = gate["declaration"]
    errors = []
    if hashlib.sha256(selection.canonical_json(declaration)).hexdigest() != gate["declaration_sha256"]:
        errors.append("risk declaration differs from its retained hash")
    if declaration.get("event") != RISK_EVENT:
        errors.append(f"risk event must be '{RISK_EVENT}'")
    for field in ("method", "population", "assumptions", "confidence", "declared_at", "future_events"):
        if field not in declaration:
            errors.append(f"risk declaration lacks {field}")
    if errors:
        return errors
    p = exact_probability(declaration["p"], "p")
    confidence = exact_probability(declaration["confidence"], "confidence")
    if p == 0:
        errors.append("p = 0 claims certainty no finite sample supports")
    if not 0 < confidence < 1:
        errors.append("confidence must lie strictly between 0 and 1")
    if declaration["method"] not in RISK_METHODS:
        errors.append(f"unknown risk method {declaration['method']}")
    if observed and timestamp(declaration["declared_at"]) >= min(observed):
        errors.append("p was declared after the first observation")
    return errors


def forecast(gate, logics):
    """Stratified projection of the correct solve fraction; every unsampled outcome counts unsolved."""
    plan = gate["forecast"]
    rows = {row["id"]: row for row in population(gate, logics)}
    runs = runs_by(gate, "sweep")
    total = sum(stratum["population"] for stratum in plan["strata"])
    if total != plan["population"] or total != len(rows) or total <= 0:
        raise ValueError(f"strata weights sum to {total}, not the division population {len(rows)}")
    value, strata = Fraction(0), []
    for stratum in plan["strata"]:
        ids = stratum["ids"]
        if not ids or len(set(ids)) != len(ids) or not set(ids) <= rows.keys():
            raise ValueError(f"stratum {stratum['name']} sample is empty, repeated or outside the population")
        outcomes = Counter()
        for identity in ids:
            run = runs.get((identity, SEEDS[0]))
            status = rows[identity]["status"]
            if run is None:
                outcomes["missing"] += 1
            elif run["answer"] in KNOWN and status in KNOWN and run["answer"] != status:
                outcomes["wrong"] += 1
            elif run["answer"] in KNOWN:
                outcomes["solved"] += 1
            else:
                outcomes[run["answer"] or run["execution"]] += 1
        value += Fraction(stratum["population"], total) * Fraction(outcomes["solved"], len(ids))
        strata.append({"name": stratum["name"], "population": stratum["population"], "sample": len(ids),
                       "outcomes": dict(outcomes)})
    return value, strata


def evaluate_expected_value(gate, logics):
    observed = [timestamp(run["observed_at"]) for run in gate["runs"]]
    errors = declaration_errors(gate, observed)
    if errors:
        return condition(FAIL, errors), {}
    declaration = gate["declaration"]
    p = exact_probability(declaration["p"], "p")
    s, strata = forecast(gate, logics)
    known = {row["id"]: row["status"] for row in population(gate, logics)}
    sweep = [run for run in gate["runs"] if run["stage"] == "sweep" and known.get(run["id"]) in KNOWN]
    originals = {run["id"] for run in sweep}
    errors_seen = {run["id"] for run in sweep if run["answer"] in KNOWN and run["answer"] != known[run["id"]]}
    q_upper = binomial_upper(len(errors_seen), len(originals), exact_probability(declaration["confidence"], "c"))
    bound = min(Fraction(1), declaration["future_events"] * q_upper)
    margin = s * s * (1 - p) - 2 * p
    reasons = [f"s = {fraction_text(s)}", f"p = {declaration['p']}",
               f"s^2(1-p) - 2p = {fraction_text(margin)}",
               f"{len(originals)} independent originals (seeds share cases); per-query bound {float(q_upper):.6g}"]
    supported = p >= bound
    if not supported:
        reasons.append(f"declared p is below its evidential bound {float(bound):.6g} "
                       f"over {declaration['future_events']} future events")
    status = PASS if margin > 0 and supported else FAIL
    detail = {"s": fraction_text(s), "s_float": float(s), "p": declaration["p"], "strata": strata,
              "declaration": declaration, "declaration_sha256": gate["declaration_sha256"],
              "margin": fraction_text(margin), "independent_originals": len(originals),
              "per_query_upper": float(q_upper), "division_risk_bound": float(bound),
              "arithmetic_holds": margin > 0, "risk_supported": supported}
    return condition(status, reasons, sorted(errors_seen), len(strata), len(strata), len(strata)), detail


def evaluate_pilot(gate):
    pilot = gate.get("pilot")
    if pilot is None:
        return None
    rows = {row["id"]: row for row in gate["population"]}
    ids = pilot["ids"]
    statuses = Counter(rows[i]["status"] for i in ids if i in rows)
    schedule_ok = (len(ids) == PILOT_SIZE and len(set(ids)) == PILOT_SIZE and set(ids) <= rows.keys()
                   and statuses == {"sat": PILOT_SIZE // 2, "unsat": PILOT_SIZE // 2}
                   and tuple(pilot["seeds"]) == SEEDS)
    runs = runs_by(gate, "sweep")
    outcome = Counter()
    for identity in ids:
        for seed in SEEDS:
            run = runs.get((identity, seed))
            if run is None:
                outcome["missing"] += 1
            elif run["answer"] in KNOWN and run["answer"] != rows[identity]["status"]:
                outcome["wrong"] += 1
            elif run["answer"] in KNOWN and admitted(run):
                outcome["correct"] += 1
            else:
                outcome["unsolved"] += 1
    checks = len(ids) * len(SEEDS)
    return {"schedule_ok": schedule_ok, "checks": checks, "outcomes": dict(outcome),
            "observed_fraction": fraction_text(Fraction(outcome["correct"], checks or 1)),
            "passed": schedule_ok and not outcome["wrong"] and not outcome["missing"]}


def evaluate(gate):
    if gate.get("schema") != INPUT_SCHEMA:
        raise ValueError("division gate input schema differs")
    logics = required_logics(gate["track"], gate["division"])
    conditions, detail = {}, {}
    evaluators = {"admission": evaluate_admission, "known_status_sweep": evaluate_sweep,
                  "fuzzing": evaluate_fuzzing, "certificates": evaluate_certificates,
                  "cross_mode": evaluate_cross_mode, "expected_value": evaluate_expected_value}
    for name in CONDITIONS:
        try:
            result = evaluators[name](gate, logics)
        except (KeyError, TypeError, ValueError, OSError) as error:
            result = condition(FAIL, [f"evaluation failed closed: {type(error).__name__}: {error}"])
        if name == "expected_value" and isinstance(result, tuple):
            result, detail = result
        conditions[name] = result
    covered = sorted({row["logic"] for row in gate["population"]} & set(logics))
    fixture = gate.get("origin") != "retained-run"
    entered = all(c["status"] == PASS for c in conditions.values()) and not fixture
    return {"schema": REPORT_SCHEMA, "track": gate["track"], "division": gate["division"],
            "origin": gate.get("origin"), "required_logics": logics, "covered_logics": covered,
            "conditions": conditions, "expected_value": detail, "pilot": evaluate_pilot(gate),
            "division_entered": entered}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--inventory", type=Path, help="complete all-logic inventory supplying the population")
    args = parser.parse_args()
    gate = json.loads(args.input.read_bytes())
    if args.inventory is not None:
        gate["population"] = inventory_population(args.inventory.resolve(), gate["track"])
    report = evaluate(gate)
    with args.output.open("xb") as output:
        output.write(json.dumps(report, indent=2, sort_keys=True).encode() + b"\n")
    print(json.dumps({name: c["status"] for name, c in report["conditions"].items()}
                     | {"division_entered": report["division_entered"]}, sort_keys=True))


if __name__ == "__main__":
    main()
