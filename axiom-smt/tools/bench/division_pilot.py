#!/usr/bin/env python3
"""Freeze, run and assemble a bounded Division Entry Gate pilot from real candidate runs.

The pilot is a schedule check on eight originals; a pilot never enters a division.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402
import qbench  # noqa: E402

SCHEMA = "axiom-division-pilot-v1"
PILOT_LABEL = "axiom-division-pilot-qf-uf-v1"
TRACK, DIVISION, LOGIC = "SingleQuery", "QF_Equality", "QF_UF"
COMPETITION_ARGS = ("--competition=single-query",)
MEMORY_BYTES = 16_000_000_000
CORE_SECONDS = 60
MODEL_VALIDATION = HERE / "full_corpus" / "model_validation.py"
# The supervised path pins its cores and memory; the pilot hands it four cores of its own affinity and
# retains a byte copy of the report file the path writes last.
VALIDATE = """
import os, shutil, sys
from pathlib import Path
identity, original, original_sha256, candidate, candidate_sha256, target = sys.argv[1:]
sys.argv = [sys.argv[0]]
import model_validation as validation
cores = tuple(sorted(os.sched_getaffinity(0))[:4])
validation.LIMITS = validation.supervision.Limits(physical_cores=cores, memory_bytes=%d)
written, durable = [], validation.supervision.durable_json
validation.supervision.durable_json = lambda path, value: (durable(path, value), written.append(path))
validation.execute(identity, Path(original), original_sha256, Path(candidate), candidate_sha256)
shutil.copyfile(written[-1], target)
""" % MEMORY_BYTES
REFERENCE_ARGS = {"cvc5": ("--lang=smt2",), "z3": ("-smt2",)}
PILOT_NOTE = "A pilot never enters a division: division_entered needs all six conditions on the full population."


def sha(payload):
    return hashlib.sha256(payload).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def canonical(value):
    return selection.canonical_json(value)


def write_new(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(canonical(value) + b"\n")
        output.flush()
        os.fsync(output.fileno())


def append_event(path, event):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("ab") as output:
        output.write(canonical({**event, "at": now()}) + b"\n")
        output.flush()
        os.fsync(output.fileno())


def key(entry):
    return f"{entry['id']}@{entry['seed']}"


def receipt_name(entry):
    return f"{entry['id'].replace('/', '_')}.{entry['seed']}.json"


def evidence_dir(output, fault=None):
    return output / "receipts" if fault is None else output / "faults" / fault


def choose_originals(population, present):
    """Four SAT and four UNSAT originals in label-hash order, one family per status, present for every seed."""
    rows = sorted((row for row in population if row["logic"] == LOGIC and row["status"] in gate.KNOWN
                   and row["profile"] != "outside" and present(row["id"])),
                  key=lambda row: sha(f"{PILOT_LABEL}\0{row['id']}".encode()))
    chosen, families = [], set()
    for row in rows:
        family = (row["status"], row["id"].split("/")[2])
        if family not in families and sum(pick["status"] == row["status"] for pick in chosen) < gate.PILOT_SIZE // 2:
            chosen.append(row)
            families.add(family)
    if len(chosen) != gate.PILOT_SIZE:
        raise ValueError(f"only {len(chosen)} eligible originals for the pilot")
    return chosen


def freeze(inventory, scrambled, binaries, output, declaration):
    """Pin originals, seed inputs, binaries and the hashed risk declaration before any run."""
    output.mkdir(parents=True, exist_ok=False)
    population = gate.inventory_population(inventory, TRACK)
    chosen = choose_originals(population, lambda identity: all((Path(scrambled[seed]) / identity).is_file()
                                                               for seed in gate.SEEDS))
    schedule = [{"id": row["id"], "seed": seed, "status": row["status"],
                 "input": str(Path(scrambled[seed]) / row["id"]),
                 "input_sha256": selection.digest(Path(scrambled[seed]) / row["id"])}
                for row in chosen for seed in gate.SEEDS]
    logics = gate.required_logics(TRACK, DIVISION)
    declaration = {**declaration, "event": gate.RISK_EVENT, "declared_at": now(),
                   "future_events": sum(row["logic"] in logics for row in population),
                   "population": f"{TRACK} {DIVISION} rows of the SMT-LIB 2025 inventory"}
    protocol = {"schema": SCHEMA, "track": TRACK, "division": DIVISION, "inventory": str(inventory),
                "inventory_summary_sha256": selection.digest(inventory / "summary.json"),
                "binaries": {name: {"path": str(path), "sha256": selection.digest(path)}
                             for name, path in binaries.items()},
                "limit_seconds": gate.SWEEP_SECONDS, "memory_bytes": MEMORY_BYTES, "schedule": schedule,
                "declaration": declaration, "declaration_sha256": sha(canonical(declaration))}
    write_new(output / "protocol.json", protocol)
    return protocol


def limits(cores=None):
    os.setsid()
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if cores:
        os.sched_setaffinity(0, cores)


def bounded(argv, seconds, cores=None):
    """Run under the memory limit, on `cores` when given; on timeout the whole process group is killed."""
    started = time.monotonic()
    process = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               preexec_fn=lambda: limits(cores))
    try:
        stdout, stderr = process.communicate(timeout=seconds)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        stdout, stderr = process.communicate()
        timed_out = True
    return stdout, stderr, process.returncode, timed_out, round(time.monotonic() - started, 3)


def solve(binary, path, seconds, cores=None, arguments=COMPETITION_ARGS):
    """One candidate run; the receipt keeps the raw output hash beside the parsed status."""
    argv = [str(binary), *arguments, str(path)]
    stdout, stderr, code, timed_out, wall = bounded(argv, seconds, cores)
    words = stdout.decode("utf-8", "replace").split()
    answer = words[0] if len(words) == 1 and words[0] in gate.LEGAL_ANSWERS else None
    execution = "timeout" if timed_out else "crash" if code < 0 else "complete"
    return {"argv": argv, "answer": None if timed_out else answer, "execution": execution, "exit": code,
            "stdout_sha256": sha(stdout), "stdout": stdout.decode("utf-8", "replace")[:200],
            "stderr_bytes": len(stderr), "memory_overrun": b"memory allocation" in stderr,
            "wall_seconds": wall, "observed_at": now()}


def scheduled(protocol, only=None):
    return [entry for entry in protocol["schedule"] if only is None or key(entry) in only]


def run_sweep(protocol, directory, binary, binary_sha256=None, only=None, overrides=None):
    """Run each entry once; a pin mismatch is refused durably and leaves no receipt."""
    for entry in scheduled(protocol, only):
        target = directory / "sweep" / receipt_name(entry)
        if target.exists():
            continue
        path = Path((overrides or {}).get(key(entry), entry["input"]))
        actual = {"input_sha256": selection.digest(path) if path.is_file() else None,
                  "binary_sha256": selection.digest(binary)}
        if actual["input_sha256"] != entry["input_sha256"] or binary_sha256 not in (None, actual["binary_sha256"]):
            append_event(directory / "ledger.jsonl", {"event": "refused", "entry": key(entry), **actual})
            continue
        append_event(directory / "ledger.jsonl", {"event": "launched", "entry": key(entry)})
        result = solve(binary, path, protocol["limit_seconds"])
        write_new(target, {"schema": SCHEMA + "-run", "stage": "sweep", "id": entry["id"], "seed": entry["seed"],
                           "limit_seconds": protocol["limit_seconds"], **actual, **result})
        append_event(directory / "ledger.jsonl", {"event": "finished", "entry": key(entry), "answer": result["answer"]})


def load_receipts(directory):
    return {key(receipt): receipt for receipt in
            (json.loads(path.read_bytes()) for path in sorted(directory.glob("*.json")))}


def pinned(protocol, name):
    binary = Path(protocol["binaries"][name]["path"])
    if selection.digest(binary) != protocol["binaries"][name]["sha256"]:
        raise ValueError(f"{name} binary changed since freeze")
    return binary


def run_certify(protocol, directory):
    """Rerun every UNSAT answer on the certify build, whose run-time Lemma check turns a rejection into unknown."""
    binary = pinned(protocol, "certify")
    entries = {key(entry): entry for entry in protocol["schedule"]}
    for name, receipt in load_receipts(directory / "sweep").items():
        target = directory / "certify" / receipt_name(receipt)
        if receipt["answer"] == "unsat" and not target.exists():
            write_new(target, {"schema": SCHEMA + "-certify", "id": receipt["id"], "seed": receipt["seed"],
                               "binary_sha256": protocol["binaries"]["certify"]["sha256"],
                               **solve(binary, entries[name]["input"], protocol["limit_seconds"])})


def run_models(protocol, directory, binary, names, cores=None):
    """Validate each named entry's model through the supervised model-validation path and retain its report."""
    entries = {key(entry): entry for entry in protocol["schedule"]}
    for name in names:
        entry = entries[name]
        target = directory / "models" / receipt_name(entry)
        if target.exists():
            continue
        # The model path refuses a used job root, so each attempt takes a fresh identity and a failed one can retry.
        identity = f"pilot-{sha(f'{directory.resolve()}:{name}'.encode())[:16]}-{os.urandom(4).hex()}"
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([sys.executable, "-c", VALIDATE, identity, entry["input"], entry["input_sha256"],
                        str(binary), selection.digest(binary), str(target)], cwd=MODEL_VALIDATION.parent,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True,
                       preexec_fn=(lambda: os.sched_setaffinity(0, cores)) if cores else None)
        write_new(target.with_suffix(".binding"), {"id": entry["id"], "seed": entry["seed"]})


def top_level_commands(data):
    """Split a script into top-level commands, skipping strings, quoted symbols and comments."""
    commands, depth, start, index = [], 0, 0, 0
    while index < len(data):
        char = data[index:index + 1]
        if char == b";":
            end = data.find(b"\n", index)
            index = len(data) if end < 0 else end
        elif char in (b'"', b"|"):
            index = data.index(char, index + 1)
        elif char == b"(":
            start = index if depth == 0 else start
            depth += 1
        elif char == b")":
            depth -= 1
            if depth == 0:
                commands.append(data[start:index + 1])
        index += 1
    return commands


def core_script(data, keep):
    """The script with only the assertions whose zero-based ordinals are in `keep`."""
    kept, ordinal = [], 0
    for command in top_level_commands(data):
        if command[1:].lstrip().startswith(b"assert"):
            ordinal += 1
            if ordinal - 1 not in keep:
                continue
        kept.append(command)
    return b"\n".join(kept) + b"\n"


def run_core(protocol, directory, name, keep, producer, extra=None, limit=None):
    """Re-solve one core with the pinned cvc5 and Z3 under `limit` seconds or `CORE_SECONDS`; a valid core needs both
    to answer UNSAT."""
    entry = {key(entry): entry for entry in protocol["schedule"]}[name]
    script = core_script(Path(entry["input"]).read_bytes(), set(keep))
    path = directory / "cores" / f"{Path(receipt_name(entry)).stem}.{sha(script)[:12]}.smt2"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(script)
    answers = {}
    for solver, args in REFERENCE_ARGS.items():
        stdout, _, _, timed_out, _ = bounded([qbench.REFERENCE_BINARIES[solver], *args, str(path)],
                                             limit or CORE_SECONDS)
        words = stdout.decode("utf-8", "replace").split()
        answers[solver] = "timeout" if timed_out else words[0] if words and words[0] in gate.LEGAL_ANSWERS else "error"
    write_new(path.with_suffix(".receipt"),
              {"id": entry["id"], "seed": entry["seed"], "producer": producer, "kept_assertions": sorted(keep),
               "script_sha256": sha(script), "resolve": answers, **(extra or {}),
               "references": {solver: selection.digest(qbench.REFERENCE_BINARIES[solver])
                              for solver in REFERENCE_ARGS}})


def unsat_core_input(data):
    """The Unsat Core track's form of a script: the core option after `:print-success`, every assertion named
    `smtcomp<n>` in order from one, and `(get-unsat-core)` after `(check-sat)`."""
    commands, names = [], []
    for command in top_level_commands(data):
        head = command[1:].lstrip()
        if head.startswith(b"assert"):
            names.append(f"smtcomp{len(names) + 1}")
            command = b"(assert (! " + head[len(b"assert"):-1].strip() + b" :named " + names[-1].encode() + b"))"
        commands.append(command)
        if head.startswith(b"set-option") and b":print-success" in head:
            commands.append(b"(set-option :produce-unsat-cores true)")
        if head.startswith(b"check-sat"):
            commands.append(b"(get-unsat-core)")
    return b"\n".join(commands) + b"\n", names


def parse_core(stdout, names):
    """Zero-based assertion ordinals of a returned core, or why the response is not one UNSAT core."""
    text = stdout.decode("utf-8", "replace").strip()
    status, _, rest = text.partition("\n")
    rest = rest.strip()
    if status != "unsat" or not (rest.startswith("(") and rest.endswith(")")):
        return None, f"response is not UNSAT followed by one core list: {text[:80]!r}"
    returned = [name.strip("|") for name in rest[1:-1].split()]
    index = {name: ordinal for ordinal, name in enumerate(names)}
    if len(set(returned)) != len(returned) or not set(returned) <= index.keys():
        return None, "core repeats a name or names no input assertion"
    return sorted(index[name] for name in returned), None


def run_candidate_core(protocol, directory, name, limit=None):
    """Run the pinned unsat-core build on the track form of one entry, under `limit` seconds or the protocol's run
    limit, and re-solve the core it returns under the same explicit limit."""
    binary = pinned(protocol, "unsat-core")
    entry = {key(entry): entry for entry in protocol["schedule"]}[name]
    named, names = unsat_core_input(Path(entry["input"]).read_bytes())
    path = directory / "cores" / f"{Path(receipt_name(entry)).stem}.named.smt2"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(named)
    stdout, stderr, code, timed_out, wall = bounded([str(binary), "--competition=unsat-core", str(path)],
                                                    limit or protocol["limit_seconds"])
    keep, problem = (None, "timeout") if timed_out else parse_core(stdout, names)
    run = {"candidate": {"binary_sha256": protocol["binaries"]["unsat-core"]["sha256"], "exit": code,
                         "stdout": stdout.decode("utf-8", "replace")[:4000], "stderr_bytes": len(stderr),
                         "wall_seconds": wall, "named_input_sha256": sha(named), "assertions": len(names),
                         "problem": problem}}
    if keep is None:
        write_new(path.with_suffix(".receipt"), {"id": entry["id"], "seed": entry["seed"], "producer": "candidate",
                                                 "kept_assertions": [], "resolve": {"candidate": "error"}, **run})
        return
    run_core(protocol, directory, name, keep, "candidate", run, limit)


def bind_fuzz(directory, ledger, binary_sha256):
    write_new(directory / "fuzz.json", [{"path": str(ledger), "sha256": selection.digest(ledger), "logic": LOGIC,
                                         "binary_sha256": binary_sha256}])


def assemble(output, faults=()):
    """Gate input from retained receipts: the base evidence with each named fault's evidence laid over it."""
    protocol = json.loads((output / "protocol.json").read_bytes())
    layers = [evidence_dir(output)] + [evidence_dir(output, fault) for fault in faults]
    sweep, certify, models, cores, fuzz = {}, {}, {}, [], []
    for directory in layers:
        sweep.update(load_receipts(directory / "sweep"))
        certify.update(load_receipts(directory / "certify"))
        ledger = directory / "ledger.jsonl"
        for event in (json.loads(line) for line in (ledger.read_bytes().splitlines() if ledger.exists() else ())):
            if event["event"] == "refused":
                sweep.pop(event["entry"], None)
        for path in sorted((directory / "models").glob("*.binding")):
            binding = json.loads(path.read_bytes())
            report_path = path.with_suffix(".json")
            models[key(binding)] = {"path": str(report_path), "sha256": selection.digest(report_path), **binding}
        cores += [json.loads(path.read_bytes()) for path in sorted((directory / "cores").glob("*.receipt"))]
        if (directory / "fuzz.json").exists():
            fuzz += json.loads((directory / "fuzz.json").read_bytes())
    runs = []
    for receipt in sweep.values():
        run = {field: receipt[field] for field in ("id", "seed", "limit_seconds", "answer", "execution",
                                                    "stderr_bytes", "memory_overrun", "observed_at")}
        runs.append({**run, "stage": "sweep"})
        if receipt["seed"] == gate.SEEDS[0]:
            runs.append({**run, "stage": "admission"})
    unsat = {name for name, receipt in sweep.items() if receipt["answer"] == "unsat"} & certify.keys()
    population = gate.inventory_population(Path(protocol["inventory"]), protocol["track"])
    ids = sorted({entry["id"] for entry in protocol["schedule"]})
    logics = gate.required_logics(protocol["track"], protocol["division"])
    division_rows = sum(row["logic"] in logics for row in population)
    return {"schema": gate.INPUT_SCHEMA, "origin": "retained-run", "track": protocol["track"],
            "division": protocol["division"], "declaration": protocol["declaration"],
            "declaration_sha256": protocol["declaration_sha256"], "population": population, "runs": runs,
            "soundness": {"eligible_binaries": [protocol["binaries"]["default"]["sha256"]]}, "fuzz": fuzz,
            "certificates": {"strength": "lemma", "sat_lrat": False,
                             "audited_ids": sorted({certify[name]["id"] for name in unsat
                                                    if certify[name]["answer"] == "unsat"}),
                             "rejected": sorted(name for name in unsat if certify[name]["execution"] == "complete"
                                                and certify[name]["answer"] != "unsat")},
            "cross_mode": {"models": list(models.values()), "cores": cores},
            "forecast": {"population": division_rows,
                         "strata": [{"name": "pilot", "population": division_rows, "ids": ids}]},
            "pilot": {"ids": ids, "seeds": list(gate.SEEDS)}}


def verdicts(result):
    fields = ("status", "evidence_ids", "required", "scheduled", "finished")
    return {"conditions": {name: {field: condition[field] for field in fields}
                           for name, condition in result["conditions"].items()},
            "division_entered": result["division_entered"], "pilot": result["pilot"]}


def report(output, name, faults=()):
    result = {**gate.evaluate(assemble(output, faults)), "faults": list(faults), "pilot_note": PILOT_NOTE}
    write_new(output / "reports" / f"{name}.json", result)
    return result


def replay(output):
    """Re-derive every retained report's verdicts from the retained receipts alone."""
    mismatches = {}
    for path in sorted((output / "reports").glob("*.json")):
        retained = json.loads(path.read_bytes())
        fresh = gate.evaluate(assemble(output, retained["faults"]))
        if verdicts(fresh) != verdicts(retained):
            mismatches[path.name] = {"retained": verdicts(retained), "replayed": verdicts(fresh)}
    return mismatches


def parser():
    commands_parser = argparse.ArgumentParser(description=__doc__)
    commands = commands_parser.add_subparsers(dest="command", required=True)
    for name in ("freeze", "run", "fault-run", "fault-model", "core", "candidate-cores", "bind-fuzz", "report",
                 "replay"):
        commands.add_parser(name).add_argument("--output", type=Path, required=True)
    frozen = commands.choices["freeze"]
    frozen.add_argument("--inventory", type=Path, required=True)
    frozen.add_argument("--scrambled", action="append", required=True, help="SEED=ROOT, once per seed")
    frozen.add_argument("--default-binary", type=Path, required=True)
    frozen.add_argument("--certify-binary", type=Path, required=True)
    frozen.add_argument("--unsat-core-binary", type=Path)
    frozen.add_argument("--p", required=True)
    frozen.add_argument("--confidence", default="0.95")
    for name in ("fault-run", "fault-model", "core", "bind-fuzz", "report"):
        commands.choices[name].add_argument("--fault", action="append", default=[])
    for name in ("fault-run", "fault-model", "core"):
        commands.choices[name].add_argument("--entry", required=True)
    for name in ("fault-run", "fault-model", "bind-fuzz"):
        commands.choices[name].add_argument("--binary", type=Path, help="planted binary; the frozen default if absent")
    commands.choices["fault-run"].add_argument("--input", type=Path, help="altered input planted for this entry")
    commands.choices["core"].add_argument("--keep", default="", help="comma-separated zero-based assertion ordinals")
    commands.choices["core"].add_argument("--producer", required=True)
    commands.choices["bind-fuzz"].add_argument("--ledger", type=Path, required=True)
    commands.choices["report"].add_argument("--name", required=True)
    return commands_parser


def main():
    args = parser().parse_args()
    output = args.output.resolve()
    if args.command == "freeze":
        scrambled = {int(item.split("=", 1)[0]): item.split("=", 1)[1] for item in args.scrambled}
        declaration = {"p": args.p, "confidence": args.confidence, "method": "per-query-binomial-union",
                       "assumptions": ["originals are exchangeable with the division population",
                                       "the seeds of one original are one trial"]}
        binaries = {"default": args.default_binary.resolve(), "certify": args.certify_binary.resolve()}
        if args.unsat_core_binary:
            binaries["unsat-core"] = args.unsat_core_binary.resolve()
        protocol = freeze(args.inventory.resolve(), scrambled, binaries, output, declaration)
        print(json.dumps({"schedule": len(protocol["schedule"]), "declaration_sha256": protocol["declaration_sha256"]}))
        return
    if args.command == "report":
        result = report(output, args.name, args.fault)
        print(json.dumps({name: c["status"] for name, c in result["conditions"].items()}
                         | {"division_entered": result["division_entered"], "pilot": result["pilot"]["passed"]}))
        return
    if args.command == "replay":
        mismatches = replay(output)
        print(json.dumps({"reports": len(list((output / "reports").glob("*.json"))), "mismatches": mismatches}))
        raise SystemExit(1 if mismatches else 0)
    protocol = json.loads((output / "protocol.json").read_bytes())
    directory = evidence_dir(output, args.fault[0] if getattr(args, "fault", None) else None)
    default = pinned(protocol, "default")
    binary = args.binary.resolve() if getattr(args, "binary", None) else default
    pin = protocol["binaries"]["default"]["sha256"] if binary == default else None
    if args.command == "run":
        run_sweep(protocol, directory, default, pin)
        run_certify(protocol, directory)
        run_models(protocol, directory, default,
                   [name for name, receipt in load_receipts(directory / "sweep").items() if receipt["answer"] == "sat"])
    elif args.command == "fault-run":
        run_sweep(protocol, directory, binary, pin, {args.entry}, {args.entry: args.input} if args.input else None)
    elif args.command == "fault-model":
        run_models(protocol, directory, binary, [args.entry])
    elif args.command == "candidate-cores":
        for entry in protocol["schedule"]:
            if entry["status"] == "unsat":
                run_candidate_core(protocol, directory, key(entry))
    elif args.command == "core":
        run_core(protocol, directory, args.entry, [int(i) for i in args.keep.split(",") if i], args.producer)
    else:
        bind_fuzz(directory, args.ledger.resolve(), selection.digest(binary))


if __name__ == "__main__":
    main()
