#!/usr/bin/env python3
"""Freeze and run a division sweep on real receipts.

Every original runs at the sweep limit, every selected row runs at every scrambler seed, every UNSAT answer reruns on
the certify build, and every SAT answer's model goes through the supervised model path. The first wrong answer stops
further launches. Optionally each selected row's primary-seed input runs again at the selection limit, and a sample of
UNSAT rows declared at freeze goes through the Unsat Core track's path.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import queue
import subprocess
import sys
import threading

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import division_pilot as pilot  # noqa: E402
import division_scramble as scramble  # noqa: E402
import materialize_2026_selection as selection  # noqa: E402

SCHEMA = "axiom-division-sweep-v1"
ORIGINAL = "original"
# An original is not in a track's command form; plain competition mode solves it without the track profile.
ORIGINAL_ARGS = ("--competition",)
# A model validation is single-threaded; one core per validation runs eight at a time on eight cores.
MODEL_CORES = 1
LONG_STAGE = "selection-1200"
TOOLCHAIN = HERE / "full_corpus" / "model-validator-toolchain.json"


def entry_for(row, seed, path):
    return {"id": row["id"], "seed": seed, "status": row["status"], "input": str(path),
            "input_sha256": selection.digest(path) if path.is_file() else None}


def schedule_for(population, originals, scrambled, every_row=False):
    """One original run per row of the logic, plus one run per seed for each row the track selected, or for every
    row when `every_row` is set."""
    entries = []
    for row in sorted((row for row in population if row["logic"] == pilot.LOGIC), key=lambda row: row["id"]):
        entries.append(entry_for(row, ORIGINAL, originals / row["id"]))
        if row["selected"] or every_row:
            entries += [entry_for(row, seed, Path(scrambled[seed]) / row["id"]) for seed in gate.SEEDS]
    return entries


def scrambler_pin(scrambler, validation, run):
    """The scrambler, its clean validation, and the receipt of the run that wrote the seed inputs."""
    clean = scramble.clean_validation(validation, scrambler)
    receipt = json.loads(Path(run).read_bytes())
    if receipt.get("schema") != scramble.SCHEMA + "-run" or receipt["scrambler"] != scramble.pin(scrambler) or \
            receipt["validation_sha256"] != selection.digest(Path(validation)) or receipt["counts"]["differs"]:
        raise ValueError("scramble receipt covers another scrambler or validation, or found differing bytes")
    return {**scramble.pin(scrambler),
            "validation": {"path": str(validation), "sha256": selection.digest(Path(validation)),
                           "files": clean["files"], "reproduced": clean["reproduced"]},
            "run": {"path": str(run), "sha256": selection.digest(Path(run)), "counts": receipt["counts"]}}


def long_schedule(population, schedule):
    """Each selected row's primary-seed entry, to run again at the selection limit."""
    selected = {row["id"] for row in population if row["selected"]}
    return [entry for entry in schedule if entry["seed"] == gate.SEEDS[0] and entry["id"] in selected]


def core_sample(population, schedule, size):
    """The first `size` selected UNSAT rows in SHA-256 order of their identity, at the primary seed."""
    unsat = {row["id"] for row in population if row["selected"] and row["status"] == "unsat"}
    entries = sorted((entry for entry in schedule if entry["seed"] == gate.SEEDS[0] and entry["id"] in unsat),
                     key=lambda entry: hashlib.sha256(entry["id"].encode()).hexdigest())
    if len(entries) < size:
        raise ValueError(f"only {len(entries)} selected UNSAT rows for a core sample of {size}")
    return {"size": size, "method": "selected UNSAT rows at the primary seed, lowest SHA-256 of the row identity",
            "names": [pilot.key(entry) for entry in entries[:size]]}


def freeze(inventory, originals, scrambled, binaries, output, declaration, scrambler=None, long_runs=False,
           cores=0):
    """Pin every input and the builds, and hash the risk declaration, before any run. With `scrambler`, a pin
    from `scrambler_pin`, every row runs at every seed; `long_runs` schedules the selection-limit runs and `cores`
    declares a core sample of that size, which needs an unsat-core build."""
    if cores and "unsat-core" not in binaries:
        raise ValueError("a core sample needs the unsat-core build")
    output.mkdir(parents=True, exist_ok=False)
    population = gate.inventory_population(inventory, pilot.TRACK)
    logics = gate.required_logics(pilot.TRACK, pilot.DIVISION)
    declaration = {**declaration, "event": gate.RISK_EVENT, "declared_at": pilot.now(),
                   "future_events": sum(row["logic"] in logics for row in population),
                   "population": f"{pilot.TRACK} {pilot.DIVISION} rows of the SMT-LIB 2025 inventory"}
    schedule = schedule_for(population, originals, scrambled, every_row=scrambler is not None)
    protocol = {"schema": SCHEMA, "track": pilot.TRACK, "division": pilot.DIVISION, "inventory": str(inventory),
                "inventory_summary_sha256": selection.digest(inventory / "summary.json"),
                "binaries": {name: {"path": str(path), "sha256": selection.digest(path)}
                             for name, path in binaries.items()},
                "limit_seconds": gate.SWEEP_SECONDS, "memory_bytes": pilot.MEMORY_BYTES,
                "schedule": schedule, "scrambler": scrambler,
                "long_schedule": long_schedule(population, schedule) if long_runs else [],
                "long_limit_seconds": gate.SELECTION_SECONDS,
                "core_sample": core_sample(population, schedule, cores) if cores else None,
                "declaration": declaration, "declaration_sha256": pilot.sha(pilot.canonical(declaration))}
    pilot.write_new(output / "protocol.json", protocol)
    return protocol


def arguments(entry):
    return ORIGINAL_ARGS if entry["seed"] == ORIGINAL else pilot.COMPETITION_ARGS


def wrong(entry, answer):
    return answer in gate.KNOWN and entry["status"] in gate.KNOWN and answer != entry["status"]


class Launcher:
    """Runs tasks one per core; a task that reports a wrong answer stops every later launch."""

    def __init__(self, cores, ledger):
        self.cores = queue.Queue()
        for core in cores:
            self.cores.put(core)
        self.workers = len(cores)
        self.ledger = ledger
        self.lock = threading.Lock()
        self.stopped = threading.Event()

    def event(self, record):
        with self.lock:
            pilot.append_event(self.ledger, record)

    def run(self, tasks, work):
        def one(task):
            if self.stopped.is_set():
                return
            core = self.cores.get()
            try:
                if work(task, core) == "wrong":
                    self.stopped.set()
            finally:
                self.cores.put(core)

        with ThreadPoolExecutor(max_workers=self.workers) as executor:
            list(executor.map(one, tasks))
        return not self.stopped.is_set()


def run_sweep(protocol, directory, launcher, stage="sweep"):
    """Run every scheduled entry once, or with `stage` LONG_STAGE every long-schedule entry at its limit."""
    binary = pilot.pinned(protocol, "default")
    long = stage == LONG_STAGE
    entries, limit = (protocol["long_schedule"], protocol["long_limit_seconds"]) if long else \
        (protocol["schedule"], protocol["limit_seconds"])

    def work(entry, core):
        target = directory / ("long" if long else "sweep") / pilot.receipt_name(entry)
        if target.exists():
            return None
        path = Path(entry["input"])
        actual = {"input_sha256": selection.digest(path) if path.is_file() else None,
                  "binary_sha256": protocol["binaries"]["default"]["sha256"]}
        if actual["input_sha256"] is None or actual["input_sha256"] != entry["input_sha256"]:
            launcher.event({"event": "refused", "entry": pilot.key(entry), **actual})
            return None
        result = pilot.solve(binary, path, limit, (core,), arguments(entry))
        pilot.write_new(target, {"schema": SCHEMA + "-run", "stage": stage, "id": entry["id"],
                                 "seed": entry["seed"], "limit_seconds": limit, **actual, **result})
        if wrong(entry, result["answer"]):
            launcher.event({"event": "wrong", "entry": pilot.key(entry), "answer": result["answer"], "stage": stage})
            return "wrong"
        return None

    return launcher.run(entries, work)


def run_certify(protocol, directory, launcher):
    binary = pilot.pinned(protocol, "certify")
    entries = {pilot.key(entry): entry for entry in protocol["schedule"]}
    answers = pilot.load_receipts(directory / "sweep")

    def work(name, core):
        target = directory / "certify" / pilot.receipt_name(entries[name])
        if target.exists():
            return None
        result = pilot.solve(binary, entries[name]["input"], protocol["limit_seconds"], (core,),
                             arguments(entries[name]))
        pilot.write_new(target, {"schema": SCHEMA + "-certify", "id": entries[name]["id"],
                                 "seed": entries[name]["seed"],
                                 "binary_sha256": protocol["binaries"]["certify"]["sha256"], **result})
        if wrong(entries[name], result["answer"]):
            launcher.event({"event": "wrong", "entry": name, "answer": result["answer"], "build": "certify"})
            return "wrong"
        return None

    return launcher.run(sorted(name for name, receipt in answers.items() if receipt["answer"] == "unsat"), work)


def run_cores(protocol, directory, launcher):
    """Each declared sample entry through the Unsat Core track's path at the selection limit, the track's own; a core
    cvc5 or Z3 calls SAT stops the stage."""
    entries = {pilot.key(entry): entry for entry in protocol["schedule"]}

    def work(name, core):
        stem = pilot.receipt_name(entries[name])[:-len(".json")]
        done = sorted((directory / "cores").glob(f"{stem}.*.receipt"))
        if not done:
            pilot.run_candidate_core(protocol, directory, name, protocol["long_limit_seconds"])
            done = sorted((directory / "cores").glob(f"{stem}.*.receipt"))
        receipt = json.loads(done[-1].read_bytes())
        if "sat" in receipt["resolve"].values():
            launcher.event({"event": "invalid-core", "entry": name, "resolve": receipt["resolve"]})
            return "wrong"
        return None

    return launcher.run(protocol["core_sample"]["names"], work)


def adopt_models(protocol, directory, source):
    """Take another sweep's model reports for this sweep's SAT answers when a report pins this sweep's default build,
    the same input bytes and the same Dolmen closure and reached a verdict; every other answer stays for the model
    stage."""
    entries = {pilot.key(entry): entry for entry in protocol["schedule"]}
    toolchain = selection.digest(TOOLCHAIN)
    adopted, left = 0, 0
    for name, receipt in sorted(pilot.load_receipts(directory / "sweep").items()):
        if receipt["answer"] != "sat":
            continue
        entry = entries[name]
        report_path = Path(source) / "models" / pilot.receipt_name(entry)
        target = directory / "models" / pilot.receipt_name(entry)
        report = json.loads(report_path.read_bytes()) if report_path.is_file() else None
        if (target.exists() or report is None or report["state"] in ("harness_failure", "unsupported")
                or report["candidate"]["sha256"] != protocol["binaries"]["default"]["sha256"]
                or report["original"]["sha256"] != entry["input_sha256"] or report["toolchain_sha256"] != toolchain):
            left += 1
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(report_path.read_bytes())
        pilot.write_new(target.with_suffix(".binding"), {"id": entry["id"], "seed": entry["seed"]})
        adopted += 1
    return {"adopted": adopted, "left": left}


def bind_fuzz(protocol, directory, ledgers):
    """Bind fuzz ledgers whose every candidate run used this sweep's default build."""
    binary_sha256 = protocol["binaries"]["default"]["sha256"]
    for ledger in ledgers:
        with open(ledger, "rb") as rows:
            for line in rows:
                outcomes = json.loads(line)["outcomes"]
                if any(o["role"] == "candidate" and o["binary_sha256"] != binary_sha256 for o in outcomes):
                    raise ValueError(f"fuzz ledger {ledger} ran a candidate other than the default build")
    pilot.write_new(directory / "fuzz.json", [{"path": str(ledger), "sha256": selection.digest(Path(ledger)),
                                               "logic": pilot.LOGIC, "binary_sha256": binary_sha256}
                                              for ledger in ledgers])


def run_models(protocol, directory, cores):
    """Validate every SAT answer's model, one supervised validation per group of `MODEL_CORES` cores."""
    binary = pilot.pinned(protocol, "default")
    names = sorted(name for name, receipt in pilot.load_receipts(directory / "sweep").items()
                   if receipt["answer"] == "sat")
    groups = [tuple(cores[i:i + MODEL_CORES]) for i in range(0, len(cores) - MODEL_CORES + 1, MODEL_CORES)]
    launcher = Launcher(groups, directory / "ledger.jsonl")

    def work(name, group):
        try:
            pilot.run_models(protocol, directory, binary, [name], group)
        except subprocess.CalledProcessError as error:
            stderr = (error.stderr or b"").decode("utf-8", "replace").strip().splitlines()
            launcher.event({"event": "model-harness-failure", "entry": name, "exit": error.returncode,
                            "stderr": stderr[-1][:500] if stderr else ""})

    launcher.run(names, work)


def assemble(output):
    """Gate input from the sweep receipts; the forecast samples each logic by its selected rows' primary seed."""
    result = pilot.assemble(output)
    result.pop("pilot")
    for receipt in pilot.load_receipts(pilot.evidence_dir(output) / "long").values():
        result["runs"].append({**{field: receipt[field] for field in ("id", "seed", "limit_seconds", "answer",
                                                                       "execution", "stderr_bytes", "memory_overrun",
                                                                       "observed_at")}, "stage": LONG_STAGE})
    rows = [row for row in result["population"] if row["logic"] in gate.required_logics(result["track"],
                                                                                          result["division"])]
    strata = []
    for logic in sorted({row["logic"] for row in rows}):
        members = [row for row in rows if row["logic"] == logic]
        sample = [row["id"] for row in members if row["selected"]] or [row["id"] for row in members]
        strata.append({"name": logic, "population": len(members), "ids": sample})
    result["forecast"] = {"population": len(rows), "strata": strata}
    return result


def report(output, name):
    result = gate.evaluate(assemble(output))
    pilot.write_new(output / "reports" / f"{name}.json", {**result, "faults": []})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("freeze", "run", "report", "replay", "adopt-models", "bind-fuzz"):
        commands.add_parser(name).add_argument("--output", type=Path, required=True)
    frozen = commands.choices["freeze"]
    frozen.add_argument("--inventory", type=Path, required=True)
    frozen.add_argument("--originals", type=Path, required=True, help="root holding each row's original file")
    frozen.add_argument("--scrambled", action="append", required=True, help="SEED=ROOT, once per seed")
    frozen.add_argument("--default-binary", type=Path, required=True)
    frozen.add_argument("--certify-binary", type=Path, required=True)
    frozen.add_argument("--p", required=True)
    frozen.add_argument("--confidence", default="0.95")
    frozen.add_argument("--scrambler", type=Path, help="the official scrambler; every row then runs at every seed")
    frozen.add_argument("--scrambler-validation", type=Path, help="validation receipt from division_scramble.py")
    frozen.add_argument("--scramble-receipt", type=Path, help="receipt of the run that wrote the seed inputs")
    frozen.add_argument("--long-runs", action="store_true",
                        help="run each selected row's primary-seed input again at the selection limit")
    frozen.add_argument("--unsat-core-binary", type=Path)
    frozen.add_argument("--core-sample", type=int, default=0, help="declared number of UNSAT rows for cores")
    commands.choices["run"].add_argument("--stage", choices=("sweep", "certify", "models", "long", "cores"),
                                         action="append")
    commands.choices["adopt-models"].add_argument("--from", dest="source", type=Path, required=True,
                                                  help="evidence directory of an earlier sweep")
    commands.choices["bind-fuzz"].add_argument("--ledger", type=Path, action="append", required=True)
    commands.choices["report"].add_argument("--name", required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    if args.command == "freeze":
        scrambled = {int(item.split("=", 1)[0]): item.split("=", 1)[1] for item in args.scrambled}
        declaration = {"p": args.p, "confidence": args.confidence, "method": "per-query-binomial-union",
                       "assumptions": ["originals are exchangeable with the division population",
                                       "the seeds of one original are one trial"]}
        binaries = {"default": args.default_binary.resolve(), "certify": args.certify_binary.resolve()}
        if args.unsat_core_binary:
            binaries["unsat-core"] = args.unsat_core_binary.resolve()
        pins = (args.scrambler, args.scrambler_validation, args.scramble_receipt)
        if any(pins) and not all(pins):
            parser.error("--scrambler, --scrambler-validation and --scramble-receipt go together")
        scrambler = scrambler_pin(*(path.resolve() for path in pins)) if all(pins) else None
        protocol = freeze(args.inventory.resolve(), args.originals.resolve(), scrambled, binaries, output, declaration,
                          scrambler, args.long_runs, args.core_sample)
        print(json.dumps({"schedule": len(protocol["schedule"]), "declaration_sha256": protocol["declaration_sha256"]}))
        return
    if args.command == "report":
        result = report(output, args.name)
        print(json.dumps({name: c["status"] for name, c in result["conditions"].items()}))
        return
    if args.command == "replay":
        retained = json.loads(max((output / "reports").glob("*.json")).read_bytes())
        fresh = gate.evaluate(assemble(output))
        same = pilot.verdicts({**fresh, "pilot": None}) == pilot.verdicts({**retained, "pilot": None})
        print(json.dumps({"verdicts_reproduced": same}))
        raise SystemExit(0 if same else 1)
    protocol = json.loads((output / "protocol.json").read_bytes())
    directory = pilot.evidence_dir(output)
    if args.command == "adopt-models":
        print(json.dumps(adopt_models(protocol, directory, args.source.resolve())))
        return
    if args.command == "bind-fuzz":
        bind_fuzz(protocol, directory, [path.resolve() for path in args.ledger])
        return
    cores = sorted(os.sched_getaffinity(0))
    stages = args.stage or ["sweep", "certify", "models"]
    if "sweep" in stages and not run_sweep(protocol, directory, Launcher(cores, directory / "ledger.jsonl")):
        raise SystemExit("a wrong answer stopped the sweep")
    if "certify" in stages and not run_certify(protocol, directory, Launcher(cores, directory / "ledger.jsonl")):
        raise SystemExit("a wrong certify answer stopped the reruns")
    if "models" in stages:
        run_models(protocol, directory, cores)
    if "long" in stages and not run_sweep(protocol, directory, Launcher(cores, directory / "ledger.jsonl"), LONG_STAGE):
        raise SystemExit("a wrong answer stopped the selection-limit runs")
    if "cores" in stages and not run_cores(protocol, directory, Launcher(cores, directory / "ledger.jsonl")):
        raise SystemExit("a core cvc5 or Z3 calls SAT stopped the core sample")


if __name__ == "__main__":
    main()
