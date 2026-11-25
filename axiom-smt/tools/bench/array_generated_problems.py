#!/usr/bin/env python3
"""Seeded QF_AX originals, reference abstracts, and independent solver judgments."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shlex
import subprocess
import time

import array_reference_vectors as reference
import array_problem_abstract as problem_abstract

GROUP_COUNTS = {
    "distinct": 1000, "array_ite": 1000, "two_index_sorts": 1000,
    "shared_index_sort": 400, "singleton_sort": 400,
    "deep_stores": 400, "long_chains": 400, "unused_aliases": 400,
}
CONTROL_SHAPES = {
    "h_ref_bool_elem": "interpreted-sort", "h_ref_bool_idx": "interpreted-sort",
    "h_ref_nested_elem": "nested", "h_ref_nested_idx": "nested",
    "h_ref_fun_arg": "function-over-arrays", "h_ref_fun_ret": "function-over-arrays",
    "h_ref_fun_elem_only": "function-over-arrays",
    "h_ref_const_plain": "const-array", "h_ref_const_store": "const-array",
}
CONTROL_PER_SHAPE = 25
DEFAULT_SEED = 20261013
SOLVER_SECONDS = 60
WALL_SECONDS = 120
MEMORY_KB = 16000000
COLUMNS = ("key", "group", "intended", "refusal", "assertions",
           "original_sha256", "abstract_sha256", "roles_sha256")

ALIAS_TEMPLATE = '(set-logic QF_AX)\n(set-info :status unsat)\n(declare-sort I 0)\n(declare-sort E 0)\n(declare-fun i0 () I)\n(declare-fun i1 () I)\n(declare-fun e0 () E)\n(declare-fun e1 () E)\n(declare-fun e2 () E)\n(declare-fun e3 () E)\n(declare-fun e4 () E)\n(declare-fun e5 () E)\n(declare-fun a () (Array I E))\n(declare-fun b () (Array I E))\n(declare-fun c () (Array I E))\n(declare-fun p () Bool)\n(declare-fun q () Bool)\n(declare-fun unused0 () (Array I E))\n(declare-fun unused1 () (Array I E))\n(declare-fun unused2 () (Array I E))\n(assert (or q (= (select (store a i1 e2) i1) e2)))\n(assert (= a b))\n(assert (= (select (store b i0 e0) i0) e0))\n(assert (or q (= (select (store c i0 e3) i0) e3)))\n(assert (= (select (store a i1 e3) i1) e3))\n(assert (not (= (select (ite p a b) i1) (select b i0))))\n(assert (ite p (= (select (store b i1 e1) i1) e1) true))\n(assert (= (select (store (ite p a b) i0 e5) i0) e5))\n(assert (= i1 i0))\n(assert (|=>| p (= (select (store a i0 e5) i0) e5)))\n(assert (ite p (= (select (store (ite p a b) i0 e4) i0) e4) true))\n(assert (or q (= (select (store b i1 e4) i1) e4)))\n(assert (or q (= (select (store a i1 e2) i1) e2)))\n(assert (ite p (= (select (store c i1 e2) i1) e2) true))\n(assert (|=>| p (= (select (store a i0 e0) i0) e0)))\n(assert (= (select (store a i1 e5) i1) e5))\n(assert (= (select (store c i0 e3) i0) e3))\n(assert (= (select (store c i0 e4) i0) e4))\n(assert (= (select (store a i0 e0) i0) e0))\n(check-sat)\n'


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def store_chain(base, cells):
    for index, element in cells:
        base = "(store %s %s %s)" % (base, index, element)
    return base


def problem(group, number, seed):
    if group == "unused_aliases" and number % 8 == 1:
        forms = reference.reader.read_sexps(ALIAS_TEMPLATE)
        names = {form[1] for form in forms if isinstance(form, list) and form and
                 form[0] in ("declare-sort", "declare-fun")}
        suffix = "_%s_%04d" % (seed, number)
        pattern = r"(?<![A-Za-z0-9_])(" + "|".join(re.escape(name) for name in sorted(names, key=len, reverse=True)) + r")(?![A-Za-z0-9_])"
        text = re.sub(pattern, lambda match: match[0] + suffix, ALIAS_TEMPLATE)
        return text, "unsat", text.count("(assert")
    rng = random.Random(int(hashlib.sha256(
        (str(seed) + ":" + group + ":" + str(number)).encode()).hexdigest(), 16))
    unsat = bool(number % 2)
    witness_sensitive = number % 4 == 3
    indices = ["i%d" % n for n in range(rng.randint(2, 5))]
    elements = ["e%d" % n for n in range(6)]
    i, j = rng.sample(indices, 2)
    x, y = rng.sample(elements, 2)
    declarations = ["(declare-sort I 0)", "(declare-sort E 0)"]
    declarations += ["(declare-fun %s () I)" % n for n in indices]
    declarations += ["(declare-fun %s () E)" % n for n in elements]
    declarations += ["(declare-fun %s () (Array I E))" % n for n in ("a", "b", "c")]
    declarations += ["(declare-fun %s () Bool)" % n for n in ("p", "q")]
    assertions = []
    chosen = "(ite p a b)"
    simple = "(store a %s %s)" % (i, x)
    if group == "distinct":
        count = rng.randint(3, 5)
        terms = ["(store a %s %s)" % (i, e) for e in elements[:count]]
        assertions.append("(distinct %s)" % " ".join(elements[:count]))
        if unsat:
            if witness_sensitive:
                terms[1] = "(store %s %s %s)" % (terms[0], i, elements[0])
            else:
                terms[1] = "(store a %s %s)" % (j, elements[0])
                assertions.append("(= %s %s)" % (i, j))
        assertions.append("(distinct %s)" % " ".join(terms))
    elif group == "array_ite":
        branch = number // 2 % 3
        truth = rng.choice([True, False])
        assertions.append("p" if truth else "(not p)")
        chosen = "(ite p %s %s)" % (simple, "(store b %s %s)" % (j, y))
        if branch == 0:
            term = "(select %s %s)" % (chosen, i if truth else j)
            atom = "(= %s %s)" % (term, x if truth else y)
        elif branch == 1:
            term = "(store %s %s %s)" % (chosen, j, y)
            atom = "(= (select %s %s) %s)" % (term, j, y)
        else:
            term = simple if truth else "(store b %s %s)" % (j, y)
            atom = "(= %s %s)" % (chosen, term)
        if witness_sensitive:
            assertions.append(atom)
            cell_index, cell_element = (j, y) if branch == 1 or not truth else (i, x)
            left = term if branch == 1 else chosen
            assertions.append("(distinct %s (store %s %s %s))" % (left, left, cell_index, cell_element))
        else:
            assertions.append("(not %s)" % atom if unsat else atom)
    elif group in ("two_index_sorts", "shared_index_sort"):
        index_sort = "J" if group == "two_index_sorts" else "I"
        if index_sort == "J":
            declarations.append("(declare-sort J 0)")
        declarations += ["(declare-sort F 0)", "(declare-fun f () F)",
                         "(declare-fun k () %s)" % index_sort,
                         "(declare-fun d () (Array %s F))" % index_sort,
                         "(declare-fun t () (Array %s F))" % index_sort]
        assertions.append("(= (select (store (ite q d t) k f) k) f)")
        assertions.append("(= b a)")
        left = "(store %s %s %s)" % (chosen, i, x)
        right = "(store %s %s %s)" % (chosen, j, x if unsat else y)
        if witness_sensitive:
            right = "(store %s %s %s)" % (left, j, x)
        assertions += ["(= %s %s)" % (i, j), "(distinct %s %s)" % (x, y)]
        assertions.append("(distinct %s %s)" % (left, right))
    elif group == "singleton_sort":
        singleton_index = number // 2 % 2 == 0
        constants = indices if singleton_index else elements
        assertions += ["(= %s %s)" % (left, right)
                       for pos, left in enumerate(constants)
                       for right in constants[pos + 1:]]
        left = "(store a %s %s)" % (i, x)
        right = "(store a %s %s)" % (j if singleton_index else i,
                                      x if singleton_index and unsat else y)
        if witness_sensitive:
            right = "(store %s %s %s)" % (left, j if singleton_index else i,
                                          x if singleton_index else y)
        if singleton_index:
            assertions.append("(distinct %s %s)" % (x, y))
            atom = "(distinct %s %s)" % (left, right)
        else:
            atom = "(= %s %s)" % (left, right)
            if unsat:
                atom = "(not %s)" % atom
        assertions.append(atom)
    elif group == "deep_stores":
        base = "(store %s %s %s)" % (chosen, i, x)
        if number // 2 % 2:
            body = "(= v (store v %s %s))" % (j, y)
        else:
            body = "(= (select v %s) %s)" % (j, y)
        bound = "(let ((u %s)) (let ((v (store u %s %s))) %s))" % (base, j, y, body)
        depth = rng.randint(2, 7)
        atom = "(not %s)" % bound if unsat else bound
        for level in range(depth):
            atom = "(and %s (=> %s %s))" % (atom, "p" if level % 2 else "q", bound)
        assertions.append(atom)
        assertions.append("(= (ite p a b) (ite p a b))")
    elif group == "long_chains":
        cells = [(rng.choice(indices), rng.choice(elements)) for _ in range(rng.randint(5, 12))]
        left = store_chain(chosen, cells + [(i, x), (j, y)])
        right = store_chain(chosen, cells + [(i, x), (j, y), (j, y)])
        atom = "(= %s %s)" % (left, right)
        assertions.append("(not %s)" % atom if unsat else atom)
        assertions.append("(distinct %s %s)" % (x, y))
    elif group == "unused_aliases":
        declarations += ["(declare-fun unused%d () (Array I E))" % n for n in range(rng.randint(1, 5))]
        if number % 4 < 2:
            assertions.append("(= a b)")
            atom = "(= (select a %s) (select b %s))" % (i, j)
            if unsat:
                assertions.append("(= %s %s)" % (i, j))
            assertions.append("(not %s)" % atom if unsat or number % 8 == 0 else atom)
            assertions.append("(= (select (store (ite p a b) %s %s) %s) %s)" % (i, x, i, x))
        else:
            assertions += ["(= a b)", "(= %s %s)" % (i, j)]
            atom = "(= (select (ite p a b) %s) (select b %s))" % (i, j)
            if witness_sensitive:
                assertions.append(atom)
                left = "(store %s %s %s)" % (chosen, i, x)
                assertions.append("(distinct %s (store %s %s %s))" % (left, left, j, x))
            else:
                assertions.append(atom)
            assertions.append("(= (select %s %s) %s)" % (simple, i, x))
    else:
        raise ValueError("unknown group: " + group)
    target = (len(assertions) if group == "unused_aliases" and number % 4 < 2
              else rng.randint(max(2, len(assertions)), 40))
    for _ in range(target - len(assertions)):
        k, e = rng.choice(indices), rng.choice(elements)
        base = rng.choice(["a", "b", "c", chosen])
        atom = "(= (select (store %s %s %s) %s) %s)" % (base, k, e, k, e)
        assertions.append(rng.choice([atom, "(=> p %s)" % atom,
                                      "(or q %s)" % atom, "(ite p %s true)" % atom]))
    rng.shuffle(assertions)
    status = "unsat" if unsat else "sat"
    text = ["(set-logic QF_AX)", "(set-info :status %s)" % status] + declarations
    text += ["(assert %s)" % a for a in assertions] + ["(check-sat)", "(exit)"]
    return "\n".join(text) + "\n", status, len(assertions)


def generate(destination, seed=DEFAULT_SEED, per_group=None):
    destination = Path(destination).resolve()
    destination.mkdir(parents=True, exist_ok=True)
    rows = []

    def save(key, group, text, status, refusal, assertions):
        original = destination / "orig" / key
        original.parent.mkdir(parents=True, exist_ok=True)
        original.write_text(text)
        abstract, roles = problem_abstract.build_abstract(original, destination / "abstract" / Path(key).parent)
        rows.append(dict(key=key, group=group, intended=status, refusal=refusal,
                         assertions=assertions, original_sha256=digest(original),
                         abstract_sha256=digest(abstract), roles_sha256=digest(roles)))

    for group, count in GROUP_COUNTS.items():
        for number in range(count if per_group is None else per_group):
            text, status, assertions = problem(group, number, seed)
            save("%s/%04d.smt2" % (group, number), group, text, status, "", assertions)
    for name, refusal in CONTROL_SHAPES.items():
        base = (reference.FIXTURE / "orig" / (name + ".smt2")).read_text()
        if refusal == "const-array":
            base = base.replace("(declare-sort Idx 0)", "(declare-sort Idx 0)\n(declare-sort Elem 0)\n(declare-fun e0 () Elem)\n(declare-fun e1 () Elem)")
            base = base.replace("Bool", "Elem").replace("true", "e1").replace("false", "e0")
        count = CONTROL_PER_SHAPE * (2 if name == "h_ref_bool_elem" else 1)
        for number in range(count):
            text = base.replace("(check-sat)", "(assert true)\n" * (number + 1) + "(check-sat)")
            save("control/%s_%02d.smt2" % (name, number), "control", text, "sat", refusal,
                 text.count("(assert"))
    for number in range(20):
        text = "\n".join(["(set-logic QF_AX)", "(set-info :status unsat)",
            "(declare-sort I 0)", "(declare-sort E 0)",
            "(declare-fun a () (Array I E))", "(declare-fun i () I)",
            "(declare-fun e0 () E)",
            "(assert (= a ((as const (Array I E)) e0)))",
            "(assert (distinct (select a i) e0))"] + ["(assert true)"] * number + ["(check-sat)"]) + "\n"
        save("control/constant_meaning_%02d.smt2" % number, "control", text, "unsat", "const-array", text.count("(assert"))
    with (destination / "problems.tsv").open("w") as stream:
        writer = csv.DictWriter(stream, COLUMNS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    (destination / "generation.json").write_text(json.dumps(
        dict(seed=seed, counts={g: sum(r["group"] == g for r in rows) for g in GROUP_COUNTS},
             control=sum(r["group"] == "control" for r in rows),
             generator_sha256=digest(__file__), reference_sha256=reference.tool_sha256(),
             builder_sha256=digest(problem_abstract.__file__), oracle_sha256s=reference.oracle_sha256s()),
        sort_keys=True, indent=2) + "\n")
    return rows


def read_problems(destination):
    with (Path(destination) / "problems.tsv").open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def manifest_item(destination, row, status):
    original = destination / "orig" / row["key"]
    abstract = destination / "abstract" / row["key"]
    roles = abstract.with_suffix(".roles")
    for key, path in (("original", original), ("abstract", abstract), ("roles", roles)):
        if digest(path) != row[key + "_sha256"]:
            raise ValueError("changed generated input: " + str(path))
    return dict(file=str(original), key=row["key"], declared=status,
                abstract=str(abstract), roles=str(roles),
                original_sha256=row["original_sha256"], abstract_sha256=row["abstract_sha256"],
                roles_sha256=row["roles_sha256"])


def solver_command(name, binary, runner, cpu_set, version=False):
    command = ["taskset", "-c", cpu_set] if cpu_set else []
    command += shlex.split(runner) if runner else []
    command += ["bash", "-c", 'ulimit -v "$1"; shift; exec "$@"',
                "array-judge", str(MEMORY_KB), "timeout", "-s", "KILL", str(WALL_SECONDS), binary]
    if version:
        return command + ["--version"]
    return command + (reference.CVC5_FLAGS + ["--tlimit=" + str(SOLVER_SECONDS * 1000)]
                      if name == "cvc5" else ["-in", "-T:" + str(SOLVER_SECONDS)])


def judge_one(destination, row, name, binary, binary_hash, runner, cpu_set):
    folder = destination / "judges" / name / Path(row["key"]).parent
    folder.mkdir(parents=True, exist_ok=True)
    receipt = folder / (Path(row["key"]).name + ".json")
    config = dict(binary_sha256=binary_hash, original_sha256=row["original_sha256"],
                  seconds=SOLVER_SECONDS, command=solver_command(name, binary, runner, cpu_set))
    if receipt.exists():
        previous = json.loads(receipt.read_text())
        if previous["config"] != config:
            raise ValueError("changed judge configuration: " + str(receipt))
        return previous
    source = destination / "orig" / row["key"]
    if digest(source) != row["original_sha256"]:
        raise ValueError("changed original: " + str(source))
    start = time.monotonic()
    output = folder / (source.name + ".stdout")
    with source.open() as input_stream, output.open("w") as output_stream, (folder / (source.name + ".stderr")).open("w") as error_stream:
        proc = subprocess.run(config["command"], stdin=input_stream,
                              stdout=output_stream, stderr=error_stream, check=False)
    answers = re.findall(r"^(sat|unsat|unknown)$", output.read_text(), re.M)
    answer = answers[0] if proc.returncode == 0 and len(answers) == 1 else "no-answer"
    result = dict(config=config, answer=answer, returncode=proc.returncode,
                  seconds=time.monotonic() - start)
    receipt.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    return result


def judge(destination, cvc5, z3, runner="", cpu_set="", jobs=4, summary=None):
    destination = Path(destination).resolve()
    rows = read_problems(destination)
    identities = {}
    for name, binary in (("cvc5", cvc5), ("z3", z3)):
        version_output = destination / (name + "-version.stdout")
        with version_output.open("w") as output_stream, (destination / (name + "-version.stderr")).open("w") as error_stream:
            proc = subprocess.run(solver_command(name, binary, runner, cpu_set, version=True),
                                  stdout=output_stream, stderr=error_stream, check=False)
        if proc.returncode:
            raise ValueError("solver version failed: " + name)
        identities[name] = dict(version=version_output.read_text().strip().splitlines()[0], sha256=digest(binary))
    (destination / "solver-identities.json").write_text(json.dumps(identities, sort_keys=True, indent=2) + "\n")

    def one(row):
        a = judge_one(destination, row, "cvc5", cvc5, identities["cvc5"]["sha256"], runner, cpu_set)
        b = judge_one(destination, row, "z3", z3, identities["z3"]["sha256"], runner, cpu_set)
        agreed = a["answer"] == b["answer"] and a["answer"] in ("sat", "unsat")
        return dict(key=row["key"], group=row["group"], cvc5=a["answer"], z3=b["answer"],
                    expected=a["answer"] if agreed else "kept-apart",
                    intended=row["intended"], cvc5_returncode=a["returncode"], z3_returncode=b["returncode"])

    admitted = [r for r in rows if not r["refusal"]]
    judgments = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for value in pool.map(one, rows):
            judgments.append(value)
    with (destination / "judgments.tsv").open("w") as stream:
        writer = csv.DictWriter(stream, judgments[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(judgments)
    expected = {j["key"]: j["expected"] for j in judgments}
    manifest = [manifest_item(destination, r, expected[r["key"]])
                for r in admitted if expected[r["key"]] != "kept-apart"]
    controls = [manifest_item(destination, r, "refused:" + r["refusal"])
                for r in rows if r["refusal"]]
    for name, items in (("manifest.json", manifest), ("control-manifest.json", controls)):
        (destination / name).write_text(json.dumps(items, sort_keys=True, indent=2) + "\n")
    kept = [j for j in judgments if j["expected"] == "kept-apart"]
    (destination / "kept-apart.json").write_text(json.dumps(kept, sort_keys=True, indent=2) + "\n")
    seed = json.loads((destination / "generation.json").read_text())["seed"]
    lines = ["# seed %s" % seed]
    for name, identity in identities.items():
        lines += ["# %s_version %s" % (name, identity["version"]),
                  "# %s_binary_sha256 %s" % (name, identity["sha256"])]
    lines += ["# per_solver_seconds %d wall_kill_seconds %d memory_kb %d" % (SOLVER_SECONDS, WALL_SECONDS, MEMORY_KB),
              "group\tcount\tsat\tunsat\tkept_apart\tseed"]
    for group in (*GROUP_COUNTS, "control"):
        group_rows = [j for j in judgments if j["group"] == group]
        counts = [len(group_rows)] + [sum(j["expected"] == s for j in group_rows) for s in ("sat", "unsat", "kept-apart")]
        lines.append("\t".join(map(str, [group, *counts, seed])))
    (Path(summary).resolve() if summary else destination / "generated-summary.tsv").write_text("\n".join(lines) + "\n")
    mismatch = [j for j in judgments if j["expected"] != "kept-apart" and j["expected"] != j["intended"]]
    print(json.dumps(dict(agree=len(manifest), kept_apart=len(kept), prediction_mismatch=mismatch), sort_keys=True), flush=True)
    return judgments


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    gen = sub.add_parser("generate")
    gen.add_argument("--seed", type=int, default=DEFAULT_SEED)
    gen.add_argument("--per-group", type=int)
    gen.add_argument("--out-dir", required=True)
    judges = sub.add_parser("judge")
    judges.add_argument("--out-dir", required=True)
    judges.add_argument("--cvc5", default=os.environ.get("AXIOM_BENCH_CVC5"))
    judges.add_argument("--z3", default=os.environ.get("AXIOM_BENCH_Z3"))
    judges.add_argument("--runner", default=os.environ.get("AXIOM_SMT_RUNNER", ""))
    judges.add_argument("--cpu-set", default=os.environ.get("AXIOM_CPU_SET", ""))
    judges.add_argument("--jobs", type=int, default=4)
    judges.add_argument("--summary")
    args = parser.parse_args(argv)
    if args.mode == "generate":
        if args.per_group is not None and args.per_group < 2:
            parser.error("per-group must be at least two")
        print(json.dumps(dict(problems=len(generate(args.out_dir, args.seed, args.per_group)), seed=args.seed)), flush=True)
    else:
        if not args.cvc5 or not args.z3 or args.jobs < 1:
            parser.error("both solver binaries and positive jobs required")
        judge(args.out_dir, args.cvc5, args.z3, args.runner, args.cpu_set, args.jobs, args.summary)


if __name__ == "__main__":
    main()
