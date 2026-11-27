#!/usr/bin/env python3
"""Run the dormant datatype file driver and independent solver comparisons."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import random
import re
import resource
import subprocess
import time
import threading

MEMORY_KIB = 16_000_000
SEED = 260610
TEST_PREFIX = "elaboration::dt_syntax::driver::"


def memory_limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_KIB * 1024, MEMORY_KIB * 1024))


def solver_answer(stdout, stderr, code):
    if code != 0 or re.search(r'\(\s*error\s+"',stdout) or "error" in stderr.lower():
        return "error"
    answers = [line.strip() for line in stdout.splitlines()
               if line.strip() in ("sat", "unsat", "unknown")]
    return answers[-1] if answers else "no answer"


def solve(binary, solver, script, stem):
    stem = Path(stem)
    stem.parent.mkdir(parents=True, exist_ok=True)
    stem.with_suffix(".smt2").write_text(script)
    start = time.monotonic()
    with stem.with_suffix(".out").open("w") as stdout, stem.with_suffix(".err").open("w") as stderr:
        command = ["timeout", "-s", "9", "120", str(binary)]
        command += ["-in"] if solver == "z3" else ["--lang=smt2"]
        result = subprocess.run(command, input=script.encode(), stdout=stdout,
                                stderr=stderr, preexec_fn=memory_limit, check=False)
    out = stem.with_suffix(".out").read_text()
    err = stem.with_suffix(".err").read_text()
    return {"answer": solver_answer(out, err, result.returncode),
            "exit": result.returncode, "seconds": time.monotonic() - start,
            "stdout": out, "stderr": err}


def run_test(binary, name, environment, log):
    with Path(log).open("w") as output:
        result = subprocess.run([str(binary), TEST_PREFIX + name, "--ignored", "--exact"],
                                env={**os.environ, **environment}, stdout=output,
                                stderr=output, check=False)
    if result.returncode:
        raise RuntimeError(f"driver failed; see {log}")


def generated():
    rng = random.Random(SEED)
    groups, terms = [], []
    for group in range(40):
        suffix = f"{group}"
        names = ["D", "E", "R", "Pair", "L", "Tree", "A", "B", "C", "U", "V",
                 "a", "b", "p", "q", "e0", "e1", "e2", "rec", "rb", "ru",
                 "pair", "fst", "snd", "nil", "cons", "hd", "tl", "leaf", "value",
                 "branch", "left", "right", "ac", "ab", "bc", "bcf", "cz", "cc",
                 "ca", "x", "en", "record", "l", "tree", "pab", "pba", "u", "v",
                 "bp", "am", "f", "g", "identity"]
        mapping = {name: name + suffix for name in names}
        def rename(text):
            import re
            return re.sub(r"[A-Za-z][A-Za-z0-9]*", lambda m: mapping.get(m[0], m[0]), text)
        declarations = """(set-logic QF_UFDT)(declare-sort U 0)(declare-sort V 0)
        (declare-datatypes ((D 0)) (((a)(b (p Bool)(q D)))))
        (declare-datatypes ((E 0)) (((e0)(e1)(e2))))
        (declare-datatypes ((R 0)) (((rec (rb Bool)(ru U)))))
        (declare-datatypes ((Pair 2)) ((par (S T) ((pair (fst S)(snd T))))))
        (declare-datatypes ((L 1)) ((par (T) ((nil)(cons (hd T)(tl (L T)))))))
        (declare-datatypes ((Tree 1)) ((par (T) ((leaf (value T))(branch (left (Tree T))(right (Tree T)))))))
        (declare-datatypes ((A 0)(B 1)(C 2)) (((ac (ab (B Bool)))) (par (T) ((bc (bcf (C T Bool))))) (par (S T) ((cz)(cc (ca A))))))
        (declare-const x D)(declare-const en E)(declare-const record R)
        (declare-const l (L Bool))(declare-const tree (Tree Bool))
        (declare-const pab (Pair U Bool))(declare-const pba (Pair Bool U))
        (declare-const u U)(declare-const v V)(declare-const bp Bool)(declare-const am A)
        (declare-fun f (D) D)(declare-fun g (D) Bool)
        (define-fun identity ((z D)) D (let ((k z)) k))"""
        declarations = rename(" ".join(declarations.split()))
        groups.append(declarations)
        choices = [
            "x", "(b bp x)", "(q a)", "(p a)", "((_ is a) x)",
            "(match x ((whole whole)(a a)((b h t) t)))",
            "(match x ((a true)((b h t) h)))",
            "(match (b true a) (((b h t) h)(whole false)(a false)))",
            "(match x (((b h t) t)(a x)(whole a)))",
            "(match x (((b h t) (= t t))(a true)))",
            "(match (b true a) ((whole (= whole (b true a)))))",
            "(= (q (b bp x)) x)", "(ite bp (b bp x) x)", "(= u u)",
            "(distinct x a (f x))",
            "(let ((h x)) (let ((h a)(t h)) (= t x)))",
            "(= (identity x) (identity x))", "(g (f x))",
            "(as nil (L Bool))", "(cons bp (as nil (L Bool)))",
            "(hd (as nil (L Bool)))",
            "(match l ((whole whole)(nil (as nil (L Bool)))((cons h t) t)))",
            "(branch (leaf bp) (leaf false))",
            "(match tree (((leaf z) z)((branch h t) (match h (((leaf z) z)(other false))))))",
            "(match en ((e0 true)(e1 false)(e2 bp)))",
            "(match record (((rec h t) (= t u))(whole false)))",
            "(= (fst pab) u)", "(= (snd pba) u)",
            "(xor (and bp true) (or bp false) (=> bp false true))",
            "(= am (ca (as cz (C Bool Bool))))",
            "(= (snd (pair u bp)) bp)", "(= (fst (pair bp u)) bp)",
            "(match (b true a) (((b h t) (= h true))(a false)))",
            "(let ((k (f x))) (match x ((a k)((b h t) (ite h k k)))))",
            "(match x ((a (match x ((whole whole))))((b h t) t)))",
            "(ite bp u u)", "(ite bp (as nil (L U)) (cons u (as nil (L U))))",
        ]
        count = 38 if group < 20 else 37
        for index in range(count):
            choice = choices[index % len(choices)] if index < len(choices) else rng.choice(choices)
            if index % 5 == 0:
                choice = f"(let ((k {choice})) (let ((k k)) k))"
            terms.append((group, rename(choice)))
    assert len(terms) == 1500
    return groups, terms


def generated_evidence(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    groups, terms = generated()
    inputs = output / "generated-input.tsv"
    inputs.write_text("".join(f"{groups[group]}\t{text}\n" for group, text in terms))
    printed = output / "generated-printed.tsv"
    run_test(args.binary, "print_sample", {"DT_TEXT_TERMS": str(inputs), "DT_TEXT_PRINTED": str(printed)}, output / "generated-driver.log")
    rows = [line.split("\t") for line in printed.read_text().splitlines()]
    assert len(rows) == len(terms)
    signatures=output/"signature-input.txt"
    signatures.write_text("\n".join(groups)+"\n")
    signature_printed=output/"signature-printed.txt"
    run_test(args.binary,"signature_sample",{"DT_TEXT_SIGNATURES":str(signatures),"DT_TEXT_SIGNATURES_PRINTED":str(signature_printed)},output/"signature-driver.log")
    signature_rows=signature_printed.read_text().splitlines()
    assert len(signature_rows)==40
    signature_evidence=[]
    for group,(original,text) in enumerate(zip(groups,signature_rows)):
        answers={}
        for name,binary in [("cvc5",args.cvc5),("z3",args.z3)]:
            answers[name]={side:solve(binary,name,script+"(check-sat)",output/"signature-raw"/f"{group}-{name}-{side}") for side,script in [("original",original),("printed",text)]}
        signature_evidence.append({"group":group,"printed":text,"solvers":answers})
    (output/"signatures.json").write_text(json.dumps(signature_evidence,indent=2))
    def compare(item):
        index, ((group, original), row) = item
        if row[0] != "OK":
            return {"row": index, "group": group, "original": original, "reader": row}
        _, sort, text = row
        operator = "xor" if sort == "Bool" else "distinct"
        script = groups[group] + f"(assert ({operator} {original} {text}))(check-sat)"
        answers = {name: solve(binary, name, script, output / "generated-raw" / f"{index:04}-{name}")
                   for name, binary in [("cvc5", args.cvc5), ("z3", args.z3)]}
        return {"row": index, "group": group, "original": original,
                "printed": text, "sort": sort, "solvers": answers}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        evidence = list(pool.map(compare, enumerate(zip(terms, rows))))
    (output / "generated.json").write_text(json.dumps(evidence, indent=2))
    pins = {name: hashlib.sha256(binary.read_bytes()).hexdigest() for name, binary in [("cvc5", args.cvc5), ("z3", args.z3)]}
    header = "".join(f"# {name} binary sha256 {digest}\n" for name, digest in pins.items())
    if args.fixtures:
        args.fixtures.mkdir(parents=True, exist_ok=True)
        (args.fixtures / "groups.tsv").write_text(header + f"# seed {SEED}\n" + "".join(f"{i}\t{text}\n" for i, text in enumerate(groups)))
        text = header + f"# seed {SEED}; row group original printed sort cvc5 z3\n"
        for row in evidence:
            text += "\t".join(str(row[k]) for k in ["row", "group", "original", "printed", "sort"]) + "\t" + "\t".join(row["solvers"][name]["answer"] for name in ["cvc5", "z3"]) + "\n"
        (args.fixtures / "terms.tsv").write_text(text)
    print({name: sum(row.get("solvers", {}).get(name, {}).get("answer") == "unsat" for row in evidence) for name in ["cvc5", "z3"]})


def malformed_evidence(args):
    rows = [line.split("\t") for line in args.table.read_text().splitlines() if not line.startswith("#")]
    def compare(row):
        id, kind, start, end, script = row
        return {"id": id, "kind": kind, "span": [int(start), int(end)], "solvers":
                {name: solve(binary, name, script + "(check-sat)", args.output / "malformed-raw" / f"{id}-{name}")
                 for name, binary in [("cvc5", args.cvc5), ("z3", args.z3)]}}
    args.output.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(compare, rows))
    (args.output / "malformed.json").write_text(json.dumps(results, indent=2))
    print({name: sum(row["solvers"][name]["answer"] == "error" for row in results) for name in ["cvc5", "z3"]})


def census(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    done = {row["path"] for row in map(json.loads, (output / "done.jsonl").read_text().splitlines())} if (output / "done.jsonl").exists() else set()
    paths = [line for line in args.paths.read_text().splitlines() if line not in done]
    active=set()
    lock=threading.Lock()
    ended=threading.Event()
    peak=[0]
    start_all=time.monotonic()
    def resident(pid):
        pending=[pid]
        total=0
        while pending:
            current=pending.pop()
            try:
                total+=int(Path(f"/proc/{current}/statm").read_text().split()[1])*os.sysconf("SC_PAGE_SIZE")//1024
                pending.extend(map(int,Path(f"/proc/{current}/task/{current}/children").read_text().split()))
            except (FileNotFoundError,ProcessLookupError,ValueError):
                pass
        return total
    def monitor():
        while not ended.wait(0.01):
            with lock:pids=list(active)
            peak[0]=max(peak[0],sum(resident(pid) for pid in pids))
    watcher=threading.Thread(target=monitor)
    watcher.start()
    def read(item):
        index, path = item
        stem = output / "files" / str(hashlib.sha256(path.encode()).hexdigest())
        stem.parent.mkdir(exist_ok=True)
        listing, row_path = stem.with_suffix(".paths"), stem.with_suffix(".row")
        listing.write_text(path + "\n")
        if row_path.exists():
            row_path.unlink()
        env = {**os.environ, "DT_TEXT_PATHS": str(listing), "DT_TEXT_OUTPUT": str(row_path)}
        start = time.monotonic()
        with stem.with_suffix(".out").open("w") as out, stem.with_suffix(".err").open("w") as err:
            process=subprocess.Popen(["time", "-f", "%M", "-o", str(stem.with_suffix(".rss")), "timeout", "-s", "9", "300", str(args.binary), TEST_PREFIX + "whole_file_sample", "--ignored", "--exact"], env=env, stdout=out, stderr=err, preexec_fn=memory_limit)
            with lock:active.add(process.pid)
            code=process.wait()
            with lock:active.remove(process.pid)
        seconds = time.monotonic() - start
        row = row_path.read_text().strip() if row_path.exists() else ""
        rss = stem.with_suffix(".rss").read_text().strip().splitlines()[-1]
        record = {"path": path, "seconds": seconds, "peak_kib": int(rss), "exit": code, "row": row}
        if not row or code:
            record["stopped"] = "time" if seconds >= 299 else "memory" if "memory" in stem.with_suffix(".err").read_text().lower() else "process"
        return record
    with (output / "done.jsonl").open("a") as done_file, concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for record in pool.map(read, enumerate(paths)):
            done_file.write(json.dumps(record) + "\n")
            done_file.flush()
    ended.set()
    watcher.join()
    (output/"run.json").write_text(json.dumps({"files":len(paths),"wall_seconds":time.monotonic()-start_all,"sampled_peak_kib":peak[0],"rss_sample_seconds":0.01,"sum_file_seconds":sum(json.loads(line)["seconds"] for line in (output/"done.jsonl").read_text().splitlines())},indent=2))
    print(len(paths), "completed")


def printed_library(args):
    args.output.mkdir(parents=True,exist_ok=True)
    paths=args.paths.read_text().splitlines()
    def compare(item):
        index,path=item
        stem=args.output/"library-printed"/f"{index:03}"
        stem.mkdir(parents=True,exist_ok=True)
        listing,rows,printed=stem/"input.paths",stem/"reader.row",stem/"printed.smt2"
        listing.write_text(path+"\n")
        with (stem/"reader.out").open("w") as out,(stem/"reader.err").open("w") as err:
            code=subprocess.run(["timeout","-s","9","300",str(args.binary),TEST_PREFIX+"whole_file_sample","--ignored","--exact"],env={**os.environ,"DT_TEXT_PATHS":str(listing),"DT_TEXT_OUTPUT":str(rows),"DT_TEXT_PRINTED_FILE":str(printed)},stdout=out,stderr=err,preexec_fn=memory_limit,check=False).returncode
        row=rows.read_text().strip() if rows.exists() else ""
        if code or not printed.exists(): return {"path":path,"reader_exit":code,"row":row,"solvers":{}}
        original=Path(path).read_text()
        text=printed.read_text()
        answers={}
        for name,binary in [("cvc5",args.cvc5),("z3",args.z3)]:
            answers[name]={side:solve(binary,name,script,stem/f"{name}-{side}") for side,script in [("original",original),("printed",text)]}
        result={"path":path,"reader_exit":code,"row":row,"solvers":answers}
        (stem/"result.json").write_text(json.dumps(result,indent=2))
        return result
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(compare,enumerate(paths)))
    (args.output/"printed-library.json").write_text(json.dumps(results,indent=2))
    print({name:sum(r["solvers"].get(name,{}).get("original",{}).get("answer") in ["sat","unsat","unknown"] and r["solvers"][name]["original"]["answer"]==r["solvers"][name]["printed"]["answer"] for r in results) for name in ["cvc5","z3"]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["generated", "malformed", "census", "printed-library"])
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--cvc5", type=Path, default=os.environ.get("AXIOM_BENCH_CVC5"))
    parser.add_argument("--z3", type=Path, default=os.environ.get("AXIOM_BENCH_Z3"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--fixtures", type=Path)
    parser.add_argument("--paths", type=Path)
    parser.add_argument("--table", type=Path)
    args = parser.parse_args()
    if args.mode != "census" and (args.cvc5 is None or args.z3 is None):
        parser.error("provide --cvc5/--z3 or AXIOM_BENCH_CVC5/AXIOM_BENCH_Z3")
    {"generated": generated_evidence, "malformed": malformed_evidence, "census": census,"printed-library":printed_library}[args.mode](args)


if __name__ == "__main__":
    main()
