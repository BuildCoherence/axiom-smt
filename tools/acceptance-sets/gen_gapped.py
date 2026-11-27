#!/usr/bin/env python3
"""Seeded QF_UF incremental scripts with a designed gapped term of one
of nine kinds.

Extends gen_reuse.py (same pool helpers, same declaration pool, same
cross-check/scope re-use) and covers every kind of term QF_UF has, in
every position it can stand in:
  ite_u     term-level ite, U branches (constants or applications),
            condition a Bool constant / an equality / an application
            of a Boolean-valued function / a compound; nested ite
  ite_b     Boolean ite (Boolean branches)
  eq        equality: two U terms, two Booleans, two applications
  distinct  over two, three, four U terms
  app_u     U application with non-Boolean arguments only,
            including nested applications
  boolfun   application of a Boolean-valued function, as an asserted
            atom, inside a connective, or as an argument
  define    define-fun name of Bool or U sort, used in several scopes
  let       (let ...) of U or Bool body
  app_bool  application with a Boolean argument

Each script has exactly one gapped term: introduced inside a scope
(check 1), that scope popped, then one or two checks whose query does
not contain the term, then the term used again, by one of three
mechanisms:
  popandpush  the re-use check is a fresh scope after the gap's pop
  push        the re-use check is inside the scope the gap check
              opened (pushed after the term's scope was popped)
  append      the re-use check is a plain append at the outer level
The last check is biased unsatisfiable through the gapped term's
definition (as in the ite script: assert the condition, then assert
that the ite differs from its taken branch), since a wrong sat only
shows there.

Kinds are weighted uniformly, so each kind is the gapped term in about
a tenth of scripts. The manifest line records which kind is gapped:
  seed<TAB>kind<TAB>subkind<TAB>reuse<TAB>ngaps

The same seed gives the same script bytes on every run, with any
number of worker processes.

Usage:
  gen_gapped.py (--seed N [--seed N ...] [--seed-range FIRST COUNT]
                 [--seed-file FILE])
                --out DIR [--workers K]
writes DIR/m-<seed>.smt2 for each seed.
"""
import argparse
import random
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

# ---- s-expression helpers (shared with gen_reuse.py) ------------------


def _kids(s):
    """direct s-expression children (symbols and nested groups)."""
    body = s.strip()[1:-1].split(None, 1)
    body = body[1] if len(body) > 1 else ""
    i, n, kids = 0, len(body), []
    while i < n:
        while i < n and body[i].isspace():
            i += 1
        if i >= n:
            break
        if body[i] == "(":
            start = i
            depth = 0
            while i < n:
                if body[i] == "(":
                    depth += 1
                elif body[i] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                i += 1
            kids.append(body[start:i + 1].strip())
            i += 1
        else:
            j = i
            while j < n and not body[j].isspace():
                j += 1
            kids.append(body[i:j])
            i = j
    return kids


def _depth(t):
    s = t.strip()
    if not s.startswith("("):
        return 0
    kids = _kids(s)
    return 1 + max([_depth(k) for k in kids] or [0])


def _sort(t, bconsts, fnret):
    s = t.strip()
    if not s.startswith("("):
        return ("Bool" if (s in bconsts
                           or s in ("true", "false")) else "U")
    op = s[1:].split(None, 1)[0] if len(s) > 1 else ""
    if op in fnret:
        return fnret[op]
    if op in {"not", "and", "or", "=>", "distinct", "=", "ite", "let"}:
        return "Bool" if op in ("not", "and", "or", "=>", "ite",
                                "distinct") or op == "=" else "U"
    return "U"


# ---- declarations ------------------------------------------------------

CONSTS = [f"c{i}" for i in range(5)]
REUSE = ["popandpush", "push", "append"]
KINDS = ["ite_u", "ite_b", "eq", "distinct", "app_u", "boolfun",
         "define", "let", "app_bool"]


def _u_term(r, d):
    """U term with full nesting depth <= d (constants + U-only apps)."""
    if d <= 0:
        return r.choice(CONSTS)
    c1, c2 = r.sample(CONSTS, 2)
    return r.choice([f"(h {c1})", f"(r {c1} {c2})",
                     f"(h (r {c1} {c2}))", f"(r (h {c1}) {c2})"])


def _b_term(r, d, has_q, bconsts):
    """Bool term with full nesting depth <= d."""
    if d <= 0:
        return r.choice(bconsts)
    c1, c2 = r.sample(CONSTS, 2)
    b = r.choice(bconsts)
    opts = [f"(not (p {c1}))", f"(and (p {c1}) {b})",
            f"(or {b} (p {c2}))", f"(=> {b} (p {c2}))",
            f"(= {c1} {c2})", f"(distinct {c1} {c2})", f"(p {c1})"]
    if has_q:
        opts.append(f"(q {b} {c1})")
    return r.choice(opts)


def _cond(r, bconsts, has_q):
    """an ite condition: Bool constant, equality, Boolean application,
    or compound (uniform)."""
    sub = r.choice(["bconst", "eq", "bapp", "compound"])
    c1, c2 = r.sample(CONSTS, 2)
    b = r.choice(bconsts)
    if sub == "bconst":
        return b, sub
    if sub == "eq":
        return r.choice([f"(= {c1} {c2})", f"(= (h {c1}) {c2})"]), "eq"
    if sub == "bapp":
        t = f"(p {c1})" if not has_q or r.random() < 0.5 else f"(q {b} {c1})"
        return t, "bapp"
    return r.choice([f"(not (p {c1}))", f"(and (p {c1}) {b})",
                     f"(or {b} (p {c2}))", f"(=> {b} (p {c2}))"]), "compound"


def generate(seed):
    r = random.Random(seed)
    n_bools = r.randint(2, 3)
    bconsts = [f"b{i}" for i in range(n_bools)]
    has_q = r.random() < 0.7
    kind = r.choice(KINDS)
    reuse = r.choice(REUSE)
    ngaps = r.choice([1, 1, 2])
    b = r.choice(bconsts)
    c1, c2, c3, c4 = r.sample(CONSTS, 4)

    fns = [("f", "(Bool)", "U"), ("g", "(U Bool)", "U"),
           ("p", "(U)", "Bool"), ("h", "(U)", "U"), ("r", "(U U)", "U")]
    if has_q:
        fns.append(("q", "(Bool U)", "Bool"))

    # ---- the gapped term per kind -------------------------------------
    subkind = None
    intro = []     # assertions inside the introduction scope
    final = []     # assertions of the re-use (last) check
    defines = []   # define-fun lines; also used in several scopes
    if kind == "ite_u":
        subkind = "nested" if r.random() < 0.3 else "flat"
        cnd, csub = _cond(r, bconsts, has_q)
        br1 = r.choice([c1, _u_term(r, 1)])
        br2 = r.choice([c2, _u_term(r, 1)])
        if subkind == "nested":
            cnd2, _ = _cond(r, bconsts, has_q)
            t = f"(ite {cnd} (ite {cnd2} {br1} {br2}) {br2 if br2 != br1 else c4})"
            final = [f"(assert {cnd})", f"(assert {cnd2})",
                     f"(assert (distinct {t} {br1}))"]
        else:
            t = f"(ite {cnd} {br1} {br2})"
            final = [f"(assert {cnd})", f"(assert (distinct {t} {br1}))"]
        x = r.choice([c for c in CONSTS if c not in (br1, br2)])
        intro = [f"(assert (= {t} {x}))"]
        subkind = f"{csub}" if subkind == "flat" else f"nested-{csub}"
    elif kind == "ite_b":
        subkind = "nested" if r.random() < 0.3 else "flat"
        cnd, csub = _cond(r, bconsts, has_q)
        br1 = r.choice(bconsts + [f"(p {c1})"] +
                       ([f"(q {b} {c2})"] if has_q else []))
        br2 = r.choice([x for x in bconsts + [f"(p {c2})", f"(not (p {c1}))"]
                        if x != br1])
        if subkind == "nested":
            cnd2, _ = _cond(r, bconsts, has_q)
            t = f"(ite {cnd} (ite {cnd2} {br1} {br2}) {br2})"
            final = [f"(assert {cnd})", f"(assert {cnd2})",
                     f"(assert (distinct {t} {br1}))"]
        else:
            t = f"(ite {cnd} {br1} {br2})"
            final = [f"(assert {cnd})", f"(assert (distinct {t} {br1}))"]
        intro = [f"(assert (or {t} {b}))"]
        subkind = f"{csub}" if subkind == "flat" else f"nested-{csub}"
    elif kind == "eq":
        subkind = r.choice(["uu", "bb", "app"])
        if subkind == "uu":
            s1, s2 = f"(h {c1})", c2
        elif subkind == "bb":
            s1, s2 = (b, r.choice(bconsts)) if r.random() < 0.5 \
                else (f"(p {c1})", b)
        else:
            s1, s2 = f"(h {c1})", f"(r {c2} {c3})"
        t = f"(= {s1} {s2})"
        if subkind == "bb":
            final = [f"(assert {t})",
                     f"(assert (distinct (f {s1}) (f {s2})))"]
        elif subkind == "uu":
            z = c4
            final = [f"(assert {t})",
                     f"(assert (distinct (r (h {c1}) {z}) (r {c2} {z})))"]
        else:
            final = [f"(assert {t})",
                     f"(assert (distinct (p (h {c1})) (p (r {c2} {c3}))))"]
        intro = [f"(assert {t})"]
    elif kind == "distinct":
        subkind = str(n := r.choice([2, 3, 4]))
        pool = [c1, c2, c3, c4, f"(h {c1})", f"(r {c2} {c3})"]
        args = r.sample(pool, n)
        t = f"(distinct {' '.join(args)})"
        a, bb = r.sample(range(n), 2)
        final = [f"(assert {t})", f"(assert (= {args[a]} {args[bb]}))"]
        intro = [f"(assert {t})"]
    elif kind == "app_u":
        subkind = r.choice(["h1", "r2", "nested"])
        if subkind == "h1":
            t, src, rep = f"(h {c1})", c1, c2
        elif subkind == "r2":
            t, src, rep = f"(r {c1} {c2})", c1, c3
        else:
            subkind = r.choice(["hnested", "rnested"])
            if subkind == "hnested":
                t, src, rep = f"(h (r {c1} {c2}))", c1, c3
            else:
                t, src, rep = f"(r (h {c1}) {c2})", c1, c3
        t2 = t.replace(src, rep)
        x = r.choice([c for c in CONSTS if c != rep])
        intro = [f"(assert (= {t} {x}))"]
        final = [f"(assert (= {src} {rep}))", f"(assert (distinct {t} {t2}))"]
    elif kind == "boolfun":
        subkind = r.choice(["atom", "connective", "argument"])
        qapp = has_q and r.random() < 0.5
        core = f"(q {b} {c1})" if qapp else f"(p {c1})"
        core2 = f"(q {b} {c2})" if qapp else f"(p {c2})"
        if subkind == "atom":
            intro = [f"(assert {core})"]
            final = [f"(assert {core})", f"(assert (not {core2}))",
                     f"(assert (= {c1} {c2}))"]
        elif subkind == "connective":
            intro = [f"(assert (or {core} {b}))"]
            final = [f"(assert (or {core} {b}))", f"(assert (not {b}))",
                     f"(assert (not {core2}))", f"(assert (= {c1} {c2}))"]
        else:
            x, y = c3, c4
            intro = [f"(assert (= (f {core}) {x}))"]
            final = [f"(assert (= (f {core}) {x}))",
                     f"(assert (= (f {core2}) {y}))",
                     f"(assert (= {c1} {c2}))", f"(assert (distinct {x} {y}))"]
    elif kind == "define":
        subkind = r.choice(["define_b", "define_u"])
        if subkind == "define_b":
            body = r.choice([f"(and {b} (p {c1}))", f"(= {c1} {c2})",
                             f"(q {b} {c1})" if has_q else f"(p {c1})"])
            defines.append(f"(define-fun |db| () Bool {body})")
            intro = ["(assert |db|)"]
            if body.startswith("(and"):
                final = ["(assert |db|)", f"(assert (not {b}))"]
            elif body.startswith("(= "):
                final = ["(assert |db|)", f"(assert (distinct {c1} {c2}))"]
            else:
                final = ["(assert |db|)", f"(assert (not {body}))"]
        else:
            body = r.choice([f"(h {c1})", f"(r {c1} {c2})", c1])
            defines.append(f"(define-fun |du| () U {body})")
            x = r.choice([c for c in CONSTS if c != c3 and c != c4])
            intro = [f"(assert (= |du| {x}))"]
            final = [f"(assert (= |du| {c3}))", f"(assert (= |du| {c4}))",
                     f"(assert (distinct {c3} {c4}))"]
    elif kind == "let":
        subkind = r.choice(["let_u", "let_b"])
        if subkind == "let_u":
            body = r.choice([f"(h |lx|)", f"(r |lx| {c2})"])
            t = f"(let ((|lx| {c1})) {body})"
            x = r.choice([c for c in CONSTS if c != c3 and c != c4])
            intro = [f"(assert (= {t} {x}))"]
            final = [f"(assert (= {t} {c3}))", f"(assert (= {t} {c4}))",
                     f"(assert (distinct {c3} {c4}))"]
        else:
            body = f"(p |lx|)" if not has_q or r.random() < 0.5 \
                else f"(q {b} |lx|)"
            t = f"(let ((|lx| {c1})) {body})"
            t2 = t.replace(f"{c1}", f"{c2}", 1)
            intro = [f"(assert {t})"]
            final = [f"(assert {t})", f"(assert (not {t2}))",
                     f"(assert (= {c1} {c2}))"]
    else:  # app_bool: application with a Boolean argument (known kind)
        subkind = r.choice(["f1", "g2", "fp"] + (["gq"] if has_q else []))
        if subkind == "f1":
            t = f"(f {b})"
            x = r.choice(CONSTS)
            intro = [f"(assert (= {t} {x}))"]
            b2 = r.choice([y for y in bconsts if y != b])
            final = [f"(assert {b})", f"(assert {b2})",
                     f"(assert (distinct (f {b}) (f {b2})))"]
        elif subkind == "g2":
            t = f"(g {c1} {b})"
            x = r.choice(CONSTS)
            intro = [f"(assert (= {t} {x}))"]
            b2 = r.choice([x for x in bconsts if x != b])
            final = [f"(assert {b})", f"(assert {b2})",
                     f"(assert (distinct (g {c1} {b}) (g {c1} {b2})))"]
        elif subkind == "fp":
            t = f"(f (p {c1}))"
            x = r.choice(CONSTS)
            intro = [f"(assert (= {t} {x}))"]
            final = [f"(assert (p {c1}))", f"(assert (p {c2}))",
                     f"(assert (distinct (f (p {c1})) (f (p {c2}))))"]
        else:
            t = f"(g {c1} (q {b} {c2}))"
            x = r.choice(CONSTS)
            intro = [f"(assert (= {t} {x}))"]
            final = [f"(assert (q {b} {c2}))", f"(assert (q {b} {c3}))",
                     f"(assert (distinct (g {c1} (q {b} {c2})) (g {c1} (q {b} {c3}))))"]

    # ---- pool (shared with gen_reuse.py) for the surrounding assertions --
    # pooled assertion terms that never contain the gapped term
    def pooled():
        return r.choice([
            f"(= (h {r.choice(CONSTS)}) {r.choice(CONSTS)})",
            f"(p {r.choice(CONSTS)})",
            f"(distinct {r.sample(CONSTS, 2)[0]} {r.sample(CONSTS, 2)[1]})",
            f"(= {r.choice(CONSTS)} {r.choice(CONSTS)})",
        ])

    standing = [pooled() for _ in range(r.randint(0, 2))]
    extra_check = r.random() < 0.4
    gap_extra = [pooled() for _ in range(r.choice([0, 0, 1]))]

    decls = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    for c in CONSTS:
        decls.append(f"(declare-fun {c} () U)")
    for bb in bconsts:
        decls.append(f"(declare-fun {bb} () Bool)")
    for name, args, ret in fns:
        decls.append(f"(declare-fun {name} {args} {ret})")

    body = []
    for a in standing:
        body.append(f"(assert {a})")
    if extra_check:
        body.append(f"(assert {pooled()})")
        body.append("(check-sat)")
    # introduction scope
    body.append("(push 1)")
    for a in intro:
        body.append(a)
    if r.random() < 0.5:
        body.append(f"(assert {pooled()})")
    body.append("(check-sat)")
    body.append("(pop 1)")
    # gap checks (query does not contain the gapped term)
    if reuse == "popandpush":
        for i in range(ngaps):
            body.append("(push 1)")
            body.append("(assert true)")
            for a in (gap_extra if i == 0 else []):
                body.append(f"(assert {a})")
            body.append("(check-sat)")
            body.append("(pop 1)")
        body.append("(push 1)")
    elif reuse == "push":
        body.append("(push 1)")
        for i in range(ngaps):
            body.append("(assert true)")
            for a in (gap_extra if i == 0 else []):
                body.append(f"(assert {a})")
            body.append("(check-sat)")
    # final check
    for a in final:
        body.append(a)
    if r.random() < 0.3:
        body.append(f"(assert {pooled()})")
    body.append("(check-sat)")
    if reuse in ("popandpush", "push"):
        body.append("(pop 1)")

    script = "\n".join(decls + defines + body) + "\n"
    manifest = f"{seed}\t{kind}\t{subkind}\t{reuse}\t{ngaps}"
    stats = dict(seed=seed, kind=kind, subkind=subkind, reuse=reuse,
                 ngaps=ngaps, n_cmds=len(decls) + len(defines) + len(body),
                 n_checks=1 + int(extra_check) + ngaps + 1,
                 n_scopes=2 if reuse != "append" else 1 + (1 if reuse == "popandpush" else 0),
                 defines=len(defines))
    return script, manifest, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, action="append", default=[],
                        help="a seed; repeatable")
    parser.add_argument("--seed-range", nargs=2, type=int,
                        metavar=("FIRST", "COUNT"),
                        help="seeds FIRST .. FIRST+COUNT-1")
    parser.add_argument("--out", required=True,
                        help="output directory; writes m-<seed>.smt2")
    parser.add_argument("--workers", type=int, default=1,
                        help="concurrent writers; output is keyed by seed, "
                             "so any count gives the same bytes")
    parser.add_argument("--seed-file",
                        help="file with one seed per line; may be combined "
                             "with the other seed options")
    args = parser.parse_args()
    seeds = list(args.seed)
    if args.seed_range:
        seeds.extend(range(args.seed_range[0], args.seed_range[0]
                           + args.seed_range[1]))
    if args.seed_file:
        seeds.extend(int(line) for line in open(args.seed_file)
                     if line.strip())
    if not seeds:
        parser.error("give at least one --seed, --seed-range, or --seed-file")
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    def write_one(seed):
        script, _manifest, _stats = generate(seed)
        (out / f"m-{seed}.smt2").write_text(script)

    seeds = sorted(set(seeds))
    with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
        list(pool.map(write_one, seeds))
    print(f"{len(seeds)} scripts in {out}")


if __name__ == "__main__":
    main()
