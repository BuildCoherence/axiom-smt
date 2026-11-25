#!/usr/bin/env python3
"""Seeded QF_UF incremental scripts that deliberately re-use Boolean
terms as function arguments across checks and scopes.

One uninterpreted sort U; five U constants; 2-3 Bool constants; mixed
functions f: Bool->U, g: U Bool->U, p: U->Bool, h: U->U (plus an optional
extra). Terms to depth 3. A pool of terms lives across the whole script;
with probability ~0.5 a new assertion re-uses a pooled term in one of the
deliberate roles:
  P1 bool atom asserted earlier -> argument of f/g
  P2 U argument term earlier    -> asserted atom (the reverse)
  P3 term born in a scope       -> reused after pop
  P4 same compound Bool term    -> argument in several checks
Checks are biased unsat-by-congruence (equality of the arguments plus
the applications' results distinct) so a wrong sat only shows on an
unsatisfiable check. Balanced push/pop, never below zero. define-fun of
nullary Boolean names (corpus style). 10-40 commands, 2-6 checks.

The same seed gives the same script bytes on every run, with any number
of worker processes.

Usage:
  gen_reuse.py (--seed N [--seed N ...] [--seed-range FIRST COUNT]
                [--seed-file FILE])
               --out DIR [--workers K]
writes DIR/gen-<seed>.smt2 for each seed.
"""
import argparse
import random
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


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


BOOL_OPS = {"not", "and", "or", "=>", "distinct", "="}


def _sort(t, bconsts, fnret):
    s = t.strip()
    if not s.startswith("("):
        return ("Bool" if (s in bconsts
                           or s in ("true", "false")) else "U")
    op = s[1:].split(None, 1)[0] if len(s) > 1 else ""
    if op in fnret:
        return fnret[op]
    if op in BOOL_OPS:
        return "Bool"
    return "U"


def _bool_subs(t, bconsts, fnret):
    """all Boolean subterms of t, t included (by declared sort)."""
    out = []
    stack = [t]
    while stack:
        x = stack.pop()
        if _sort(x, bconsts, fnret) == "Bool":
            out.append(x)
            s = x.strip()
            if s.startswith("("):
                stack.extend(_kids(s))
    return out


def _u_subs(t, consts, urets):
    """U subterms: consts, and applications of U-returning functions."""
    out = []
    s = t.strip()
    if s in consts:
        return [s]
    if s.startswith("("):
        op = s[1:].split(None, 1)[0] if len(s) > 1 else ""
        if op in urets:
            out.append(s)
        for k in _kids(s):
            out.extend(_u_subs(k, consts, urets))
    return out


def generate(seed):
    r = random.Random(seed)
    n_checks = r.randint(2, 6)
    n_bools = r.randint(2, 3)
    n_scopes = r.choice([0, 0, 0, 1, 1])
    n_scopes = min(n_scopes, max(0, n_checks - 1))
    n_defines = r.randint(0, 2)
    n_cmds = r.randint(14, 40)

    consts = [f"c{i}" for i in range(5)]
    bconsts = [f"b{i}" for i in range(n_bools)]
    fns = [("f", ["Bool"], "U"), ("g", ["U", "Bool"], "U"),
           ("p", ["U"], "Bool"), ("h", ["U"], "U")]
    fns += r.choice([[], [("q", ["Bool", "U"], "Bool")],
                     [("r", ["U", "U"], "U")]])
    urets = {name for name, _, ret in fns if ret == "U"}
    fnret = {name: ret for name, _, ret in fns}

    fnmap = {name: args for name, args, _ in fns}

    u_names = [name for name, _, ret in fns if ret == "U"]
    has_q = ("q", ["Bool", "U"], "Bool") in fns

    def u_term(d):
        """U term with full nesting depth <= d."""
        if d <= 0:
            return r.choice(consts)
        op = r.choice(u_names)
        parts = [bterm(d - 1) if a == "Bool" else u_term(d - 1)
                 for a in fnmap[op]]
        return f"({op} {' '.join(parts)})"

    def bterm(d):
        """Bool term with full nesting depth <= d."""
        if d <= 0:
            return r.choice(bconsts)
        ops = ["not", "and", "or", "=>", "=", "distinct", "p"]
        if has_q:
            ops.append("q")
        op = r.choice(ops)
        if op == "not":
            return f"(not {bterm(d - 1)})"
        if op in ("and", "or"):
            return f"({op} {bterm(d - 1)} {bterm(d - 1)})"
        if op == "=>":
            return f"(=> {bterm(d - 1)} {bterm(d - 1)})"
        if op == "=":
            return f"(= {u_term(d - 1)} {u_term(d - 1)})"
        if op == "q":
            return f"(q {bterm(d - 1)} {u_term(d - 1)})"
        if op == "distinct":
            a, b = r.sample(consts, 2)
            return f"(distinct {a} {b})"
        return f"(p {u_term(d - 1)})"

    # ---- pool ----------------------------------------------------------
    # entry: dict(term, depth, roles, born_depth, check, scope_id, as_arg)
    pool = []
    scope_closed = set()  # scope_ids popped so far
    scope_id = 0

    def pool_add(t, roles, born_depth, check, sid):
        pool.append(dict(term=t, depth=_depth(t), roles=set(roles),
                         born_depth=born_depth, check=check,
                         scope_id=sid, as_arg=[]))

    def pool_mark(t, depth, check, sid):
        for bt in _bool_subs(t, bconsts, fnret):
            s = bt.strip()
            op = (s[1:].split(None, 1)[0] if s.startswith("(")
                  and len(s) > 1 else "")
            role = ("compound" if op in
                    ("not", "and", "or", "=>", "distinct") else "atom")
            pool_add(bt, [role, "bterm"], depth, check, sid)
        for ut in _u_subs(t, consts, urets):
            pool_add(ut, ["uarg"], depth, check, sid)

    def mark_arg(e, check):
        e["roles"].add("arg")
        e["as_arg"].append(check)

    def reuse_term(ch, depth, sid):
        """a pooled term re-used (returns the new assertion term, pattern)."""
        cands = [e for e in pool if e["check"] < ch]
        if not cands:
            return bterm(r.randint(0, 3)), None
        pats = []
        p1 = [e for e in cands if "atom" in e["roles"] and e["depth"] <= 1]
        p2 = [e for e in cands if "uarg" in e["roles"] and e["depth"] <= 1]
        p3 = [e for e in cands if e["born_depth"] >= 1
              and e["scope_id"] in scope_closed and e["depth"] <= 1]
        p4 = [e for e in cands if "compound" in e["roles"]
              and len(e["as_arg"]) >= 1 and e["depth"] <= 1]
        if p1:
            pats.append(("P1", p1))
        if p2:
            pats.append(("P2", p2))
        if p3:
            pats.append(("P3", p3))
        if p4:
            pats.append(("P4", p4))
        if not pats:
            return bterm(r.randint(0, 3)), None
        name, members = r.choice(pats)
        e = r.choice(members)
        t = e["term"]
        mark_arg(e, ch)
        c = r.choice(consts)
        if name == "P1":
            if r.random() < 0.5:
                return f"(= (f {t}) (h {c}))", name
            return f"(= (g {c} {t}) {u_term(r.randint(0, 2))})", name
        if name == "P2":
            if r.random() < 0.5:
                return f"(p {t})", name
            return f"(= {t} (h {c}))", name
        if name == "P3":
            is_bool = _sort(t, bconsts, fnret) == "Bool"
            if is_bool:
                return (f"(not {t})" if r.random() < 0.5
                        else f"(= (f {t}) (h {c}))"), name
            return (f"(p {t})" if r.random() < 0.5
                    else f"(= {t} (h {c}))"), name
        # P4: compound Bool as argument again, in another check
        if r.random() < 0.5:
            return f"(= (f {t}) (h {c}))", name
        return f"(= (g {c} {t}) (f {t}))", name

    def congruence_pair(ch, depth, sid):
        """unsat by congruence; prefers two pooled atoms (also argument
        reuse in several checks). Returns the two assert terms."""
        atoms = [e for e in pool if "atom" in e["roles"]
                 and e["check"] < ch and e["depth"] <= 1]
        atoms = [e for e in atoms if e["term"].strip() not in
                 ("true", "false")]
        if len(atoms) >= 2 and r.random() < 0.6:
            a, b = r.sample(atoms, 2)
            ta, tb = a["term"], b["term"]
            mark_arg(a, ch); mark_arg(b, ch)
            return [f"(= {ta} {tb})",
                    f"(distinct (f {ta}) (f {tb}))"]
        u1, u2 = r.sample(consts, 2)
        return [f"(= {u1} {u2})",
                f"(distinct (p {u1}) (p {u2}))"]

    def assert_term(ch, depth, sid):
        """choose the assertion term: with p~0.5 a pooled-term reuse
        (P1/P2/P3/P4), else fresh; full nesting depth capped at 3."""
        for _ in range(6):
            if pool and r.random() < 0.5:
                t, nm = reuse_term(ch, depth, sid)
            else:
                t, nm = bterm(r.randint(0, 3)), None
            if _depth(t) <= 3:
                return t, nm
        return bterm(1), None
    # ---- declarations ---------------------------------------------------
    decls = ["(set-logic QF_UF)", "(declare-sort U 0)"]
    for c in consts:
        decls.append(f"(declare-fun {c} () U)")
    for b in bconsts:
        decls.append(f"(declare-fun {b} () Bool)")
    for name, args, ret in fns:
        decls.append(f"(declare-fun {name} ({' '.join(args)}) {ret})")

    define_bodies = {}
    for i in range(n_defines):
        body = bterm(r.randint(1, 2))
        for _ in range(6):
            if _depth(body) <= 3:
                break
            body = bterm(r.randint(1, 2))
        define_bodies[f"|d{i}|"] = body
    deflines = [f"(define-fun {nm} () Bool {body})"
                for nm, body in define_bodies.items()]

    # ---- per-check blocks ------------------------------------------------
    wrap = set()
    if n_scopes:
        wrap = {1}
        wrap.update(r.sample(range(2, n_checks + 1), n_scopes - 1))

    total_a = n_cmds - len(decls) - len(deflines) - n_checks - 2 * n_scopes
    per = [1] * n_checks
    for _ in range(max(0, total_a - n_checks)):
        per[r.randrange(n_checks)] += 1

    unsat_at = 0
    if r.random() < 0.9:
        unsat_at = r.randint(max(2, n_checks - 2), n_checks)

    body = []
    reuse_log = []
    for ch in range(1, n_checks + 1):
        depth = 1 if ch in wrap else 0
        sid = 0
        if ch in wrap:
            scope_id += 1
            sid = scope_id
            body.append("(push 1)")
        if ch == unsat_at:
            for t in congruence_pair(ch, depth, sid):
                body.append(f"(assert {t})")
                pool_mark(t, depth, ch, sid)
            if per[ch - 1] > 0 and r.random() < 0.5:
                t, nm = assert_term(ch, depth, sid)
                body.append(f"(assert {t})")
                pool_mark(t, depth, ch, sid)
                reuse_log.append((ch, nm, t))
        else:
            for _ in range(per[ch - 1]):
                t, nm = assert_term(ch, depth, sid)
                body.append(f"(assert {t})")
                pool_mark(t, depth, ch, sid)
                reuse_log.append((ch, nm, t))
        # corpus style: assert a nullary Boolean definition in check 1
        if ch == 1 and define_bodies and r.random() < 0.8:
            nm = r.choice(list(define_bodies))
            body.append(f"(assert {nm})")
            pool_mark(define_bodies[nm], depth, ch, sid)
        body.append("(check-sat)")
        if ch in wrap:
            body.append("(pop 1)")
            scope_closed.add(sid)

    script = "\n".join(decls + deflines + body) + "\n"
    stats = dict(seed=seed,
                 n_cmds=len(decls) + len(deflines) + len(body),
                 n_checks=n_checks, n_scopes=n_scopes,
                 unsat_checks=[unsat_at] if unsat_at else [],
                 n_reuses=len(reuse_log), defines=len(deflines),
                 reuses=reuse_log)
    return script, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, action="append", default=[],
                        help="a seed; repeatable")
    parser.add_argument("--seed-range", nargs=2, type=int,
                        metavar=("FIRST", "COUNT"),
                        help="seeds FIRST .. FIRST+COUNT-1")
    parser.add_argument("--out", required=True,
                        help="output directory; writes gen-<seed>.smt2")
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
        script, _stats = generate(seed)
        (out / f"gen-{seed}.smt2").write_text(script)

    seeds = sorted(set(seeds))
    with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
        list(pool.map(write_one, seeds))
    print(f"{len(seeds)} scripts in {out}")


if __name__ == "__main__":
    main()
