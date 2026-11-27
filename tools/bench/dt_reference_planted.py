"""The planted-alteration check of the datatype reference tool: altered models must be refused
by the oracle and called unsat or different by the solvers."""

import re
from concurrent.futures import ThreadPoolExecutor

from dt_reference_common import (CVC5_FLAGS, SOLVER_WORKERS, TABLE, Z3_FLAGS, _load_models,
                                 _run_one, _with_logic)
from dt_reference_oracle import (_asserts_from_body, _mk_ctx, _oracle_eval_assert,
                                 _oracle_parse_term, _table_lookup)
from dt_reference_problems import _dt_sorts_map, build_groups, group_smt2, problems_for


def _alt_json(v, dtm):
    """One single-node alteration of a constant's value, or None if the value
    has no alternative of its sort."""
    if "ctor" not in v:
        if "uninterp" in v:
            d = dict(v)
            d["uninterp"] = {"ordinal": v["uninterp"]["ordinal"] + 1}
            return d
        return None
    sort = v.get("sort")
    ctors = dtm.get(sort, [])
    cur = v["ctor"]
    cur_arity = len(v.get("fields", []))
    for i, (cn, f) in enumerate(ctors):
        if i != cur and len(f) == cur_arity:
            d = dict(v)
            d["ctor"] = i
            return d
    for fi, fld in enumerate(v.get("fields", [])):
        if "ctor" in fld and not fld.get("fields"):
            fs = fld.get("sort")
            for j, (cn, f) in enumerate(dtm.get(fs, [])):
                if not f and j != fld["ctor"]:
                    d = dict(v)
                    fields = [dict(x) for x in v.get("fields", [])]
                    fields[fi] = {"ctor": j, "fields": [], "sort": fs}
                    d["fields"] = fields
                    return d
    return None


def _value_to_smt2_named(v, dtm, u_names):
    if "bool" in v:
        return "true" if v["bool"] else "false"
    if "uninterp" in v:
        o = v["uninterp"]["ordinal"]
        return u_names.get(o, "uninterp_%d" % o)
    ctors = dtm.get(v.get("sort"), [])
    cn, f = ctors[v["ctor"]]
    if not f:
        return cn
    args = " ".join(_value_to_smt2_named(x, dtm, u_names) for x in v.get("fields", []))
    return "(%s %s)" % (cn, args)


def _value_tuple_to_smt2(v, dtm, u_names):
    if v[0] == "bool":
        return "true" if v[1] else "false"
    if v[0] == "uninterp":
        return u_names.get(v[1], "uninterp_%d" % v[1])
    if v[0] == "tree":
        _, sort, ctor, fields = v
        cn, f = dtm[sort][ctor]
        if not f:
            return cn
        args = " ".join(_value_tuple_to_smt2(x, dtm, u_names) for x in fields)
        return "(%s %s)" % (cn, args)
    raise ValueError("bad value")


def _app_terms(body, pattern):
    """(head arg) occurrences whose head matches pattern: (head, arg_text)."""
    out = []
    for m in re.finditer(pattern, body):
        p = m.start()
        k, depth = p, 0
        while k < len(body):
            if body[k] == "(":
                depth += 1
            elif body[k] == ")":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        inner = body[p + 1:k]
        parts = inner.split(None, 1)
        out.append((parts[0], parts[1].strip() if len(parts) > 1 else ""))
    return out


def planted(cvc5, z3):
    """Alter each sat row's converted model by one node, evaluate the altered
    model on the original assertions, and, whenever the oracle still accepts
    it, ask BOTH solvers whether the altered model still satisfies the
    original: the model's constant equations, its function-table values at
    the body's function arguments, and its selector values at the body's
    selector arguments are all asserted. Every still-accepted alteration is
    asked; the reject rows are named."""
    groups = {g.index: g for g in build_groups()}
    if not TABLE.exists():
        print("no table")
        return 1
    text = TABLE.read_text().splitlines()
    n_alt = n_veto = n_acc = 0
    jobs = []
    docs = _load_models()
    for line in text:
        parts = line.split()
        if len(parts) != 3 or parts[1] not in ("QF_DT", "QF_UFDT"):
            continue
        row, logic, verdict = parts
        if verdict != "sat":
            continue
        g = groups.get(int(row.split("-")[0]))
        if g is None:
            continue
        body = None
        for r, l, b, e in problems_for(g, g.index):
            if r == row:
                body = b
                break
        if not body:
            continue
        asserts = _asserts_from_body(body)
        dtm = _dt_sorts_map(g)
        prefix = _with_logic(group_smt2(g), logic)
        const_sorts = {n: s for n, s in g.constants}
        for solver in ("cvc5", "z3"):
            doc = docs.get((row, solver))
            if doc is None:
                continue
            model = dict(doc["constants"])
            uninterp = dict(doc.get("uninterp", {}))
            ftables = doc.get("function_tables", {})
            stables = doc.get("selector_tables", {})
            const_names = sorted(model.keys())
            alt_model = None
            for cn in const_names:
                av = _alt_json(model[cn], dtm)
                if av is not None:
                    alt_model = dict(model)
                    alt_model[cn] = av
                    break
            if alt_model is None:
                continue
            ctx = _mk_ctx(alt_model, dtm, uninterp, ftables, stables)
            ok = True
            for a in asserts:
                res, det = _oracle_eval_assert(a, ctx)
                if not res:
                    ok = False
                    break
            n_alt += 1
            if not ok:
                n_veto += 1
                continue
            n_acc += 1
            sat_text, reason = _reask_text(g, body, prefix, dtm, const_sorts,
                                            alt_model, doc, uninterp,
                                            ftables, stables)
            if sat_text is None:
                print("not decided (under-specified) %s %s: %s" % (solver, row, reason))
                continue
            jobs.append((row, solver, sat_text))
    n_conf = n_rej = n_und = 0
    with ThreadPoolExecutor(max_workers=SOLVER_WORKERS) as pool:
        futs = {pool.submit(_ask_solver, s, f, t): (row, doc, slabel)
                for row, doc, t in jobs
                for slabel, s, f in (("cvc5", cvc5, CVC5_FLAGS),
                                    ("z3", z3, Z3_FLAGS))}
        results = {}
        for fut, (row, doc, slabel) in futs.items():
            results.setdefault((row, doc), {})[slabel] = fut.result()
    for (row, doc), sols in sorted(results.items()):
        cv = sols.get("cvc5")
        zv = sols.get("z3")
        if cv == "sat" and zv == "sat":
            n_conf += 1
        elif cv == "unsat" or zv == "unsat":
            n_rej += 1
            print("a solver rejects %s (%s model): cvc5 %s, z3 %s"
                  % (row, doc, cv, zv))
        else:
            n_und += 1
            print("not decided %s (%s model): cvc5 %s, z3 %s"
                  % (row, doc, cv, zv))
    print("alterations %d, vetoed %d, still accepted %d" % (n_alt, n_veto, n_acc))
    print("asked of both %d: confirmed %d, a solver rejects %d, not decided %d"
          % (len(results), n_conf, n_rej, n_und))
    return 0


def _ask_solver(solver, flags, text):
    return _run_one(solver, flags, text)


def _reask_text(g, body, prefix, dtm, const_sorts, alt_model, doc, uninterp,
                ftables, stables):
    """The well-formed re-ask: the altered model pinned by equations, the
    original assertions, check-sat. (text, None) or (None, reason)."""
    def _u_sort(name0):
        if "!" in name0:
            return name0.split("!", 1)[0]
        if name0.startswith("@") and "_" in name0:
            return name0[1:].split("_", 1)[0]
        return None

    def _ord(v):
        if "uninterp" in v:
            yield v["uninterp"]["ordinal"]
        elif "ctor" in v:
            for f in v.get("fields", []):
                yield from _ord(f)

    u_names = {}
    for name0, o in uninterp.items():
        u_names[o] = "uninterp_%d" % o
    for cv in alt_model.values():
        for o in _ord(cv):
            u_names.setdefault(o, "uninterp_%d" % o)
    decls = []
    eqs = []
    for cn, cv in alt_model.items():
        if "uninterp" in cv:
            o = cv["uninterp"]["ordinal"]
            if u_names[o] not in [d[0] for d in decls]:
                sort = None
                for name0, oo in uninterp.items():
                    if oo == o:
                        sort = _u_sort(name0)
                        break
                if sort is None:
                    sort = const_sorts.get(cn, "Bool")
                decls.append((u_names[o], sort))
        eqs.append("(assert (= %s %s))"
                   % (cn, _value_to_smt2_named(cv, dtm, u_names)))
    ctx = _mk_ctx(alt_model, dtm, dict(uninterp), ftables, stables)
    for head, argtext in _app_terms(body, r"\(uf\d+ "):
        table = ftables.get(head)
        if table is None:
            continue
        arg = _oracle_parse_term(argtext, ctx)
        if arg[0] in ("refusal", "bad"):
            return None, "cannot evaluate %s argument" % head
        res = _table_lookup(table, arg, ctx)
        if res[0] in ("refusal", "bad"):
            return None, "no value for %s" % head
        eqs.append("(assert (= (%s %s) %s))"
                   % (head, argtext, _value_tuple_to_smt2(res, dtm, u_names)))
    for head, argtext in _app_terms(body, r"\(f\d+ "):
        arg = _oracle_parse_term(argtext, ctx)
        if arg[0] != "tree":
            continue
        _, sort, ctor, fields = arg
        found = None
        for s2, ctors in dtm.items():
            for j, (cn, f) in enumerate(ctors):
                if s2 == sort and j == ctor:
                    found = f
        if found is None:
            return None, "ctor not found for selector %s" % head
        idx = int(head[1:])
        if idx < len(found):
            res = fields[idx]
        else:
            table = stables.get(head)
            if table is None:
                return None, "selector %s table absent on another constructor" % head
            res = _table_lookup(table, arg, ctx)
            if res[0] in ("refusal", "bad"):
                return None, "no value for selector %s" % head
        eqs.append("(assert (= (%s %s) %s))"
                   % (head, argtext, _value_tuple_to_smt2(res, dtm, u_names)))
    body_lines = body.strip("\n").split("\n")
    decl_lines = [l for l in body_lines if l.startswith("(declare")]
    assert_lines = [l for l in body_lines if not l.startswith("(declare")]
    return prefix + "\n".join("(declare-const %s %s)" % d for d in decls) + \
        "\n" + "\n".join(decl_lines) + "\n" + "\n".join(eqs) + "\n" + \
        "\n".join(assert_lines) + "\n(check-sat)\n", None
