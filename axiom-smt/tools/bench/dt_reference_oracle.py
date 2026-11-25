"""The independent oracle of the datatype reference tool: it evaluates each converted model on
the original assertions, independently of the solvers and of the Rust evaluator."""

import json
import re

from dt_reference_common import TABLE, _load_models
from dt_reference_models import _split_args, _split_eq
from dt_reference_problems import _dt_sorts_map, build_groups, problems_for


def _oracle_uninterp(text, uninterp):
    if text in uninterp:
        return uninterp[text]
    uninterp[text] = len(uninterp)
    return uninterp[text]


def _json_to_value(v, dtm, uninterp):
    if "bool" in v:
        return ("bool", v["bool"])
    if "uninterp" in v:
        return ("uninterp", v["uninterp"]["ordinal"])
    if "ctor" in v:
        fields = [_json_to_value(f, dtm, uninterp) for f in v.get("fields", [])]
        return ("tree", v.get("sort"), v["ctor"], fields)
    return ("bad", "value")


def _mk_ctx(model, dtm, uninterp, ftables, stables, bvars=None):
    return {"model": model, "dtm": dtm, "uninterp": uninterp,
            "ftables": ftables, "stables": stables,
            "bvars": bvars if bvars is not None else {}}


def _table_lookup(table, arg, ctx):
    for row in table.get("rows", []):
        if _values_equal(_json_to_value(row["argument"], ctx["dtm"], ctx["uninterp"]), arg):
            return _json_to_value(row["result"], ctx["dtm"], ctx["uninterp"])
    return _json_to_value(table.get("default"), ctx["dtm"], ctx["uninterp"])


def _match_clause(scrut, patts, body, ctx, depth):
    """One match clause: None when the pattern does not apply, else the
    evaluated body (possibly a refusal or bad value). The pattern is either a
    bare name (a zero-field constructor, or a variable that binds the whole
    scrutinee) or a parenthesized fielded constructor (name v1 ... vn)."""
    if depth > 64:
        return ("refusal", "match depth")
    pat = patts[0]
    bvars = dict(ctx["bvars"])
    if pat.startswith("(") and pat.endswith(")"):
        toks = _split_args(pat[1:-1])
        found = False
        for sort, ctors in ctx["dtm"].items():
            for i, (c, f) in enumerate(ctors):
                if c == toks[0]:
                    found = True
                    if len(toks) - 1 != len(f):
                        return ("refusal", "pattern arity")
                    if scrut[0] != "tree" or scrut[1] != sort or scrut[2] != i:
                        return None
                    for k, name in enumerate(toks[1:]):
                        bvars[name] = scrut[3][k]
                    break
        if not found:
            return ("refusal", "pattern ctor unknown")
    elif re.fullmatch(r"[A-Za-z@][A-Za-z0-9@._\-]*", pat):
        zero = False
        for sort, ctors in ctx["dtm"].items():
            for i, (c, f) in enumerate(ctors):
                if c == pat and not f:
                    zero = True
                    if scrut[0] != "tree" or scrut[1] != sort or scrut[2] != i:
                        return None
                    break
        if not zero:
            bvars[pat] = scrut
    else:
        return ("refusal", "pattern unknown")
    ctx2 = dict(ctx)
    ctx2["bvars"] = bvars
    return _oracle_parse_term(body, ctx2)


def _oracle_eval_bool(text, ctx):
    text = text.strip()
    if text == "true":
        return True
    if text == "false":
        return False
    if text.startswith("(not"):
        inner = text[1:-1].strip()
        if inner.startswith("not"):
            inner = inner[3:].strip()
        b = _oracle_eval_bool(inner, ctx)
        return None if b is None else not b
    if text.startswith("(="):
        a, b = _split_eq(text)
        va = _oracle_parse_term(a, ctx)
        vb = _oracle_parse_term(b, ctx)
        for v in (va, vb):
            if v[0] in ("refusal", "bad"):
                return None
        return _values_equal(va, vb)
    return None


def _oracle_parse_term(text, ctx):
    text = text.strip()
    if text in ("true", "false"):
        return ("bool", text == "true")
    if text.startswith("("):
        inner = text[1:-1]
        parts = inner.split(None, 1)
        head = parts[0]
        rest = parts[1].strip() if len(parts) > 1 else ""
        args = _split_args(rest)
        m = re.fullmatch(r"\(\(_ is (\S+)\) (.*)\)", text)
        if m:
            arg = _oracle_parse_term(m.group(2), ctx)
            if arg[0] in ("refusal", "bad"):
                return arg
            for sort, ctors in ctx["dtm"].items():
                for i, (c, f) in enumerate(ctors):
                    if c == m.group(1):
                        if arg[0] == "tree" and arg[1] == sort and arg[2] == i:
                            return ("bool", True)
                        return ("bool", False)
            return ("refusal", "tester ctor unknown")
        for sort, ctors in ctx["dtm"].items():
            for i, (c, f) in enumerate(ctors):
                if c == head:
                    if len(args) == len(f):
                        fields = [_oracle_parse_term(a, ctx) for a in args]
                        return ("tree", sort, i, fields)
                    return ("bad", "arity")
        if head == "ite" and len(args) == 3:
            cond = _oracle_eval_bool(args[0], ctx)
            if cond is None:
                return ("refusal", "ite cond")
            return _oracle_parse_term(args[1] if cond else args[2], ctx)
        if head == "match":
            if len(args) != 2:
                return ("bad", "match arity")
            scrut = _oracle_parse_term(args[0], ctx)
            if scrut[0] in ("refusal", "bad"):
                return scrut
            if not (args[1].startswith("(") and args[1].endswith(")")):
                return ("bad", "match case list")
            for clause in _split_args(args[1][1:-1]):
                if not (clause.startswith("(") and clause.endswith(")")):
                    return ("bad", "match clause")
                toks = _split_args(clause[1:-1])
                if len(toks) != 2:
                    return ("bad", "match clause")
                pat0 = toks[0]
                if not (
                    (pat0.startswith("(") and pat0.endswith(")"))
                    or re.fullmatch(r"[A-Za-z@][A-Za-z0-9@._\-]*", pat0)
                ):
                    return ("bad", "match clause")
                res = _match_clause(scrut, [pat0], toks[1], ctx, 0)
                if res is not None:
                    return res
            return ("refusal", "no match case")
        if re.fullmatch(r"f\d+", head):
            if len(args) != 1:
                return ("bad", "sel arity")
            arg = _oracle_parse_term(args[0], ctx)
            if arg[0] != "tree":
                return ("refusal", "sel arg not tree")
            _, sort, ctor, fields = arg
            for s2, ctors in ctx["dtm"].items():
                for j, (cn, f) in enumerate(ctors):
                    if s2 == sort and j == ctor:
                        idx = int(head[1:])
                        if idx < len(f):
                            return fields[idx]
                        table = ctx["stables"].get(head)
                        if table is None:
                            return ("refusal", "selector value not in model")
                        return _table_lookup(table, arg, ctx)
            return ("refusal", "ctor not found")
        if head in ctx["ftables"]:
            if len(args) != 1:
                return ("bad", "fn arity")
            arg = _oracle_parse_term(args[0], ctx)
            if arg[0] in ("refusal", "bad"):
                return arg
            return _table_lookup(ctx["ftables"][head], arg, ctx)
        if head in ("=", "not", "distinct"):
            b = _oracle_eval_bool(text, ctx)
            if b is None:
                return ("refusal", "bool term")
            return ("bool", b)
        return ("uninterp", _oracle_uninterp(text, ctx["uninterp"]))
    if re.fullmatch(r"[A-Za-z@][A-Za-z0-9@._!\-]*", text):
        if text in ctx["bvars"]:
            return ctx["bvars"][text]
        if text in ctx["model"]:
            return _json_to_value(ctx["model"][text], ctx["dtm"], ctx["uninterp"])
        for sort, ctors in ctx["dtm"].items():
            for i, (c, f) in enumerate(ctors):
                if c == text and not f:
                    return ("tree", sort, i, [])
        return ("uninterp", _oracle_uninterp(text, ctx["uninterp"]))
    return ("bad", "term")


def _oracle_eval_assert(term, ctx):
    text = term.strip()
    if text.startswith("(not"):
        inner = text[1:-1].strip()
        if inner.startswith("not"):
            inner = inner[3:].strip()
        if inner.startswith("(="):
            a, b = _split_eq(inner)
            va = _oracle_parse_term(a, ctx)
            vb = _oracle_parse_term(b, ctx)
            for v in (va, vb):
                if v[0] in ("refusal", "bad"):
                    return False, v[0]
            return not _values_equal(va, vb), None
        b = _oracle_eval_assert(inner, ctx)
        if b[1] is not None:
            return False, b[1]
        return not b[0], None
    if text.startswith("(distinct"):
        elems = _split_args(text[1:-1].strip())
        vals = []
        for e in elems:
            v = _oracle_parse_term(e, ctx)
            if v[0] in ("refusal", "bad"):
                return False, v[0]
            vals.append(json.dumps(v, sort_keys=True))
        return len(set(vals)) == len(vals), None
    if text.startswith("(="):
        a, b = _split_eq(text)
        va = _oracle_parse_term(a, ctx)
        vb = _oracle_parse_term(b, ctx)
        for v in (va, vb):
            if v[0] in ("refusal", "bad"):
                return False, v[0]
        return _values_equal(va, vb), None
    if text.startswith("(ite"):
        return _oracle_eval_ite(text, ctx)
    v = _oracle_parse_term(text, ctx)
    if v[0] == "bool":
        return v[1], None
    return False, "unhandled assert"


def _oracle_eval_ite(text, ctx):
    # A bare (ite ...) assert; the ite in this table is the left-hand side of an
    # equality, so it is reached through _oracle_parse_term, not here.
    return False, "unhandled ite"


def _values_equal(a, b):
    if a[0] != b[0]:
        return False
    if a[0] == "bool":
        return a[1] == b[1]
    if a[0] == "uninterp":
        return a[1] == b[1]
    if a[0] == "tree":
        if a[1] != b[1] or a[2] != b[2] or len(a[3]) != len(b[3]):
            return False
        return all(_values_equal(x, y) for x, y in zip(a[3], b[3]))
    return False


def _asserts_from_body(body):
     out = []
     i, n = 0, len(body)
     while i < n:
         j = body.find("(assert", i)
         if j < 0:
             break
         k = j
         depth = 0
         while k < n:
             if body[k] == "(":
                 depth += 1
             elif body[k] == ")":
                 depth -= 1
                 if depth == 0:
                     break
             k += 1
         out.append(body[j + len("(assert"):k].strip())
         i = k + 1
     return out


def evaluate():
    groups = {g.index: g for g in build_groups()}
    if not TABLE.exists():
        print("no table")
        return 1
    text = TABLE.read_text().splitlines()
    stats = {"cvc5": {"true": 0, "false": 0, "refusal": 0, "unhandled": 0},
             "z3": {"true": 0, "false": 0, "refusal": 0, "unhandled": 0}}
    uf = {"cvc5": {"eval": 0, "true": 0}, "z3": {"eval": 0, "true": 0}}
    findings = []
    n_models = 0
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
        for solver in ("cvc5", "z3"):
            doc = docs.get((row, solver))
            if doc is None:
                continue
            model = doc["constants"]
            uninterp = dict(doc.get("uninterp", {}))
            ftables = doc.get("function_tables", {})
            stables = doc.get("selector_tables", {})
            ctx = _mk_ctx(model, dtm, uninterp, ftables, stables)
            ok = True
            detail = None
            for a in asserts:
                res, det = _oracle_eval_assert(a, ctx)
                if not res:
                    ok = False
                    detail = det
            n_models += 1
            if logic == "QF_UFDT":
                uf[solver]["eval"] += 1
                if ok:
                    uf[solver]["true"] += 1
            if ok:
                stats[solver]["true"] += 1
            else:
                if detail in ("refusal",):
                    stats[solver]["refusal"] += 1
                elif detail in ("bad", "unhandled assert", "unhandled ite"):
                    stats[solver]["unhandled"] += 1
                else:
                    stats[solver]["false"] += 1
                findings.append("%s %s: %s" % (solver, row, detail))
    for solver in ("cvc5", "z3"):
        s = stats[solver]
        print("%s: true %d, false %d, refusal %d, unhandled %d" %
              (solver, s["true"], s["false"], s["refusal"], s["unhandled"]))
    for solver in ("cvc5", "z3"):
        print("%s uf rows: true %d of %d" %
              (solver, uf[solver]["true"], uf[solver]["eval"]))
    print("models evaluated %d" % n_models)
    for f in findings[:20]:
        print("finding: %s" % f)
    return 0
