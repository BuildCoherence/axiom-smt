#!/usr/bin/env python3
"""Model lift + independent array evaluator.

parse_model : parse a get-model output (define-fun constants + ite-chain
              function tables).
lift        : per instance, build the lifted array model as a
              tab-separated file: rows for each declared array constant
              at the values of the index terms and the witnesses, ONE
              default per array sort shared by every constant of that
              sort, and the values of the index and element constants.
Evaluator   : independent evaluation of the ORIGINAL formula under the
              lifted model, written from the array semantics (select
              reads the function; store builds a new function; array
              equality is function equality on the whole named universe
              including the shared default; ite; distinct; Boolean
              connectives; let by parallel binding).
falsify     : negative test: alter one table entry of a lifted model and
              report whether the evaluation turns false.
"""
import sys
import reader as sm

UNNAMED = "\x00UNNAMED\x00"


# ---------------------------------------------------------------------------
# Model parsing
# ---------------------------------------------------------------------------

def _as_val(node, want_sort):
    if isinstance(node, list) and node and node[0] == "as" and len(node) == 3:
        if node[2] != want_sort:
            raise ValueError("sort mismatch in model value: %r" % (node,))
        return node[1]
    if isinstance(node, str):
        return node
    raise ValueError("model value not atomic: %r" % (node,))


def parse_model(text):
    """Return (consts, funcs):
    consts: name -> (value, sort)
    funcs:  name -> {"params": [pname...], "psorts": [...],
                     "body": <the ite tree>, "ret": sort}
    """
    forms = sm.read_sexps(text)
    if forms and isinstance(forms[0], list) and forms[0] and \
            isinstance(forms[0][0], list) and \
            isinstance(forms[0][0][0], str) and \
            forms[0][0][0] == "define-fun":
        forms = forms[0]
    consts = {}
    funcs = {}
    for f in forms:
        if not (isinstance(f, list) and f and f[0] == "define-fun"):
            raise ValueError("unexpected model form %r" % (f,))
        name, params, ret, body = f[1], f[2], f[3], f[4]
        if params:
            if not isinstance(params[0], list):
                params = [params]
            funcs[name] = {"params": [p[0] for p in params],
                           "psorts": [p[1] for p in params],
                           "body": body, "ret": ret}
        else:
            consts[name] = (_as_val(body, ret), ret)
    return consts, funcs


def model_apply(func, argvals):
    """Evaluate the model function body (an ite tree over the declared
    parameters) at concrete model-value symbols argvals (dict param ->
    value). Conditions are (and (= x!k (as V S))*) conjunctions of value
    equalities; leaves are (as V S).  The ite spine of a model can be
    longer than the interpreter's default recursion limit, so the
    evaluation runs under a raised limit that is restored afterwards."""
    body = func["body"]

    def ev(node):
        if isinstance(node, str):
            return node
        h = node[0]
        if h == "as" and len(node) == 3:
            return node[1]
        if h == "=" and len(node) == 3:
            a, b = node[1], node[2]
            if isinstance(a, str) and a in func["params"]:
                x, v = a, b
            elif isinstance(b, str) and b in func["params"]:
                x, v = b, a
            else:
                raise ValueError("model equality without parameter %r"
                                 % (node,))
            return argvals[x] == _as_val(
                v, func["psorts"][func["params"].index(x)])
        if h == "and":
            return all(ev(c) for c in node[1:])
        if h == "not":
            return not ev(node[1])
        if h == "or":
            return any(ev(c) for c in node[1:])
        if h == "ite" and len(node) == 4:
            return ev(node[2]) if ev(node[1]) else ev(node[3])
        raise ValueError("model body node %r" % (h,))

    old = sys.getrecursionlimit()
    if old < 20000:
        sys.setrecursionlimit(20000)
    try:
        return ev(body)
    finally:
        sys.setrecursionlimit(old)


# ---------------------------------------------------------------------------
# Original-side plumbing
# ---------------------------------------------------------------------------

def original_sorts(script):
    """const_sorts: name -> sort (string or ("Array", I, E));
    arr_sorts: the set of array sort forms used."""
    const_sorts = {}
    for (name, args, ret) in script["funs"].values():
        s = ret
        if isinstance(s, list) and s and s[0] == "Array":
            s = ("Array", s[1], s[2])
        const_sorts[name] = s
    arr = set(s for s in const_sorts.values()
              if isinstance(s, tuple) and s[0] == "Array")
    return const_sorts, arr


def declared_sorts(script):
    return {name: arity for (name, arity) in script["sorts"]}


def collect_index_terms(asserts):
    """All (select/store index term, its array operand) pairs (asserts
    already let-expanded): the array operand carries the index sort the
    index term must be of, so a value is only a row of the arrays whose
    index sort it names."""
    out = []

    def walk(t):
        if isinstance(t, str):
            return
        if t[0] == "select":
            out.append((t[2], t[1]))
        elif t[0] == "store":
            out.append((t[2], t[1]))
        for c in t[1:]:
            walk(c)

    for a in asserts:
        walk(a)
    return out


def array_index_sort(t, const_sorts):
    """The index sort of an array-sorted term: its declared index sort
    for an array constant, the inner array's index sort for a store, the
    shared index sort for an ite of arrays. The array core has no other
    array-sorted term."""
    if isinstance(t, str):
        s = const_sorts.get(t)
        if isinstance(s, tuple) and s[0] == "Array":
            return s[1]
        raise ValueError("term %r is not array-sorted" % (t,))
    h = t[0]
    if h == "store":
        return array_index_sort(t[1], const_sorts)
    if h == "ite":
        a = array_index_sort(t[2], const_sorts)
        b = array_index_sort(t[3], const_sorts)
        if a != b:
            raise ValueError("ite array sorts differ: %r vs %r" % (a, b))
        return a
    raise ValueError("array term %r is not in the array core" % (h,))


def model_value(t, consts, funcs):
    """Ground model value of an index/element term: atoms via the
    constant table; applications of declared functions via the model
    function bodies. None when the term is array-sorted."""
    if isinstance(t, str):
        return consts[t][0] if t in consts else None
    h = t[0]
    if h in ("select", "store", "=", "distinct", "not", "and", "or",
             "xor", "=>", "ite"):
        return None
    if h in funcs:
        args = [model_value(c, consts, funcs) for c in t[1:]]
        if any(a is None for a in args):
            return None
        return model_apply(funcs[h], dict(zip(funcs[h]["params"], args)))
    raise ValueError("unknown function %r" % (h,))


# ---------------------------------------------------------------------------
# Lift
# ---------------------------------------------------------------------------

def lift(orig_script, trans_script, model, outpath):
    """Build the lifted model file. Returns (ok, info)."""
    consts, funcs = model
    const_sorts, arr_sorts = original_sorts(orig_script)
    # original array sort -> __AryN, via the translation's sel_N
    # signatures (index sort, element sort must both match).
    sel_info = {}
    for (name, args, ret) in trans_script["funs"].values():
        if isinstance(name, str) and name.startswith("sel_") and \
                len(name) > 4 and name[4:].isdigit() and len(args) == 2:
            sel_info[int(name[4:])] = (args[0][1], args[1][1], ret)
    if not sel_info:
        return False, {"error": "no sel_N in translation"}
    sort_map = {}
    for asc in arr_sorts:
        I, E = asc[1], asc[2]
        cands = [n for n, (si, ei, ee) in sel_info.items()
                 if ei == I and ee == E]
        if len(cands) != 1:
            return False, {"error": "array sort %r maps to %r" % (asc, cands)}
        sort_map[asc] = cands[0]

    def mval(name):
        return consts[name][0] if name in consts else None

    declared = declared_sorts(orig_script)
    expanded = [sm.expand_lets(a, {}, set(const_sorts) | set(declared))
                for a in orig_script["asserts"]]
    # each named index value carries the index sort it indexes into; a
    # value of one index sort is a row only of the arrays whose index
    # sort it names, so two index sorts do not cross-populate
    named_vals = {}
    for idx_term, arr_term in collect_index_terms(expanded):
        v = model_value(idx_term, consts, funcs)
        if v is None:
            return False, {"error": "index term %r has no model value"
                           % sm.canon(idx_term)}
        isort = array_index_sort(arr_term, const_sorts)
        if v in named_vals and named_vals[v] != isort:
            return False, {"error": "index value %r indexes arrays of "
                                    "two sorts (%r and %r)"
                           % (v, named_vals[v], isort)}
        named_vals[v] = isort
    for name, (v, s) in consts.items():
        if isinstance(name, str) and name.startswith("__w") and \
                name[3:].isdigit():
            if isinstance(s, tuple) and s[0] == "Array":
                continue
            if v in named_vals and named_vals[v] != s:
                return False, {"error": "witness value %r has two sorts "
                                        "(%r and %r)" % (v, named_vals[v], s)}
            named_vals[v] = s

    # one shared default per array sort: the model's value at an index
    # that is the value of no index term and no witness; every constant
    # of the sort must agree on it
    defaults = {}
    for n in sorted(const_sorts):
        s = const_sorts[n]
        if not (isinstance(s, tuple) and s[0] == "Array"):
            continue
        tab = funcs["sel_%d" % sort_map[s]]
        a_val = mval(n)
        if a_val is None:
            return False, {"error": "array constant %s missing from model"
                           % n}
        d = model_apply(tab, dict(zip(tab["params"], [a_val, UNNAMED])))
        nkey = "__Ary%d" % sort_map[s]
        if nkey in defaults and defaults[nkey] != d:
            return False, {"error": "constants of sort %s disagree on the "
                                     "shared default (%r vs %r)"
                           % (nkey, defaults[nkey], d)}
        defaults[nkey] = d

    lines = []
    for n in sorted(const_sorts):
        sk = const_sorts[n]
        sk = sk[0] if isinstance(sk, tuple) else sk
        lines.append("const\t%s\t%s\t%s" % (n, mval(n), sk))
    rows = {}
    for n in sorted(const_sorts):
        s = const_sorts[n]
        if not (isinstance(s, tuple) and s[0] == "Array"):
            continue
        # Rebind per array: the defaults loop's tab/a_val otherwise carry over.
        tab = funcs["sel_%d" % sort_map[s]]
        a_val = mval(n)
        iname = s[1]
        d = {}
        for v, vsort in named_vals.items():
            if vsort != iname:
                continue
            d[v] = model_apply(tab, dict(zip(tab["params"], [a_val, v])))
        rows[n] = d
        for v in sorted(d):
            lines.append("row\t%s\t%s\t%s" % (n, v, d[v]))
    for nkey in sorted(defaults, key=lambda x: int(x[5:])):
        lines.append("default\t%s\t%s" % (nkey, defaults[nkey]))
    with open(outpath, "w") as f:
        f.write("\n".join(lines) + "\n")
    return True, {"n_arr_consts": len(rows),
                  "n_named_vals": len(named_vals), "rows": rows,
                  "sort_defaults": defaults,
                  "const_values": {n: mval(n) for n in const_sorts}}


def load_lift(path):
    const_values = {}
    rows = {}
    sort_defaults = {}
    with open(path) as f:
        for line in f.read().splitlines():
            if not line:
                continue
            p = line.split("\t")
            if p[0] == "const":
                const_values[p[1]] = p[2]
            elif p[0] == "row":
                rows.setdefault(p[1], {})[p[2]] = p[3]
            elif p[0] == "default":
                sort_defaults[p[1]] = p[2]
    return {"const_values": const_values, "rows": rows,
            "sort_defaults": sort_defaults}


def symbol_sort(value):
    """The sort a model-value symbol names: @<sort>_<n> is of sort <sort>,
    read the way the array adapter reads it (the prefix before the ordinal).
    None for a symbol that is not a value symbol."""
    body = value[1:] if value.startswith("@") else value
    if "_" not in body:
        return None
    return body.rsplit("_", 1)[0]


def check_row_sorts(lift_path, const_sorts):
    """Refuse an ill-sorted row the way the array evaluator does: a row's
    index value must be of the array's index sort, and the sort a value
    symbol names is the one its prefix carries. Returns the list of
    ill-sorted rows (empty when well-sorted)."""
    rows = {}
    with open(lift_path) as f:
        for line in f.read().splitlines():
            if not line:
                continue
            p = line.split("\t")
            if p[0] == "row" and len(p) >= 4:
                rows.setdefault(p[1], {})[p[2]] = p[3]
    problems = []
    for n in sorted(rows):
        s = const_sorts.get(n)
        if not (isinstance(s, tuple) and s[0] == "Array"):
            problems.append("%s: row of a non-array constant" % n)
            continue
        iname = s[1]
        for v in rows[n]:
            vs = symbol_sort(v)
            if vs != iname:
                problems.append(
                    "%s row at %s: value sort %r != array index sort %r"
                    % (n, v, vs, iname))
    return problems


# ---------------------------------------------------------------------------
# Independent evaluator of the ORIGINAL formula under a lifted model
# ---------------------------------------------------------------------------

class Evaluator:
    """Array semantics: select reads the function; store builds a new
    function; array equality is equality of functions on the whole named
    index universe including the sort's shared default; ite picks a
    branch; distinct is pairwise inequality; let binds in parallel
    (expanded beforehand). Array-valued terms evaluate to
    (rows, __AryN) pairs; scalars evaluate to model-value symbols."""

    def __init__(self, lift_info, const_sorts, expanded_asserts, sort_num):
        self.rows = lift_info["rows"]
        self.consts = lift_info["const_values"]
        self.defaults = lift_info["sort_defaults"]
        self.cs = const_sorts
        self.sn = sort_num
        self.asserts = expanded_asserts

    def val(self, t):
        if isinstance(t, str):
            s = self.cs.get(t)
            if isinstance(s, tuple) and s[0] == "Array":
                return (self.rows[t], self.sn[sm.canon(list(s))])
            if s is not None or t in self.consts:
                return self.consts.get(t)
            if t in ("true", "false"):
                return t == "true"
            raise ValueError("unknown atom %r" % (t,))
        h = t[0]
        if h == "select":
            a = self.val(t[1])
            i = self.val(t[2])
            if not isinstance(a, tuple):
                raise ValueError("select of non-array %r" % (t[1],))
            return a[0].get(i, self.defaults[a[1]])
        if h == "store":
            a = self.val(t[1])
            i = self.val(t[2])
            e = self.val(t[3])
            if not isinstance(a, tuple):
                raise ValueError("store of non-array %r" % (t[1],))
            d = dict(a[0])
            d[i] = e
            return (d, a[1])
        if h == "ite":
            return self.val(t[2]) if self.val(t[1]) else self.val(t[3])
        if h == "=":
            x, y = self.val(t[1]), self.val(t[2])
            if isinstance(x, tuple) and isinstance(y, tuple):
                keys = set(x[0]) | set(y[0])
                return all(x[0].get(k, self.defaults[x[1]]) ==
                           y[0].get(k, self.defaults[y[1]]) for k in keys)
            return x == y
        if h == "distinct":
            vs = [self.val(c) for c in t[1:]]
            for i in range(len(vs)):
                for j in range(i + 1, len(vs)):
                    if self._eq(vs[i], vs[j]):
                        return False
            return True
        if h == "not":
            return not self.val(t[1])
        if h in ("and", "or", "xor"):
            vs = [self.val(c) for c in t[1:]]
            if h == "and":
                return all(vs)
            if h == "or":
                return any(vs)
            return len([v for v in vs if v]) % 2 == 1
        if h == "=>":
            return (not self.val(t[1])) or self.val(t[2])
        raise ValueError("operator %r not in the array core" % (h,))

    def _eq(self, x, y):
        if isinstance(x, tuple) and isinstance(y, tuple):
            keys = set(x[0]) | set(y[0])
            return all(x[0].get(k, self.defaults[x[1]]) ==
                       y[0].get(k, self.defaults[y[1]]) for k in keys)
        return x == y

    def check(self):
        out = []
        for k, a in enumerate(self.asserts):
            out.append((k, sm.canon(a), self.val(a)))
        return out


def array_sort_numbers(declare_funs):
    """The array sorts in the order the translator numbers them: each
    declared array-sort form met in declaration order takes the next
    number (top-level forms, the order a non-nested QF_AX file uses)."""
    out = []
    for (name, argforms, retform) in declare_funs:
        for form in list(argforms) + [retform]:
            if isinstance(form, list) and form and form[0] == "Array":
                key = sm.canon(form)
                if key not in out:
                    out.append(key)
    return out


def sort_numbers(script):
    return {"__Ary%d" % i: k for i, k in
            enumerate(array_sort_numbers(list(script["funs"].values())))}


def evaluate_original(orig_path, lift_path):
    script = sm.parse_script(orig_path)
    const_sorts, arr_sorts = original_sorts(script)
    declared = declared_sorts(script)
    expanded = [sm.expand_lets(a, {}, set(const_sorts) | set(declared))
                for a in script["asserts"]]
    lift_info = load_lift(lift_path)
    row_sorts = check_row_sorts(lift_path, const_sorts)
    if row_sorts:
        return {"n_asserts": 0, "all_true": False,
                "reason": "ill-sorted row",
                "row_sort_problems": row_sorts, "failures": []}
    ev = Evaluator(lift_info, const_sorts, expanded,
                   dict((v, k) for k, v in sort_numbers(script).items()))
    results = ev.check()
    fails = [(k, c) for (k, c, v) in results if v is not True]
    return {"n_asserts": len(results), "all_true": not fails,
            "failures": fails}


def falsify(orig_path, lift_path, max_tries=400):
    """Try single-cell alterations of the lifted model until some
    assertion evaluates to false. Candidate new values for a cell are the
    fresh symbol plus every other element value occurring anywhere in the
    lift. Returns (True, description) or (False, reason)."""
    script = sm.parse_script(orig_path)
    const_sorts, _ = original_sorts(script)
    declared = declared_sorts(script)
    expanded = [sm.expand_lets(a, {}, set(const_sorts) | set(declared))
                for a in script["asserts"]]
    lift_info = load_lift(lift_path)
    rows = lift_info["rows"]
    arr_consts = [n for n in sorted(const_sorts)
                  if isinstance(const_sorts[n], tuple)
                  and const_sorts[n][0] == "Array"]
    elem_vals = set()
    for r in rows.values():
        for v in r.values():
            elem_vals.add(v)
    # element-constant values not stored in any row (e.g. e10 in a
    # store-commutativity file); without them the needed single-cell change
    # a1(i10) <- e10 is never tried.
    for n, v in lift_info["const_values"].items():
        if const_sorts.get(n) == "Element":
            elem_vals.add(v)

    def any_false(rw):
        info = {"rows": rw, "const_values": lift_info["const_values"],
                "sort_defaults": lift_info["sort_defaults"]}
        ev = Evaluator(info, const_sorts, expanded,
                       dict((v, k) for k, v in sort_numbers(script).items()))
        for a in ev.asserts:
            if ev.val(a) is not True:
                return True
        return False

    fresh = "\x00FRESH\x00"
    tries = 0
    for a in arr_consts:
        for k in sorted(rows[a]):
            cur = rows[a][k]
            for new in [fresh] + sorted(v for v in elem_vals if v != cur):
                tries += 1
                rw = {n: dict(r) for n, r in rows.items()}
                rw[a][k] = new
                if any_false(rw):
                    shown = "fresh" if new == fresh else new
                    return True, "const=%s value=%s -> %s (tries=%d)" \
                        % (a, k, shown, tries)
                if tries >= max_tries:
                    break
        if tries >= max_tries:
            break
    return False, "no single-cell alteration falsifies any assertion (tries=%d)" % tries
