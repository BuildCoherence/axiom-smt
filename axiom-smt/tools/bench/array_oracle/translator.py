#!/usr/bin/env python3
"""Translate a QF_AX (quantifier-free array) script into an equisatisfiable QF_UF script.

Rules (classical index-set reduction for the extensional theory of arrays,
Stump/Barrett/Dill/Levitt 2001; Kapur/Zarba reduction scheme):

1. NO let in the output. Every let of the input is fully expanded (parallel-binding
   semantics; a file whose let binding references a sibling is refused as invalid).
   If the expanded output would exceed LIMIT_BYTES, shared array subterms are named
   by fresh ARRAY constants with one defining equality each (the constant is then
   an array term like any other; the named store still gets its lemmas).
2. Lemma set, after expansion:
     T = every array-sort subterm at every depth (constants, every store inside
         another store, inside a select, inside an element/index position, and for
         an array-sorted ite the ite and both branches).
    E = every unordered pair (a, b) of array terms at any depth (also inside an
        ite condition) that are two sides of an equality atom, two adjacent
        sides of a chained equality a = b = c (adjacent pairs, the way the
        crate's reader elaborates a chain), or two members of a distinct
        (pairwise). One fresh index constant k per pair, and the lemma
            (a = b) or not (sel(a, k) = sel(b, k)).
    I(S) = per index sort S: every S-sorted term in the index position of a
        select or a store at any depth, plus every witness of sort S.
    For every store s = sto(a, i, e) in T, with i of index sort S:
            sel(s, i) = e
        and for every j in I(S) that is not the same term as i:
            (i = j) or (sel(s, j) = sel(a, j)).
   Nothing else. An ite stays an ite (QF_UF has ite).
"""


LIMIT_BYTES = 30_000_000  # expanded+lemmas text size before shared-constant naming kicks in
SHARE_MIN_LEN = 10       # only name subterms whose canon is at least this long
SHARE_MIN_COUNT = 2      # only name subterms occurring at least this often

# ---------------------------------------------------------------------------
# S-expression reader / printer (SMT-LIB 2.6)
# ---------------------------------------------------------------------------

_WS = " \t\r\n"
_SPECIAL = "();|"


def _tokenize(text):
    toks = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in _WS:
            i += 1
        elif c == ";":
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif c == "(":
            toks.append("("); i += 1
        elif c == ")":
            toks.append(")"); i += 1
        elif c == "|":
            j, buf = i + 1, []
            while j < n:
                if text[j] == "|":
                    if j + 1 < n and text[j + 1] == "|":
                        buf.append("|"); j += 2
                    else:
                        break
                else:
                    buf.append(text[j]); j += 1
            toks.append(("STR", "".join(buf)))
            i = j + 1
        else:
            j = i
            while j < n and text[j] not in _WS and text[j] not in _SPECIAL:
                j += 1
            toks.append(text[i:j]); i = j
    return toks


def read_sexp_stream(text):
    toks = _tokenize(text)
    pos = 0

    def one():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == "(":
            lst = []
            while toks[pos] != ")":
                lst.append(one())
            pos += 1
            return lst
        return t

    out = []
    while pos < len(toks):
        out.append(one())
    return out


def parse_file(path):
    with open(path) as f:
        return read_sexp_stream(f.read())


def _atom_str(x):
    if isinstance(x, tuple) and x[0] == "STR":
        return "|" + x[1].replace("|", "||") + "|"
    return x


def write_sexp(form):
    if not isinstance(form, list):
        return _atom_str(form) + "\n"
    return "(" + " ".join(write_sexp(c) for c in form).rstrip("\n") + ")\n"


def canon(term):
    if isinstance(term, list):
        return "(" + " ".join(canon(c) for c in term) + ")"
    return _atom_str(term)


def _sort_canon(s):
    if isinstance(s, tuple):
        return "(" + " ".join(_sort_canon(x) for x in s) + ")"
    return str(s)


# ---------------------------------------------------------------------------
# Sorts
# ---------------------------------------------------------------------------

class SortInferrer:
    def __init__(self, declare_sorts, declare_funs):
        self.base = {}
        for name, arity in declare_sorts:
            if arity == 0:
                self.base[name] = ("sort", name)
        self.const = {}
        self.fun = {}
        for name, argforms, retform in declare_funs:
            if len(argforms) == 0:
                self.const[name] = self._from_form(retform)
            else:
                self.fun[name] = ([self._from_form(a) for a in argforms],
                                  self._from_form(retform))

    def _from_form(self, form):
        if isinstance(form, str):
            return ("sort", form)
        if form and form[0] == "Array":
            return ("Array", self._from_form(form[1]), self._from_form(form[2]))
        return ("sort", form[0] if isinstance(form, str) else _sort_canon(form))


def sort_of(t, inf):
    """Sort of a fully let-expanded term (atoms are declared symbols only)."""
    if isinstance(t, str):
        if t in ("true", "false"):
            return ("Bool",)
        if t in inf.const:
            return inf.const[t]
        raise ValueError("unsorted atom: %r" % t)
    head = t[0]
    if head == "select":
        return sort_of(t[1], inf)[2]
    if head == "store":
        return sort_of(t[1], inf)
    if head in ("=", "distinct", "and", "or", "not", "xor", "=>"):
        return ("Bool",)
    if head == "ite":
        return sort_of(t[2], inf)
    if head in inf.fun:
        return inf.fun[head][1]
    raise ValueError("unknown operator: %r" % head)


def is_array(t, inf):
    s = sort_of(t, inf)
    return isinstance(s, tuple) and s[0] == "Array"


# ---------------------------------------------------------------------------
# Let expansion (parallel semantics; refuses invalid lets)
# ---------------------------------------------------------------------------

class LetError(ValueError):
    pass


def free_atoms(t):
    if isinstance(t, str):
        return {t}
    out = set()
    for c in t[1:]:
        out |= free_atoms(c)
    return out


def expand_lets(t, env, declared):
    """Expand all lets. env maps let-bound names -> expanded term.
    Returns a term with no let and no let-bound names (only declared atoms)."""
    if isinstance(t, list) and t:
        if t[0] == "let":
            names = [b[0] for b in t[1]]
            for n in names:
                if n in declared:
                    raise LetError("let name %r collides with a declared symbol" % n)
            for name, expr in t[1]:
                used = free_atoms(expr)
                bad = [n for n in names if n in used]
                if bad:
                    raise LetError("invalid SMT-LIB let: binding %r references "
                                   "sibling(s) %r (let binds in parallel)"
                                   % (name, bad))
            newenv = dict(env)
            for name, expr in t[1]:
                newenv[name] = expand_lets(expr, env, declared)
            return expand_lets(t[2], newenv, declared)
        return [t[0]] + [expand_lets(c, env, declared) for c in t[1:]]
    if isinstance(t, str) and t in env:
        return env[t]
    return t


def name_lets(t, env, declared, counter, defs):
    """Replace every let by fresh constants with one defining equality per
    binding. Sound for valid parallel lets: a binding expr references only
    outer variables, so each def names a term free of let-bound names.
    `defs` receives (const_name, term) pairs; `counter` is a one-element
    list used as the fresh-name counter."""
    if isinstance(t, str):
        return env.get(t, t)
    head = t[0]
    if head == "let":
        names = [b[0] for b in t[1]]
        for n in names:
            if n in declared:
                raise LetError("let name %r collides with a declared symbol"
                               % n)
        for name, expr in t[1]:
            used = free_atoms(expr) - set(env)
            bad = [n for n in names if n != name and n in used]
            if bad:
                raise LetError("invalid SMT-LIB let: binding %r references "
                               "sibling(s) %r (let binds in parallel)"
                               % (name, bad))
        newenv = dict(env)
        for name, expr in t[1]:
            c = "__L%d" % counter[0]
            counter[0] += 1
            if c in declared:
                raise LetError("fresh let-constant name %r collides" % c)
            newenv[name] = c
        for name, expr in t[1]:
            e = name_lets(expr, env, declared, counter, defs)
            defs.append((newenv[name], e))
        return name_lets(t[2], newenv, declared, counter, defs)
    return [head] + [name_lets(c, env, declared, counter, defs)
                     for c in t[1:]]


# ---------------------------------------------------------------------------
# Shared-subterm naming (fallback when expansion is too large)
# ---------------------------------------------------------------------------

def subterm_counts(t, acc):
    key = canon(t)
    acc[key] = acc.get(key, 0) + 1
    if isinstance(t, list):
        for c in t[1:]:
            subterm_counts(c, acc)


def apply_sharing(assert_terms, inf, min_len=SHARE_MIN_LEN,
                  min_count=SHARE_MIN_COUNT):
    """Name shared array subterms with fresh ARRAY constants. Returns
    (assert_terms, defs) where defs is a list of (const_name, term) pairs."""
    acc = {}
    for t in assert_terms:
        subterm_counts(t, acc)
    cands = []
    for key, cnt in acc.items():
        if cnt < min_count or len(key) < min_len or not key.startswith("("):
            continue
        try:
            if is_array(parse_one(key), inf):
                cands.append((key, cnt))
        except Exception:
            continue
    cands.sort(key=lambda x: (x[1], len(x[0])), reverse=True)
    subs = {}
    defs = []
    for key, cnt in cands:
        name = "__c%d" % len(defs)
        defs.append((name, key))
        subs[key] = name
    if not defs:
        return assert_terms, []

    def rep(t):
        key = canon(t)
        if key in subs:
            return subs[key]
        if isinstance(t, list):
            return [t[0]] + [rep(c) for c in t[1:]]
        return t

    return [rep(t) for t in assert_terms], [(n, parse_one(k)) for n, k in defs]


def parse_one(s):
    return read_sexp_stream(s)[0]


# ---------------------------------------------------------------------------
# Collection (on fully expanded terms; env-free)
# ---------------------------------------------------------------------------

def collect(assert_terms, inf):
    """Return (stores, pairs, index_terms, arr_terms).

    stores:      canon -> (term, base, idx, val)
    pairs:       frozenset(canon) -> (a, b)
    index_terms: canon -> term
    arr_terms:   set(canon)  (= T)
    """
    stores = {}
    pairs = {}
    index_terms = {}
    arr_terms = set()

    def walk(t):
        if isinstance(t, str):
            if is_array(t, inf):
                arr_terms.add(canon(t))
            return
        if is_array(t, inf):
            arr_terms.add(canon(t))
        head = t[0]
        if head == "store" and len(t) == 4:
            key = canon(t)
            index_terms.setdefault(canon(t[2]), t[2])
            if key not in stores:
                stores[key] = (t, t[1], t[2], t[3])
        elif head == "select" and len(t) == 3:
            index_terms.setdefault(canon(t[2]), t[2])
        elif head == "=" and len(t) >= 3:
            for a, b in zip(t[1:], t[2:]):
                if is_array(a, inf) and is_array(b, inf):
                    pairs.setdefault(frozenset([canon(a), canon(b)]), (a, b))
        elif head == "distinct":
            arrs = [x for x in t[1:] if is_array(x, inf)]
            for i in range(len(arrs)):
                for j in range(i + 1, len(arrs)):
                    pairs.setdefault(frozenset([canon(arrs[i]), canon(arrs[j])]),
                                     (arrs[i], arrs[j]))
        for c in t[1:]:
            walk(c)

    for t in assert_terms:
        walk(t)
    return stores, pairs, index_terms, arr_terms


# ---------------------------------------------------------------------------
# Translation
# ---------------------------------------------------------------------------

class Translator:
    def __init__(self, forms):
        self.declare_sorts = []
        self.declare_funs = []
        self.other = []
        self.assert_terms = []
        self.forms = forms
        self._scan()
        self.inf = SortInferrer(self.declare_sorts, self.declare_funs)
        self.arr_sorts = {}
        self._register_arrsorts()

    def _scan(self):
        for f in self.forms:
            if not (isinstance(f, list) and f and isinstance(f[0], str)):
                self.other.append(f); continue
            h = f[0]
            if h == "set-logic":
                pass
            elif h == "set-info":
                self.other.append(f)
            elif h == "declare-sort":
                self.declare_sorts.append((f[1], f[2]))
            elif h == "declare-fun":
                self.declare_funs.append((f[1], f[2], f[3]))
            elif h == "declare-const":
                self.declare_funs.append((f[1], [], f[2]))
            elif h == "assert":
                self.assert_terms.append(f[1])
            elif h in ("check-sat", "exit"):
                pass
            else:
                self.other.append(f)

    def _register_arrsorts(self):
        # array sorts may also occur in function argument/return position
        for name, argforms, retform in self.declare_funs:
            for form in list(argforms) + [retform]:
                s = self.inf._from_form(form)
                if isinstance(s, tuple) and s[0] == "Array":
                    self.arr_sorts.setdefault(_sort_canon(s), len(self.arr_sorts))

    # -- rename select/store, picking the right sel_N / sto_N ---------------
    def xlate(self, t):
        if isinstance(t, list) and t:
            head = t[0]
            if head in ("select", "store"):
                A = sort_of(t[1], self.inf)
                n = self.arr_sorts[_sort_canon(A)]
                newh = ("sel" if head == "select" else "sto") + "_%d" % n
                return [newh] + [self.xlate(c) for c in t[1:]]
            return [head] + [self.xlate(c) for c in t[1:]]
        return t

    def _sort_xlate(self, form):
        if isinstance(form, str):
            return form
        if form and form[0] == "Array":
            sc = _sort_canon(("Array", self.inf._from_form(form[1]),
                              self.inf._from_form(form[2])))
            return "__Ary%d" % self.arr_sorts[sc]
        return _atom_str(form)

    def _index_form_of(self, sc):
        for name, argforms, retform in self.declare_funs:
            s = self.inf._from_form(retform)
            if isinstance(s, tuple) and s[0] == "Array" and _sort_canon(s) == sc:
                return self._sort_xlate(retform[1])
        for name, argforms, retform in self.declare_funs:
            for a in argforms:
                s = self.inf._from_form(a)
                if isinstance(s, tuple) and s[0] == "Array" and _sort_canon(s) == sc:
                    return self._sort_xlate(a[1])
        raise KeyError(sc)

    def _elem_form_of(self, sc):
        for name, argforms, retform in self.declare_funs:
            s = self.inf._from_form(retform)
            if isinstance(s, tuple) and s[0] == "Array" and _sort_canon(s) == sc:
                return self._sort_xlate(retform[2])
        for name, argforms, retform in self.declare_funs:
            for a in argforms:
                s = self.inf._from_form(a)
                if isinstance(s, tuple) and s[0] == "Array" and _sort_canon(s) == sc:
                    return self._sort_xlate(a[2])
        raise KeyError(sc)

    def _idx_iform(self, t):
        """Output name of the index sort of an index-sorted term."""
        s = sort_of(t, self.inf)
        if isinstance(s, tuple) and s[0] == "sort":
            name = s[1]
        else:
            name = s[0] if isinstance(s, tuple) else s
        return self._sort_xlate(name)

    # -- main ----------------------------------------------------------------
    def translate(self):
        declared = set(self.inf.const) | set(self.inf.fun)
        try:
            expanded = [expand_lets(t, {}, declared)
                        for t in self.assert_terms]
        except LetError as e:
            return {"status": "error", "reason": "let: %s" % e}
        res = self._translate_terms(expanded, [], "expansion")
        if len(res["_text"].encode()) <= LIMIT_BYTES:
            return res
        # Fallback: name each let binding with a fresh constant plus one
        # defining equality, then name shared subterms of the named terms.
        counter = [0]
        ldefs = []
        try:
            named = [name_lets(t, {}, declared, counter, ldefs)
                     for t in self.assert_terms]
        except LetError as e:
            return {"status": "error", "reason": "let: %s" % e}
        for n, s in self._def_sorts(ldefs).items():
            self.inf.const.setdefault(n, s)
        named2, sdefs = apply_sharing(named, self.inf)
        res = self._translate_terms(named2, ldefs + sdefs,
                                    "fresh-constants")
        if len(res["_text"].encode()) <= LIMIT_BYTES:
            return res
        return {"status": "error",
                "reason": "output exceeds %d bytes even with let-constant "
                          "and shared-constant naming" % LIMIT_BYTES}

    def _def_sorts(self, defs):
        d = {n: t for n, t in defs}

        def s_of(t):
            if isinstance(t, str):
                if t in ("true", "false"):
                    return ("Bool",)
                if t in d:
                    return s_of(d[t])
                if t in self.inf.const:
                    return self.inf.const[t]
                raise ValueError("unsorted atom: %r" % t)
            head = t[0]
            if head == "select":
                return s_of(t[1])[2]
            if head == "store":
                return s_of(t[1])
            if head in ("=", "distinct", "and", "or", "not", "xor", "=>"):
                return ("Bool",)
            if head == "ite":
                return s_of(t[2])
            if head in self.inf.fun:
                return self.inf.fun[head][1]
            raise ValueError("unknown operator: %r" % head)

        return {n: s_of(d[n]) for n in d}

    def _translate_terms(self, final_terms, defs, sharing):
        def_terms = [["=", n, t] for n, t in defs]
        for n, s in self._def_sorts(defs).items():
            self.inf.const[n] = s
        all_terms = list(final_terms) + def_terms
        stores, pairs, index_terms, arr_terms = collect(all_terms, self.inf)

        # witnesses: one per array pair
        sorted_pairs = sorted(pairs, key=lambda p: tuple(sorted(p)))
        witnesses = ["__w%d" % i for i in range(len(sorted_pairs))]
        pair_witness = dict(zip(sorted_pairs, witnesses))

        # index sets, one per index sort: the select/store index terms of
        # that sort plus its witnesses (a j of another index sort would be
        # ill-sorted in the read-over-write lemma)
        i_by_sort = {}
        for term in index_terms.values():
            i_by_sort.setdefault(self._idx_iform(term), []).append(term)
        for p, w in pair_witness.items():
            sc = _sort_canon(sort_of(pairs[p][0], self.inf))
            i_by_sort.setdefault(self._index_form_of(sc), []).append(w)

        # 4. lemmas (deduplicated by canon)
        lemmas = []
        raw_instances = [0]
        seen = set()

        def add(l):
            raw_instances[0] += 1
            k = canon(l)
            if k not in seen:
                seen.add(k)
                lemmas.append(l)

        for key, (s, base, idx, val) in stores.items():
            A = sort_of(s, self.inf)
            n = self.arr_sorts[_sort_canon(A)]
            sel = "sel_%d" % n
            st = self.xlate(s)
            it = self.xlate(idx)
            et = self.xlate(val)
            add(["=", [sel, st, it], et])
            for j in i_by_sort.get(self._idx_iform(idx), []):
                if canon(j) == canon(idx):
                    continue
                j_t = j if isinstance(j, str) else self.xlate(j)
                add(["or",
                     ["=", it, j_t],
                     ["=", [sel, st, j_t], [sel, self.xlate(base), j_t]]])
        for p, w in pair_witness.items():
            (a, b) = pairs[p]
            A = sort_of(a, self.inf)
            n = self.arr_sorts[_sort_canon(A)]
            sel = "sel_%d" % n
            ax, bx = self.xlate(a), self.xlate(b)
            add(["or",
                 ["=", ax, bx],
                 ["not", ["=", [sel, ax, w], [sel, bx, w]]]])
        witness_decl = {}
        for p, w in pair_witness.items():
            sc = _sort_canon(sort_of(pairs[p][0], self.inf))
            witness_decl.setdefault(self._index_form_of(sc), []).append(w)

        # 5. emit
        out = []
        out.append("(set-logic QF_UF)\n")
        for f in self.other:
            out.append(write_sexp(f) if isinstance(f, list) else _atom_str(f) + "\n")
        for name, arity in self.declare_sorts:
            out.append("(declare-sort %s %s)\n" % (name, arity))
        for sc, idx in sorted(self.arr_sorts.items(), key=lambda kv: kv[1]):
            out.append("(declare-sort __Ary%d 0)\n" % idx)
        for iform, ws in witness_decl.items():
            for w in ws:
                out.append("(declare-fun %s () %s)\n" % (w, iform))
        for name, argforms, retform in self.declare_funs:
            out.append("(declare-fun %s (%s) %s)\n" % (
                name, " ".join(self._sort_xlate(sf) for sf in argforms),
                self._sort_xlate(retform)))
        for sc, idx in sorted(self.arr_sorts.items(), key=lambda kv: kv[1]):
            out.append("(declare-fun sel_%d (__Ary%d %s) %s)\n" % (
                idx, idx, self._index_form_of(sc), self._elem_form_of(sc)))
            out.append("(declare-fun sto_%d (__Ary%d %s %s) __Ary%d)\n" % (
                idx, idx, self._index_form_of(sc), self._elem_form_of(sc), idx))
        for n, t in defs:
            s = sort_of(t, self.inf)
            if isinstance(s, tuple) and s[0] == "Array":
                out.append("(declare-fun %s () __Ary%d)\n"
                           % (n, self.arr_sorts[_sort_canon(s)]))
            elif isinstance(s, tuple) and s[0] == "sort":
                out.append("(declare-fun %s () %s)\n" % (n, s[1]))
            else:
                out.append("(declare-fun %s () Bool)\n" % n)
        for t in final_terms:
            out.append(write_sexp(["assert", self.xlate(t)]))
        for n, t in defs:
            out.append(write_sexp(["assert", ["=", n, self.xlate(t)]]))
        for l in lemmas:
            out.append(write_sexp(["assert", l]))
        out.append("(check-sat)\n")
        out.append("(exit)\n")
        text = "".join(out)
        return {
            "status": "ok",
            "sharing": sharing,
            "n_asserts_orig": len(self.assert_terms),
            "n_defs": len(defs),
            "n_index_terms": len(index_terms),
            "n_witnesses": len(sorted_pairs),
            "n_store_terms": len(stores),
            "n_array_pairs": len(sorted_pairs),
            "n_array_terms": len(arr_terms),
            "n_lemmas": len(lemmas),
            "n_instances_raw": raw_instances[0],
            "n_asserts_trans": len(final_terms) + len(defs) + len(lemmas),
            "bytes": len(text.encode()),
            "_text": text,
        }

    def _arr_idx_of(self, t):
        return self.arr_sorts[_sort_canon(sort_of(t, self.inf))]


def translate_file(inp, outp):
    forms = parse_file(inp)
    tr = Translator(forms)
    res = tr.translate()
    if res["status"] == "ok":
        with open(outp, "w") as f:
            f.write(res.pop("_text"))
    return res

