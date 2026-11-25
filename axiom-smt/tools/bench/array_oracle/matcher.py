#!/usr/bin/env python3
"""Independent array-axiom instance matcher.

match(orig_path, trans_path) accepts the translation exactly when:

 (i)  the translation's logic is QF_UF, has no unrecognized commands,
      and its declarations are the original's under the fixed renaming
      (Array I E -> __AryN; select -> sel_N; store -> sto_N; every other
      symbol and sort unchanged) plus the added declarations
      (__AryN sorts, __wN witnesses, __LN definition constants,
      sel_N/sto_N operators);

 (ii) the translation's assertions are exactly the original's
      assertions under the same renaming, plus added assertions, and
      EVERY added assertion is either
        - a definition equality  (= C X)  where C is a declared __LN
          constant (defined exactly once) and X is a well-typed term of
          C's declared sort; or
        - a syntactic instance of one of the three array axiom schemas,
          with A,B,S array terms (sort __AryN) and I,J index terms,
          V,E element terms, all well typed:
            L1  (= (sel_N (sto_N A I V) I) E)           count "row"
            L2  (or (= I J)
                 (= (sel_N (sto_N B I V) J) (sel_N B J))) count "other"
            L3  (or (= A B) (not (= (sel_N A K) (sel_N B K))))
                where K is a witness constant                 "ext"
          L2 requires the same index term J in the disjunct and in both
          selects; L1/L2 require the same index term I in the store and
          in the outer select.

 (iii) freshness of witnesses: each witness K occurs NOWHERE in the
      original file; in the translation it occurs (a) in its own
      declaration, (b) as the witness of exactly one L3 (both select
      index args), and (c) nowhere except possibly as a subterm of an
      index term (the index argument of a sel_N or sto_N, or nested
      inside such a term) of an added lemma. A witness inside a
      definition term, inside a renamed original assertion, or in the
      A/B/i/e (non-index) positions of a lemma is refused.

Only the mechanical SMT-LIB reader and the three axiom schemas are
inputs; nothing is shared with the translator.
"""

import time

import reader as sm

C = sm.canon


def _head(t):
    return t[0] if isinstance(t, list) and t else None


# ---------------------------------------------------------------------------
# Original side
# ---------------------------------------------------------------------------

def original_info(script):
    const_sorts = {}
    for (name, args, ret) in script["funs"].values():
        s = ret
        if isinstance(s, list) and s and s[0] == "Array":
            s = ("Array", s[1], s[2])
        const_sorts[name] = s
    arr = set(s for s in const_sorts.values()
              if isinstance(s, tuple) and s[0] == "Array")
    declared = set(n for (n, a) in script["sorts"])
    return const_sorts, arr, declared


def sort_of_orig(t, const_sorts):
    if isinstance(t, str):
        if t in const_sorts:
            return const_sorts[t]
        if t in ("true", "false"):
            return "Bool"
        raise ValueError("unknown original atom %r" % (t,))
    h = _head(t)
    if h == "select":
        s = sort_of_orig(t[1], const_sorts)
        if not (isinstance(s, tuple) and s[0] == "Array"):
            raise ValueError("select of non-array")
        return s[2]
    if h == "store":
        return sort_of_orig(t[1], const_sorts)
    if h in ("=", "distinct"):
        for c in t[1:]:
            sort_of_orig(c, const_sorts)
        return "Bool"
    if h in ("not", "and", "or", "xor", "=>"):
        for c in t[1:]:
            if sort_of_orig(c, const_sorts) != "Bool":
                raise ValueError("non-Bool Boolean arg")
        return "Bool"
    if h == "ite":
        if sort_of_orig(t[1], const_sorts) != "Bool":
            raise ValueError("ite condition not Bool")
        if sort_of_orig(t[2], const_sorts) != sort_of_orig(t[3], const_sorts):
            raise ValueError("ite branch sorts differ")
        return sort_of_orig(t[2], const_sorts)
    raise ValueError("unknown original operator %r" % (h,))


def rename_orig_term(t, const_sorts, sort_map):
    if isinstance(t, str):
        return t
    h = _head(t)
    if h in ("select", "store"):
        s = sort_of_orig(t[1], const_sorts)
        n = sort_map[s]
        return ["sel_%d" % n if h == "select" else "sto_%d" % n] + \
               [rename_orig_term(c, const_sorts, sort_map) for c in t[1:]]
    return [h] + [rename_orig_term(c, const_sorts, sort_map) for c in t[1:]]


# ---------------------------------------------------------------------------
# Translation sort checking
# ---------------------------------------------------------------------------

def make_sort_checker(tcs, sel_info, wsorts, lsorts):
    """Return tsort(term) for the translation language.
    sel_info: N -> (idx_sort, elem_sort). tcs: name -> ((pname,sort)...,
    ret). wsorts/lsorts: name -> sort for __wN / __LN."""

    def tsort(t):
        if isinstance(t, str):
            if t in ("true", "false"):
                return "Bool"
            if t in lsorts:
                return lsorts[t]
            if t in wsorts:
                return wsorts[t]
            if t in tcs:
                return tcs[t][1]
            raise ValueError("unknown translation symbol %r" % (t,))
        h = _head(t)
        if isinstance(h, str) and h.startswith("sel_") and \
                h[4:].isdigit() and len(t) == 3:
            n = int(h[4:])
            idx, elem = sel_info[n]
            if tsort(t[1]) != "__Ary%d" % n:
                raise ValueError("sel_%d array arg" % n)
            if tsort(t[2]) != idx:
                raise ValueError("sel_%d index arg" % n)
            return elem
        if isinstance(h, str) and h.startswith("sto_") and \
                h[4:].isdigit() and len(t) == 4:
            n = int(h[4:])
            idx, elem = sel_info[n]
            if tsort(t[1]) != "__Ary%d" % n:
                raise ValueError("sto_%d array arg" % n)
            if tsort(t[2]) != idx:
                raise ValueError("sto_%d index arg" % n)
            if tsort(t[3]) != elem:
                raise ValueError("sto_%d element arg" % n)
            return "__Ary%d" % n
        if h == "=":
            s = tsort(t[1])
            for c in t[2:]:
                if tsort(c) != s:
                    raise ValueError("ill-sorted =")
            return "Bool"
        if h == "distinct":
            s = tsort(t[1])
            for c in t[2:]:
                if tsort(c) != s:
                    raise ValueError("ill-sorted distinct")
            return "Bool"
        if h in ("not", "and", "or", "xor", "=>"):
            for c in t[1:]:
                if tsort(c) != "Bool":
                    raise ValueError("non-Bool Boolean arg")
            return "Bool"
        if h == "ite":
            if tsort(t[1]) != "Bool":
                raise ValueError("ite condition")
            if tsort(t[2]) != tsort(t[3]):
                raise ValueError("ite branches")
            return tsort(t[2])
        if isinstance(h, str) and h in tcs:
            sig, ret = tcs[h]
            if len(t) - 1 != len(sig):
                raise ValueError("arity mismatch %s" % h)
            for (pn, ps), c in zip(sig, t[1:]):
                if tsort(c) != ps:
                    raise ValueError("arg sort mismatch %s" % h)
            return ret
        raise ValueError("unknown translation operator %r" % (h,))

    return tsort


# ---------------------------------------------------------------------------
# Added-assertion classification
# ---------------------------------------------------------------------------

def classify_added(term, counts, lemmas, tsort, lsorts, refusals):
    try:
        h = _head(term)
        tsort(term)  # full sort check (covers __L array args)
        if h == "=" and len(term) == 3:
            l, r = term[1], term[2]
            if isinstance(l, str) and l in lsorts:
                if tsort(r) != lsorts[l]:
                    raise ValueError("definition RHS sort mismatch for %s"
                                     % l)
                counts["def"] += 1
                lemmas.setdefault("defs", []).append((l, r))
                return True
            if isinstance(l, list) and l and isinstance(l[0], str) and \
                    l[0].startswith("sel_") and l[0][4:].isdigit() and \
                    len(l) == 3:
                n = int(l[0][4:])
                S, I = l[1], l[2]
                if isinstance(S, list) and S and \
                        isinstance(S[0], str) and S[0] == "sto_%d" % n and \
                        len(S) == 4:
                    I2 = S[2]
                    if C(I) == C(I2) and C(r) == C(S[3]):
                        tsort(I)
                        tsort(r)
                        tsort(S[3])
                        counts["row"] += 1
                        lemmas.setdefault("row", []).append(term)
                        return True
        if h == "or" and len(term) == 3:
            d1, d2 = term[1], term[2]
            if isinstance(d1, list) and d1 and d1[0] == "=" and \
                    len(d1) == 3 and isinstance(d2, list) and d2 and \
                    d2[0] == "=" and len(d2) == 3:
                I, J = d1[1], d1[2]
                xl, xr = d2[1], d2[2]
                if isinstance(xl, list) and isinstance(xr, list) and \
                        len(xl) == 3 and len(xr) == 3 and \
                        isinstance(xl[0], str) and \
                        xl[0].startswith("sel_") and xl[0][4:].isdigit() \
                        and xl[0] == xr[0]:
                    n = int(xl[0][4:])
                    S, J2 = xl[1], xl[2]
                    B, J3 = xr[1], xr[2]
                    if C(J) == C(J2) == C(J3) and \
                            isinstance(S, list) and S and \
                            isinstance(S[0], str) and \
                            S[0] == "sto_%d" % n and len(S) == 4 and \
                            C(S[1]) == C(B):
                        I2 = S[2]
                        if C(I) == C(I2):
                            tsort(I)
                            tsort(J)
                            tsort(S[3])
                            counts["other"] += 1
                            lemmas.setdefault("other", []).append(term)
                            return True
            if isinstance(d1, list) and d1 and d1[0] == "=" and \
                    len(d1) == 3 and isinstance(d2, list) and d2 and \
                    d2[0] == "not" and len(d2) == 2:
                A, B = d1[1], d1[2]
                inner = d2[1]
                if isinstance(inner, list) and inner and \
                        inner[0] == "=" and len(inner) == 3:
                    xl, xr = inner[1], inner[2]
                    if isinstance(xl, list) and isinstance(xr, list) and \
                            len(xl) == 3 and len(xr) == 3 and \
                            isinstance(xl[0], str) and \
                            xl[0].startswith("sel_") and \
                            xl[0][4:].isdigit() and xl[0] == xr[0]:
                        n = int(xl[0][4:])
                        K = xl[2]
                        if C(xl[1]) == C(A) and C(xr[1]) == C(B) and \
                                isinstance(K, str) and \
                                K.startswith("__w") and K[3:].isdigit():
                            sa = tsort(A)
                            if sa == "__Ary%d" % n and \
                                    tsort(B) == sa:
                                tsort(K)
                                counts["ext"] += 1
                                lemmas.setdefault("ext", []).append(
                                    (term, A, B, K))
                                return True
        raise ValueError("not an axiom instance or definition")
    except ValueError as e:
        refusals.append({"term": C(term)[:160], "reason": str(e)})
        return False


# ---------------------------------------------------------------------------
# Witness role audit
# ---------------------------------------------------------------------------

def _w_in(t, w):
    """Does bare atom w occur anywhere under t (incl. operator heads)?"""
    if isinstance(t, str):
        return t == w
    if isinstance(t, list):
        return any(_w_in(c, w) for c in t)
    return False


def _roles_ok(assert_term, w):
    """One added lemma containing w. Returns (ok, is_ext).
    Allowed: w as an index term — the sel/sto index of an L1, the I/J
    terms of an L2 (disjunct + both sel indices), or bare w as the L3
    witness K. Forbidden: inside array terms (A, B, S), store/lemma
    values (V, E), definition terms, or any non-lemma assertion.
    L2 or-lemmas legitimately use witnesses as j (the translator adds
    each witness to the index set), so that role is accepted: those
    lemmas are unconditionally valid instances of axiom 2, so the
    extra constraint cannot break the extensionality lifting argument
    — the soundness-critical freshness is 'not in the original and
    bare witness of exactly one L3 pair'."""
    sel = lambda x: (isinstance(x, str) and x.startswith("sel_")
                     and x[4:].isdigit())
    sto = lambda x: (isinstance(x, str) and x.startswith("sto_")
                     and x[4:].isdigit())
    t = assert_term
    # L1: (= (sel_N (sto_N A I V) I) E)
    if (isinstance(t, list) and t and t[0] == "=" and len(t) == 3 and
            isinstance(t[1], list) and sel(t[1][0]) and len(t[1]) == 3 and
            isinstance(t[1][1], list) and sto(t[1][1][0]) and
            len(t[1][1]) == 4 and t[1][1][0][4:] == t[1][0][4:] and
            sm.canon(t[1][2]) == sm.canon(t[1][1][2])):
        A, V, E = t[1][1][1], t[1][1][3], t[2]
        return (not _w_in(A, w) and not _w_in(V, w)
                and not _w_in(E, w)), False
    # L2: (or (= I J) (= (sel_N (sto_N B I V) J) (sel_N B J)))
    if (isinstance(t, list) and t and t[0] == "or" and len(t) == 3 and
            isinstance(t[1], list) and t[1][0] == "=" and len(t[1]) == 3 and
            isinstance(t[2], list) and t[2][0] == "=" and len(t[2]) == 3 and
            isinstance(t[2][1], list) and sel(t[2][1][0]) and
            len(t[2][1]) == 3 and
            isinstance(t[2][1][1], list) and sto(t[2][1][1][0]) and
            len(t[2][1][1]) == 4 and t[2][1][1][0][4:] == t[2][1][0][4:] and
            isinstance(t[2][2], list) and len(t[2][2]) == 3 and
            t[2][2][0] == t[2][1][0] and
            sm.canon(t[1][2]) == sm.canon(t[2][1][2]) ==
            sm.canon(t[2][2][2]) and
            sm.canon(t[2][1][1][2]) == sm.canon(t[1][1])):
        B, V = t[2][1][1][1], t[2][1][1][3]
        return (not _w_in(B, w) and not _w_in(V, w)), False
    # L3: (or (= A B) (not (= (sel_N A K) (sel_N B K)))) with K == w bare
    if (isinstance(t, list) and t and t[0] == "or" and len(t) == 3 and
            isinstance(t[1], list) and t[1][0] == "=" and len(t[1]) == 3 and
            isinstance(t[2], list) and t[2][0] == "not" and len(t[2]) == 2 and
            isinstance(t[2][1], list) and t[2][1][0] == "=" and
            len(t[2][1]) == 3 and
            isinstance(t[2][1][1], list) and sel(t[2][1][1][0]) and
            len(t[2][1][1]) == 3 and
            isinstance(t[2][1][2], list) and
            t[2][1][2][0] == t[2][1][1][0] and len(t[2][1][2]) == 3 and
            sm.canon(t[1][1]) == sm.canon(t[2][1][1][1]) and
            sm.canon(t[1][2]) == sm.canon(t[2][1][2][1]) and
            isinstance(t[2][1][1][2], str) and
            t[2][1][1][2] == t[2][1][2][2] == w):
        return (not _w_in(t[1][1], w) and not _w_in(t[1][2], w)), True
    return False, False


def audit_witnesses(orig_script, trans_script, lemmas_exp, defs, refusals):
    """Witness freshness + role audit on the __L-expanded added lemmas.
    defs is the list of (constant, rhs) defining equalities; a witness
    must not occur in any definition, in the original, or anywhere
    except as an index term of an added lemma (or the bare L3 witness).
    Returns the number of audited witnesses, or 0 on a violation."""
    orig_atoms = set()
    for a in orig_script["asserts"]:
        sm.atoms_of(a, orig_atoms)
    for (name, args, ret) in orig_script["funs"].values():
        orig_atoms.add(name)
    for (n, a) in orig_script["sorts"]:
        orig_atoms.add(n)

    tw = set()
    for a in lemmas_exp:
        for x in sm.atoms_of(a):
            if x.startswith("__w") and x[3:].isdigit():
                tw.add(x)
    for (name, args, ret) in trans_script["funs"].values():
        if name.startswith("__w") and name[3:].isdigit():
            tw.add(name)

    for l, r in defs:
        for x in sm.atoms_of(r):
            if x.startswith("__w") and x[3:].isdigit():
                refusals.append({"term": sm.canon(r)[:120],
                                 "reason": "witness %s inside the"
                                           " definition of %s" % (x, l)})
                return 0

    for w in sorted(tw):
        if w in orig_atoms:
            refusals.append({"term": w,
                             "reason": "witness %s occurs in the original"
                                        % w})
            return 0
        n_ext = 0
        for at in lemmas_exp:
            n_here = _count_occ(at, w)
            if n_here:
                ok, is_ext = _roles_ok(at, w)
                if not ok:
                    refusals.append({"term": sm.canon(at)[:160],
                                     "reason": "witness %s in a non-index"
                                               " role of a lemma" % w})
                    return 0
                if is_ext:
                    n_ext += 1
        if n_ext != 1:
            refusals.append({"term": w,
                             "reason": "witness %s is the witness of %d"
                                       " pair(s), expected exactly 1"
                                       % (w, n_ext)})
            return 0
    return len(tw)


def _count_occ(t, w):
    if isinstance(t, str):
        return 1 if t == w else 0
    return sum(_count_occ(c, w) for c in t[1:])


def _expand_L(t, lmap):
    """Substitute each __L atom with its (already-expanded) definition."""
    if isinstance(t, str):
        return lmap[t] if t in lmap else t
    if isinstance(t, list):
        return [t[0]] + [_expand_L(c, lmap) for c in t[1:]]
    return t


class _DefEq:
    """Hash-consed equality modulo the __L definitions.

    Each __L constant folds to its defining term, so id(t) is the id of
    t's fully-expanded form — computed as a shared DAG, so shared
    subterms are never duplicated (full text expansion would blow up
    exponentially on the nested shared constants). id(a) == id(b) iff
    a and b are equal once every __L is replaced by its definition.
    The definitions must be well-founded (each references only earlier
    constants) for the fold to be defined; match() verifies that."""

    def __init__(self, defs):
        self._tab = {}
        self._lid = {}
        for l, r in sorted(defs, key=lambda lr: int(lr[0][3:])):
            self._lid[l] = self._fold(r)

    def _mk(self, key):
        i = self._tab.get(key)
        if i is None:
            i = len(self._tab)
            self._tab[key] = i
        return i

    def _fold(self, t):
        if isinstance(t, str):
            if t in self._lid:
                return self._lid[t]
            return self._mk(("a", t))
        head = t[0]
        kids = tuple(self._fold(c) for c in t[1:])
        return self._mk(("f", head, kids))

    def id(self, t):
        return self._fold(t)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def match(orig_path, trans_path):
    t0 = time.perf_counter()
    res = {"accepted": True,
           "counts": {"row": 0, "other": 0, "ext": 0, "def": 0},
           "n_witnesses": 0, "refusals": [], "errors": []}
    refusals = res["refusals"]
    errors = res["errors"]
    try:
        orig = sm.parse_script(orig_path)
        trans = sm.parse_script(trans_path)
    except Exception as e:
        res["accepted"] = False
        errors.append("parse: %s" % e)
        res["seconds"] = round(time.perf_counter() - t0, 3)
        return res

    const_sorts, arr_orig, declared = original_info(orig)
    # sel_info: N -> (idx_sort, elem_sort) from the translation
    sel_info = {}
    for (name, args, ret) in trans["funs"].values():
        if isinstance(name, str) and name.startswith("sel_") and \
                name[4:].isdigit() and len(args) == 2:
            sel_info[int(name[4:])] = (args[1][1], ret)
    if not sel_info:
        res["accepted"] = False
        errors.append("no sel_N declarations in translation")
        res["seconds"] = round(time.perf_counter() - t0, 3)
        return res
    # sort_map: original array sort -> __AryN
    sort_map = {}
    for asc in arr_orig:
        I, E = asc[1], asc[2]
        cands = [n for n, (si, ee) in sel_info.items()
                 if si == I and ee == E]
        if len(cands) != 1:
            res["accepted"] = False
            errors.append("array sort %r maps to %r" % (asc, cands))
            res["seconds"] = round(time.perf_counter() - t0, 3)
            return res
        sort_map[asc] = cands[0]

    # --- declaration shape ------------------------------------------------
    if trans["logic"] != "QF_UF":
        errors.append("logic is %r, expected QF_UF" % (trans["logic"],))
    if trans["unknown"]:
        errors.append("unrecognized commands: %s"
                      % [u[:80] for u in trans["unknown"][:3]])
    tsorts = set(n for (n, a) in trans["sorts"])
    for n in declared:
        if n not in tsorts:
            errors.append("original sort %s missing" % n)
    ary = sorted(int(n[5:]) for n in tsorts
                 if n.startswith("__Ary") and n[5:].isdigit())
    if ary != list(range(len(arr_orig))):
        errors.append("__Ary sorts %s, expected 0..%d"
                      % (ary, len(arr_orig) - 1))

    tcs = {}
    for (name, args, ret) in trans["funs"].values():
        tcs[name] = (tuple((a[0], a[1]) for a in args), ret)
    idx_sorts = {v[0] for v in sel_info.values()}
    for name in list(tcs):
        sig, ret = tcs[name]
        if name.startswith("sel_") and name[4:].isdigit():
            n = int(name[4:])
            if len(sig) != 2 or sig[0][1] != "__Ary%d" % n or \
                    sig[1][1] != sel_info[n][0]:
                errors.append("sel_%d signature %s %s" % (n, sig, ret))
        elif name.startswith("sto_") and name[4:].isdigit():
            n = int(name[4:])
            if len(sig) != 3 or sig[0][1] != "__Ary%d" % n or \
                    sig[1][1] != sel_info[n][0] or \
                    sig[2][1] != sel_info[n][1]:
                errors.append("sto_%d signature %s" % (n, sig))
        elif name.startswith("__w") and name[3:].isdigit():
            if len(sig) != 0 or ret not in idx_sorts:
                errors.append("witness %s signature %s %s"
                              % (name, sig, ret))
    # witness and let-constant sorts
    wsorts, lsorts = {}, {}
    for name, (sig, ret) in tcs.items():
        if name.startswith("__w") and name[3:].isdigit():
            wsorts[name] = ret
        elif name.startswith("__L") and name[3:].isdigit():
            ok = (ret == "Bool") or (ret.startswith("__Ary") and
                                     ret[5:].isdigit()) or \
                 ret in declared
            if not ok:
                errors.append("definition constant %s has sort %s"
                              % (name, ret))
            lsorts[name] = ret

    # every original function must be declared in the translation under
    # the renamed signature; nothing else may be declared.
    expected = set()
    for (name, args, ret) in orig["funs"].values():
        ra = []
        for a in args:
            s = a[1]
            if isinstance(s, list) and s and s[0] == "Array":
                ra.append((a[0],
                           "__Ary%d" % sort_map[("Array", s[1], s[2])]))
            else:
                ra.append((a[0], s))
        rr = ret
        if isinstance(rr, list) and rr and rr[0] == "Array":
            rr = "__Ary%d" % sort_map[("Array", rr[1], rr[2])]
        expected.add((name, tuple(ra), rr))
    actual = set((n, sig, r) for n, (sig, r) in tcs.items())
    for m in sorted(expected - actual):
        errors.append("original declaration missing/misrenamed: %s"
                      % (m[0],))
    for (n, sig, r) in sorted(actual - expected):
        if not (n.startswith("sel_") or n.startswith("sto_") or
                n.startswith("__w") or n.startswith("__L")):
            errors.append("unexpected declaration %s" % n)

    tsort = make_sort_checker(tcs, sel_info, wsorts, lsorts)

    # --- assertions --------------------------------------------------------
    try:
        expanded = [sm.expand_lets(a, {}, set(const_sorts) | declared)
                    for a in orig["asserts"]]
    except Exception as e:
        res["accepted"] = False
        errors.append("original let expansion failed: %s" % e)
        res["seconds"] = round(time.perf_counter() - t0, 3)
        return res
    renamed = [rename_orig_term(a, const_sorts, sort_map) for a in expanded]

    # separate the translation's defining equalities from the rest
    defs = []
    nondefs = []
    for a in trans["asserts"]:
        if _head(a) == "=" and len(a) == 3 and isinstance(a[1], str) \
                and a[1].startswith("__L") and a[1][3:].isdigit():
            defs.append((a[1], a[2]))
        else:
            nondefs.append(a)

    # verify defs: one per constant, well-founded (each rhs references
    # only constants defined earlier), rhs sort matches the declared
    # sort. lmap maps each constant to its fully expanded definition.
    lmap = {}
    for l, r in sorted(defs, key=lambda lr: int(lr[0][3:])):
        if l in lmap:
            refusals.append({"term": l,
                             "reason": "definition constant %s defined"
                                       " more than once" % l})
            break
        used = sorted(x for x in sm.atoms_of(r)
                      if x.startswith("__L") and x[3:].isdigit())
        for u in used:
            if u not in lmap:
                refusals.append({"term": sm.canon(r)[:120],
                                 "reason": "definition %s references %s"
                                           " before it is defined"
                                           % (l, u)})
        try:
            rs = tsort(r)
        except ValueError:
            rs = None
        if rs != lsorts.get(l):
            refusals.append({"term": sm.canon(r)[:120],
                             "reason": "definition %s: rhs sort %r does"
                                       " not match declared sort %r"
                                       % (l, rs, lsorts.get(l))})
        lmap[l] = _expand_L(r, lmap)
    res["counts"]["def"] = len(lmap)

    # every __L used anywhere must be defined
    used_L = set()
    for a in trans["asserts"]:
        for x in sm.atoms_of(a):
            if x.startswith("__L") and x[3:].isdigit():
                used_L.add(x)
    for u in sorted(used_L - set(lmap)):
        refusals.append({"term": u,
                         "reason": "constant %s used but never defined"
                                    % u})

    # account for the renamed original assertions among the
    # non-definition asserts, using equality that folds __L to their
    # definitions (hash-consed, so shared subterms are not duplicated);
    # whatever is left over are the added lemmas (kept raw, with __L)
    deq = _DefEq(defs)
    by_id = {}
    for a in nondefs:
        by_id.setdefault(deq.id(a), []).append(a)
    lemmas_raw = []
    for t in renamed:
        lst = by_id.get(deq.id(t))
        if not lst:
            refusals.append({"term": C(t)[:120],
                             "reason": "renamed original assertion missing"
                                       " from translation"})
        else:
            lst.pop()
    for lst in by_id.values():
        lemmas_raw.extend(lst)

    lemmas = {}
    for t in lemmas_raw:
        classify_added(t, res["counts"], lemmas, tsort, lsorts, refusals)

    res["n_witnesses"] = audit_witnesses(
        orig, trans, lemmas_raw, defs, refusals)

    res["accepted"] = not refusals and not errors
    res["seconds"] = round(time.perf_counter() - t0, 3)
    return res

