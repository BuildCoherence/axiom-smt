"""The seeded declaration groups of the datatype reference tool and the problems over them."""

from dt_reference_common import GROUP_SIZE, N_GROUPS, SEED


def _ctor_str(name, fields):
    if not fields:
        return "(%s)" % name
    return "(%s %s)" % (name, " ".join("(%s %s)" % (fn, s) for fn, s in fields))


def _dt_decl(sort, ctors):
    return "(declare-datatype %s (%s))" % (sort, " ".join(_ctor_str(c, f) for c, f in ctors))


class Group:
    def __init__(self, index, kind, params):
        self.index = index
        self.kind = kind
        self.params = params
        self.sorts = []
        self.datatypes = []
        self.constants = []
        self.declarations = []


def build_groups(n=N_GROUPS):
    groups = []
    state = SEED

    def rnd():
        nonlocal state
        state = (state * 1103515245 + 12345) % (2 ** 31)
        return state

    for i in range(n):
        rnd()
        sort = "S%d" % (i % 3)
        if i < 8:
            k = 2 + (i % 4)
            names = ["e%d" % j for j in range(k)]
            g = Group(i, "enum", k)
            g.datatypes = [("E%d" % i, [(nm, []) for nm in names])]
            g.constants = [("c%d" % j, "E%d" % i) for j in range(k + 1)]
        elif i < 16:
            g = Group(i, "record", None)
            g.sorts = [(sort, 0)]
            g.datatypes = [("R%d" % i, [("mk", [("a", sort), ("b", "Bool"), ("c", sort)])])]
            g.constants = [("a%d" % j, sort) for j in range(2)] + \
                          [("b%d" % j, "R%d" % i) for j in range(2)]
        elif i < 24:
            g = Group(i, "list", None)
            g.sorts = [(sort, 0)]
            ls = "L%d" % i
            g.datatypes = [(ls, [("Nil", []), ("Cons", [("f0", sort), ("f1", ls)])])]
            g.constants = [("x%d" % j, sort) for j in range(2)] + \
                          [("l%d" % j, ls) for j in range(3)]
        elif i < 30:
            g = Group(i, "tree", None)
            g.sorts = [(sort, 0)]
            ts = "T%d" % i
            g.datatypes = [(ts, [("Leaf", []), ("Node", [("f0", sort), ("f1", ts), ("f2", ts)])])]
            g.constants = [("y%d" % j, sort) for j in range(2)] + \
                          [("t%d" % j, ts) for j in range(2)]
        elif i < 34:
            g = Group(i, "mutual", None)
            g.sorts = [(sort, 0)]
            a = "A%d" % i
            b = "B%d" % i
            g.datatypes = [(a, [("a0", []), ("aB", [("f0", b)])]),
                           (b, [("b0", []), ("bA", [("f0", a)])])]
            g.constants = [("p%d" % j, a) for j in range(2)] + \
                          [("q%d" % j, b) for j in range(2)]
        elif i < 38:
            g = Group(i, "param", None)
            g.sorts = [(sort, 0)]
            p = "P%d" % i
            q = "Q%d" % i
            g.datatypes = [(p, [("PNil", []), ("PCons", [("f0", "Bool"), ("f1", p)])]),
                           (q, [("QNil", []), ("QCons", [("f0", sort), ("f1", q)])])]
            g.constants = [("c%d" % j, sort) for j in range(2)] + \
                          [("cp%d" % j, p) for j in range(2)] + \
                          [("cq%d" % j, q) for j in range(2)]
        else:
            g = Group(i, "declfield", None)
            g.sorts = [(sort, 0)]
            g.datatypes = [("D%d" % i, [("wrap", [("f0", sort)])])]
            g.constants = [("z%d" % j, sort) for j in range(2)] + \
                          [("w%d" % j, "D%d" % i) for j in range(2)]
        groups.append(g)
    return groups


def group_smt2(g, logic="QF_DT"):
    lines = ["(set-logic %s)" % logic]
    for s in g.sorts:
        lines.append("(declare-sort %s 0)" % s[0])
    if g.kind == "mutual":
        (s1, c1), (s2, c2) = g.datatypes
        lines.append("(declare-datatypes ((%s 0) (%s 0)) ((%s) (%s)))" % (
            s1, s2,
            " ".join(_ctor_str(c, f) for c, f in c1),
            " ".join(_ctor_str(c, f) for c, f in c2)))
    else:
        for sort, ctors in g.datatypes:
            lines.append(_dt_decl(sort, ctors))
    for name, sort in g.constants:
        lines.append("(declare-const %s %s)" % (name, sort))
    for decl in g.declarations:
        lines.append(decl)
    return "\n".join(lines) + "\n"


def _dt_sorts_map(g):
    return {sort: ctors for sort, ctors in g.datatypes}


def problems_for(g, index):
    rows = []

    def add(row, logic, body, expected):
        rows.append((row, logic, body, expected))

    dtm = _dt_sorts_map(g)
    consts = list(g.constants)
    dt_sort_names = set(dtm.keys())

    def dt_consts(sort):
        return [n for n, s in consts if s == sort]

    def other_consts():
        return [n for n, s in consts if s not in dt_sort_names]

    if g.kind == "list":
        ls = list(dt_sort_names)[0]
        ctors = dtm[ls]
        cons = [c for c, f in ctors if f][0]
        nilc = [c for c, f in ctors if not f][0]
        x0, x1 = other_consts()[0], other_consts()[1]
        l0, l1, l2 = dt_consts(ls)[0], dt_consts(ls)[1], dt_consts(ls)[2]
        for i, (a, b) in enumerate([(x0, x1), (x0, x0), (x1, x0)]):
            add("%s-ctorclash%d" % (g.index, i), "QF_DT",
                "(assert (not (= (%s %s %s) (%s %s %s))))\n" % (cons, a, l0, cons, b, l1), None)
        add("%s-inj-sat" % g.index, "QF_DT",
            "(assert (= (%s %s %s) (%s %s %s)))\n" % (cons, x0, l0, cons, x0, l1), None)
        add("%s-inj-unsat" % g.index, "QF_DT",
            "(assert (= (%s %s %s) (%s %s %s))) (assert (not (= %s %s))) (assert (not (= %s %s)))\n"
            % (cons, x0, l0, cons, x1, l1, x0, x1, l0, l1), "unsat")
        add("%s-sel-wrong-sat" % g.index, "QF_DT",
            "(assert (= (f0 %s) %s))\n" % (l0, x0), None)
        add("%s-sel-wrong-unsat" % g.index, "QF_DT",
            "(assert (= (f0 %s) %s)) (assert (= (f0 %s) %s)) (assert (not (= %s %s)))\n"
            % (l0, x0, l0, x1, x0, x1), "unsat")
        add("%s-ite" % g.index, "QF_DT",
            "(assert (= (ite (= %s (%s %s %s)) %s %s) %s))\n" % (l0, cons, x0, l1, l0, l1, l2), None)
        add("%s-eq" % g.index, "QF_DT", "(assert (= %s %s))\n" % (l0, l1), None)
        add("%s-neq" % g.index, "QF_DT", "(assert (not (= %s %s)))\n" % (l0, l1), None)
        add("%s-acyc-1" % g.index, "QF_DT",
            "(assert (= %s (%s %s %s)))\n" % (l0, cons, x0, l0), "unsat")
        add("%s-acyc-2" % g.index, "QF_DT",
            "(assert (= %s (%s %s (%s %s %s))))\n" % (l0, cons, x0, cons, x1, l0), "unsat")
        add("%s-uf" % g.index, "QF_UFDT",
            "(declare-fun uf%s (%s) %s)\n(assert (= (uf%s %s) %s))\n" % (index, ls, ls, index, l0, l1), None)
        add("%s-tester-sat" % g.index, "QF_DT",
            "(assert ((_ is %s) %s))\n" % (cons, l0), None)
        add("%s-tester-not-sat" % g.index, "QF_DT",
            "(assert (not ((_ is %s) %s)))\n" % (cons, l0), None)
        add("%s-tester-unsat" % g.index, "QF_DT",
            "(assert ((_ is %s) %s)) (assert ((_ is %s) %s))\n"
            % (nilc, l0, cons, l0), "unsat")
        add("%s-match-sat" % g.index, "QF_DT",
            "(assert (= (match %s (((%s h t) %s) (z %s))) %s))\n"
            % (l0, cons, l0, l1, l1), None)
        add("%s-match-first-unsat" % g.index, "QF_DT",
            "(assert ((_ is %s) %s)) (assert (= (match %s (((%s h t) %s) (z %s))) %s))"
            " (assert (not (= %s %s)))\n"
            % (cons, l0, l0, cons, l0, l1, l1, l0, l1), "unsat")
        add("%s-match-catch-sat" % g.index, "QF_DT",
            "(assert (= (match %s ((z %s))) %s))\n" % (l0, l1, l1), None)
    elif g.kind == "enum":
        sort = list(dtm.keys())[0]
        ctors = [c for c, f in dtm[sort]]
        cs = dt_consts(sort)
        k = len(ctors)
        if len(cs) > k:
            add("%s-distinct-unsat" % g.index, "QF_DT",
                "(assert (distinct %s))\n" % " ".join(cs[:k + 1]), "unsat")
        add("%s-distinct-sat" % g.index, "QF_DT",
            "(assert (distinct %s))\n" % " ".join(cs[:k]), None)
        add("%s-eq" % g.index, "QF_DT", "(assert (= %s %s))\n" % (cs[0], cs[1]), None)
        add("%s-neq" % g.index, "QF_DT", "(assert (not (= %s %s)))\n" % (cs[0], cs[1]), None)
        add("%s-inj-unsat" % g.index, "QF_DT",
            "(assert (= %s %s)) (assert (not (= %s %s)))\n"
            % (ctors[0], ctors[0], ctors[0], ctors[1]), "unsat")
        add("%s-uf" % g.index, "QF_UFDT",
            "(declare-fun uf%s (%s) %s)\n(assert (= (uf%s %s) %s))\n"
            % (index, sort, sort, index, cs[0], cs[1]), None)
    elif g.kind == "mutual":
        (sa, ca), (sb, cb) = g.datatypes
        cs = dt_consts(sa)
        qs = dt_consts(sb)
        a0 = [c for c, f in ca if not f][0]
        b0 = [c for c, f in cb if not f][0]
        aB = [c for c, f in ca if f][0]
        bA = [c for c, f in cb if f][0]
        add("%s-eq" % g.index, "QF_DT", "(assert (= %s %s))\n" % (cs[0], cs[1]), None)
        add("%s-neq" % g.index, "QF_DT", "(assert (not (= %s %s)))\n" % (cs[0], cs[1]), None)
        add("%s-mutacyc" % g.index, "QF_DT",
            "(assert (= %s (%s (%s %s))))\n" % (cs[0], aB, bA, cs[0]), "unsat")
        add("%s-mutacyc-sat" % g.index, "QF_DT",
            "(assert (= %s (%s (%s %s))))\n" % (cs[0], aB, bA, a0), None)
        add("%s-mutacyc-2" % g.index, "QF_DT",
            "(assert (= %s (%s (%s (%s (%s %s))))))\n"
            % (cs[0], aB, bA, aB, bA, cs[0]), "unsat")
        add("%s-mutacyc-sat2" % g.index, "QF_DT",
            "(assert (= %s (%s (%s %s))))\n" % (qs[0], bA, aB, b0), None)
        add("%s-uf" % g.index, "QF_UFDT",
            "(declare-fun uf%s (%s) %s)\n(assert (= (uf%s %s) %s))\n"
            % (index, sa, sa, index, cs[0], cs[1]), None)
    else:
        sort = list(dtm.keys())[0]
        ctors = [c for c, f in dtm[sort]]
        cs = dt_consts(sort)
        others = other_consts()
        if not cs:
            cs = [n for n, s in consts]
        if len(ctors) == 1:
            c0 = ctors[0]
            fields = dtm[sort][0][1]
            if len(fields) == 1 and len(others) >= 2:
                add("%s-inj" % g.index, "QF_DT",
                    "(assert (= (%s %s) (%s %s)))\n" % (c0, others[0], c0, others[1]), None)
                add("%s-inj-unsat" % g.index, "QF_DT",
                    "(assert (= (%s %s) (%s %s))) (assert (not (= %s %s)))\n"
                    % (c0, others[0], c0, others[1], others[0], others[1]), "unsat")
            add("%s-eq" % g.index, "QF_DT",
                "(assert (= %s %s))\n" % (cs[0], cs[1] if len(cs) > 1 else cs[0]), None)
        else:
            add("%s-eq" % g.index, "QF_DT",
                "(assert (= %s %s))\n" % (cs[0], cs[1] if len(cs) > 1 else cs[0]), None)
            add("%s-neq" % g.index, "QF_DT",
                "(assert (not (= %s %s)))\n" % (cs[0], cs[1] if len(cs) > 1 else cs[0]), None)
        add("%s-uf" % g.index, "QF_UFDT",
            "(declare-fun uf%s (%s) %s)\n(assert (= (uf%s %s) %s))\n"
            % (index, sort, sort, index, cs[0], cs[1] if len(cs) > 1 else cs[0]), None)
    pad = 0
    while len(rows) < GROUP_SIZE:
        pad += 1
        a = consts[(pad * 3) % len(consts)][0]
        b = consts[(pad * 3 + 1) % len(consts)][0]
        same = consts[(pad * 3) % len(consts)][1] == consts[(pad * 3 + 1) % len(consts)][1]
        rhs = b if same else a
        add("%s-pad%d" % (g.index, pad), "QF_DT", "(assert (= %s %s))\n" % (a, rhs), None)
    return rows
