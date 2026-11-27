#!/usr/bin/env python3
"""Build the abstract form of a QF_AX fixture original.

The abstract keeps every original atom and let binding; each distinct
array sort (Array I E) becomes a fresh declared sort, select and store
become fresh declared functions of it, and (as const ...) becomes a
fresh declared constant of the sort. The output is QF_UF text plus a
role table (one line per declared array sort: its name, index sort,
element sort, and the names of its select and store).
"""
import os
import re
import sys
import reader as sm

PLAIN = re.compile(r"^[A-Za-z_][A-Za-z0-9_+\-~@%^&*=?!$.]*$")
KEYWORDS = {"and", "or", "not", "ite", "=", "distinct", "as", "const",
            "select", "store", "let", "true", "false", "Int", "Real",
            "Bool", "Array"}


def emit(t):
    if isinstance(t, str):
        if t.startswith('"') or re.match(r"^-?\d+$", t):
            return t
        if t == "=":
            return t
        if PLAIN.match(t):
            return t
        return "|" + t + "|"
    return "(" + " ".join(emit(c) for c in t) + ")"


class Builder:
    """One pass over the original forms: register array sorts in file
    order, transform the declaration and assertion forms, and emit the
    QF_UF text and the role table."""

    def __init__(self, text):
        self.forms = sm.read_sexps(text)
        self.const_types = {}
        self.orig_sorts = []
        self.status = None
        for f in self.forms:
            if isinstance(f, list) and f and f[0] == "declare-sort":
                self.orig_sorts.append(f[1])
            if isinstance(f, list) and f and f[0] == "declare-fun":
                self.const_types[f[1]] = f[3]
            if isinstance(f, list) and f and f[0] == "set-info" and \
                    len(f) >= 3 and f[1] == ":status":
                self.status = f[2]
        self.names = {}
        self.sel = {}
        self.sto = {}
        self.sort_forms = {}
        self.consts = {}
        self._env = {}
    def reg_sort(self, form):
        key = sm.canon(form)
        if key not in self.names:
            n = len(self.names)
            self.names[key] = "A%d" % n
            self.sel[key] = "sel_%d" % n
            self.sto[key] = "sto_%d" % n
            self.sort_forms[key] = form
        return self.names[key]

    def _reg_walk(self, term):
        if isinstance(term, list):
            if term and term[0] == "Array" and len(term) == 3:
                self.reg_sort(list(term))
            for c in term:
                self._reg_walk(c)
        return term

    def _sort_key(self, term):
        """Canonical key of the array sort of a term, or None. Let-bound
        names resolve through the current let environment."""
        if isinstance(term, str):
            if term in self._env:
                return self._sort_key(self._env[term])
            t = self.const_types.get(term)
            if isinstance(t, list) and t and t[0] == "Array":
                return sm.canon(t)
            return None
        if not isinstance(term, list) or not term:
            return None
        h = term[0]
        if isinstance(h, str) and h in self.const_types:
            t = self.const_types[h]
            if isinstance(t, list) and t and t[0] == "Array":
                return sm.canon(t)
        if h == "store" and len(term) == 4:
            return self._sort_key(term[1])
        if h == "ite" and len(term) == 4:
            return self._sort_key(term[2])
        if len(term) == 2 and isinstance(term[0], list) and \
                term[0][0] == "as" and len(term[0]) == 3 and \
                term[0][1] == "const":
            return sm.canon(term[0][2])
        return None

    def _reg_const(self, type_term):
        name = self.xform(type_term)
        for c, n in self.consts.items():
            if n == name:
                return c
        c = "K_%d" % len(self.consts)
        self.consts[c] = name
        return c

    def _const_walk(self, term):
        if isinstance(term, list):
            if len(term) == 2 and isinstance(term[0], list) and \
                    term[0][0] == "as" and len(term[0]) == 3 and \
                    term[0][1] == "const":
                self._reg_const(term[0][2])
            for c in term:
                self._const_walk(c)
        return term

    def xform(self, term):
        if isinstance(term, str):
            return term
        if not term:
            return []
        h = term[0]
        if h == "Array" and len(term) == 3:
            return self.reg_sort(list(term))
        if h in ("select", "store") and \
                len(term) == (3 if h == "select" else 4):
            key = self._sort_key(term[1])
            if key is None:
                raise ValueError("%s of non-array %r" % (h, term[1]))
            fn = self.sel[key] if h == "select" else self.sto[key]
            return [fn] + [self.xform(c) for c in term[1:]]
        if len(term) == 2 and isinstance(term[0], list) and \
                term[0][0] == "as" and len(term[0]) == 3 and \
                term[0][1] == "const":
            return self._reg_const(term[0][2])
        if h == "let" and len(term) == 3 and isinstance(term[1], list):
            saved = self._env
            self._env = dict(saved)
            for b in term[1]:
                if isinstance(b, list) and len(b) == 2 and \
                        isinstance(b[0], str):
                    self._env[b[0]] = b[1]
            out = ["let", [[b[0], self.xform(b[1])]
                           for b in term[1]
                           if isinstance(b, list) and len(b) == 2],
                   self.xform(term[2])]
            self._env = saved
            return out
        return [self.xform(c) for c in term]

    def build(self):
        for f in self.forms:
            self._reg_walk(f)
            self._const_walk(f)
        known = set(self.orig_sorts) | set(self.const_types)
        clash = (set(self.names.values()) | set(self.sel.values()) |
                 set(self.sto.values()) | set(self.consts)) & known
        if clash:
            raise ValueError("name clash %r" % clash)
        out = ["(set-info :smt-lib-version 2.6)", "(set-logic QF_UF)"]
        if self.status:
            out.append("(set-info :status %s)" % self.status)
        for s in self.orig_sorts:
            out.append("(declare-sort %s 0)" % s)
        for k in self.sort_forms:
            out.append("(declare-sort %s 0)" % self.names[k])
        for f in self.forms:
            if isinstance(f, list) and f and f[0] == "declare-fun" and \
                    isinstance(f[1], str):
                name, args, ret = f[1], f[2], f[3]
                if isinstance(args, list):
                    args_s = " ".join(emit(self.xform(a)) for a in args)
                else:
                    args_s = ""
                out.append("(declare-fun %s (%s) %s)"
                           % (name, args_s, emit(self.xform(ret))))
        for k in self.sort_forms:
            form = self.sort_forms[k]
            I = emit(self.xform(form[1]))
            E = emit(self.xform(form[2]))
            n = self.names[k]
            out.append("(declare-fun %s (%s %s) %s)" % (self.sel[k], n,
                                                       I, E))
            out.append("(declare-fun %s (%s %s %s) %s)" %
                       (self.sto[k], n, I, E, n))
        for c in sorted(self.consts, key=lambda c: int(c[2:])):
            out.append("(declare-fun %s () %s)" % (c, self.consts[c]))
        for f in self.forms:
            if isinstance(f, list) and f and f[0] == "assert":
                out.append("(assert %s)" % emit(self.xform(f[1])))
        out.append("(check-sat)")
        out.append("(exit)")
        roles = []
        for k in self.sort_forms:
            form = self.sort_forms[k]
            I = emit(self.xform(form[1]))
            E = emit(self.xform(form[2]))
            roles.append("%s\t%s\t%s\t%s\t%s" % (self.names[k], I, E,
                                                 self.sel[k],
                                                 self.sto[k]))
        return "\n".join(out) + "\n", "\n".join(roles) + "\n"


def main(argv):
    if len(argv) != 3:
        print("usage: gen_abstract.py orig <outdir>", file=sys.stderr)
        return 1
    text = open(argv[1]).read()
    abst, roles = Builder(text).build()
    os.makedirs(argv[2], exist_ok=True)
    base = os.path.basename(argv[1])
    if base.endswith(".smt2"):
        base = base[:-5]
    with open(os.path.join(argv[2], base + ".smt2"), "w") as f:
        f.write(abst)
    with open(os.path.join(argv[2], base + ".roles"), "w") as f:
        f.write(roles)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
