#!/usr/bin/env python3
"""Minimal SMT-LIB 2.6 reader for QF_AX/QF_UF scripts.

Written from the SMT-LIB 2.6 reference only. Atoms: symbols, |quoted|,
"double-quoted strings", integers. Terms are nested lists with a string head;
atoms are strings. No external code is shared with any other tool.
"""

import re

_PLAIN = re.compile(r"^[A-Za-z0-9_+\-~@%^&*=?!$.]+$")


def atom_str(x):
    """Print one atom so the reader takes it back in unchanged: plain
    symbols stay bare, everything else (whitespace, newlines, the
    empty string) is |quoted|."""
    s = str(x)
    if _PLAIN.match(s):
        return s
    return "|" + s.replace("|", "||") + "|"


def write_sexp(form):
    """Print one parsed form back to SMT-LIB text."""
    if isinstance(form, list):
        return "(" + " ".join(write_sexp(c) for c in form) + ")"
    return atom_str(form)

class ParseError(ValueError):
    pass


def _tokenize(text):
    toks = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c == "(":
            toks.append("(")
            i += 1
        elif c == ")":
            toks.append(")")
            i += 1
        elif c == "|":
            j = text.find("|", i + 1)
            if j < 0:
                raise ParseError("unterminated |...|")
            toks.append(text[i + 1:j])
            i = j + 1
        elif c == '"':
            j = i + 1
            buf = []
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                else:
                    buf.append(text[j])
                    j += 1
            if j >= n:
                raise ParseError("unterminated string")
            toks.append('"' + "".join(buf) + '"')
            i = j + 1
        else:
            j = i
            while j < n and text[j] not in " \t\r\n();|\"":
                j += 1
            toks.append(text[i:j])
            i = j
    return toks


def read_sexps(text):
    """Parse the complete text into a list of top-level sexpr forms.
    A top-level '(' opens one form whose elements run to the matching
    ')'; bare tokens are atoms.  Explicit-stack, so arbitrarily deep
    nesting does not exhaust the interpreter's recursion limit."""
    toks = _tokenize(text)
    n = len(toks)
    i = 0
    out = []
    stack = []
    while i < n:
        t = toks[i]
        i += 1
        if t == "(":
            stack.append([])
        elif t == ")":
            if not stack:
                raise ParseError("unbalanced ')'")
            val = stack.pop()
            if not stack:
                out.append(val)
            else:
                stack[-1].append(val)
        elif not stack:
            out.append(t)
        else:
            stack[-1].append(t)
    if stack:
        raise ParseError("unbalanced '('")
    return out


def canon(term):
    if isinstance(term, list):
        return "(" + " ".join(canon(c) for c in term) + ")"
    return str(term)


def atoms_of(term, acc=None):
    """Collect atom symbols under the term. acc may be a list or a set;
    operator heads are included."""
    if acc is None:
        acc = []
    add = acc.add if hasattr(acc, "add") else acc.append

    def go(t):
        if isinstance(t, list):
            if t and isinstance(t[0], str):
                add(t[0])
            for c in t[1:]:
                go(c)
        elif isinstance(t, str) and not t.startswith('"'):
            add(t)

    go(term)
    return acc


def expand_lets(term, env, declared, depth=0):
    """Expand lets with SMT-LIB parallel binding semantics: every binding
    expression is evaluated in the environment of the let, not with
    siblings in scope. Raises ParseError on name shadowing a declaration
    or on duplicate bindings."""
    if depth > 500:
        raise ParseError("let nesting too deep")
    if isinstance(term, list) and term and term[0] == "let" and len(term) >= 3:
        pairs = term[1]
        if not isinstance(pairs, list) or len(pairs) == 0:
            raise ParseError("bad let binding list")
        for pr in pairs:
            if not (isinstance(pr, list) and len(pr) == 2):
                raise ParseError("bad let binding %r" % (pr,))
            nm = pr[0]
            if not isinstance(nm, str):
                raise ParseError("let binding name not an atom")
            if nm in env:
                raise ParseError("duplicate let binding %s" % nm)
            if nm in declared:
                raise ParseError("let binding shadows declaration %s" % nm)
        newenv = dict(env)
        for pr in pairs:
            newenv[pr[0]] = expand_lets(pr[1], env, declared, depth + 1)
        return expand_lets(term[2], newenv, declared, depth + 1)
    if isinstance(term, list):
        return [term[0]] + [expand_lets(c, env, declared, depth + 1)
                            for c in term[1:]]
    if isinstance(term, str) and term in env:
        return env[term]
    return term


def parse_script(path):
    """Return a dict: logic, sorts {(name, arity)},
    funs {(name, argforms, retform)}, asserts [term], model lines.
    Only commands of the selected profile are accepted."""
    with open(path) as f:
        forms = read_sexps(f.read())
    logic = None
    sorts = {}
    funs = {}
    asserts = []
    unknown = []
    for form in forms:
        if not (isinstance(form, list) and form and isinstance(form[0], str)):
            if form == "check-sat" or form == "get-model" or form == "exit":
                continue
            unknown.append(canon(form))
            continue
        h = form[0]
        if h == "set-logic":
            logic = form[1]
        elif h in ("set-info", "set-option", "get-option", "get-info"):
            pass
        elif h == "declare-sort":
            sorts[(form[1], form[2])] = None
        elif h == "declare-fun":
            raw = form[2]
            if not isinstance(raw, list):
                raw = [raw]
            if raw and isinstance(raw[0], list):
                args = [[a[0], a[1]] for a in raw]
            else:
                args = [["x%d" % k, s] for k, s in enumerate(raw)]
            key = (form[1], tuple((a[0], a[1]) for a in args),
                   canon(form[3]))
            funs[key] = (form[1], args, form[3])
        elif h == "declare-const":
            funs[(form[1], (), canon(form[2]))] = (form[1], [], form[2])
        elif h == "assert":
            term = form[1]
            if isinstance(term, list) and term and term[0] == "!" and \
                    len(term) == 3:
                term = term[1]
            asserts.append(term)
        elif h in ("check-sat", "exit", "get-model"):
            pass
        else:
            unknown.append(canon(form))
    return {"logic": logic, "sorts": sorts, "funs": funs,
            "asserts": asserts, "unknown": unknown}
