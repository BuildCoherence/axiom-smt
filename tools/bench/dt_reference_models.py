"""Conversion of the reference solvers' get-model text into the evaluator's model format."""

import re


def _split_args(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and ch in " \n\t":
            if cur.strip():
                out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out



def _symbols(text):
    """The bare symbol tokens of a term, paren-aware."""
    out, cur = [], ""
    for ch in text:
        if ch.isspace() or ch in "()":
            if cur:
                out.append(cur)
                cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def _define_fun_bodies(model_text):
    """Every define-fun in a get-model output, as (name, ret_sort, body, arg,
    arg_sort). `arg` is None for a constant, "?" when the arity is not one,
    else the argument's name (with any solver suffix stripped)."""
    i, n = 0, len(model_text)
    while True:
        j = model_text.find("(define-fun", i)
        if j < 0:
            return
        k = j
        depth = 0
        while k < n:
            if model_text[k] == "(":
                depth += 1
            elif model_text[k] == ")":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        full = model_text[j + len("(define-fun"):k]
        m = re.match(r"\s*([A-Za-z0-9_!]+)\s+", full)
        if not m:
            i = k + 1
            continue
        name = m.group(1)
        rest = full[m.end():]
        if not rest.startswith("("):
            i = k + 1
            continue
        a, depth = 0, 0
        while a < len(rest):
            if rest[a] == "(":
                depth += 1
            elif rest[a] == ")":
                depth -= 1
                if depth == 0:
                    break
            a += 1
        args_inner = rest[1:a]
        tparts = rest[a + 1:].strip().split(None, 1)
        if len(tparts) < 2:
            i = k + 1
            continue
        ret_sort, body = tparts
        arg, arg_sort = None, None
        s = args_inner.strip()
        if s:
            bm = re.fullmatch(r"\(\s*(\S+)\s+(\S+)\s*\)", s)
            if bm:
                arg = bm.group(1)
                arg_sort = bm.group(2)
            else:
                arg = "?"
        yield name, ret_sort, body, arg, arg_sort
        i = k + 1


_UNRESOLVED = object()


def _body_value(text, model, dtm, uninterp_map, known=None):
    """A model-text term to its value JSON. None when the term does not name a
    value (arity mismatch, unknown head); _UNRESOLVED when it names a constant
    the model defines but has not resolved yet."""
    text = text.strip()
    if text == "true":
        return {"bool": True}
    if text == "false":
        return {"bool": False}
    if text.startswith("(as ") and text.endswith(")"):
        name = text[4:-1].strip().split()[0]
        if name not in uninterp_map:
            uninterp_map[name] = len(uninterp_map)
        return {"uninterp": {"ordinal": uninterp_map[name]}}
    if text in model:
        return model[text]
    if re.fullmatch(r"[A-Za-z@][A-Za-z0-9@._!\-]*", text):
        for sort, ctors in dtm.items():
            for i, (c, f) in enumerate(ctors):
                if c == text and not f:
                    return {"ctor": i, "fields": [], "sort": sort}
        if known is not None and text in known:
            return _UNRESOLVED
        if text not in uninterp_map:
            uninterp_map[text] = len(uninterp_map)
        return {"uninterp": {"ordinal": uninterp_map[text]}}
    if text.startswith("(") and text.endswith(")"):
        inner = text[1:-1]
        parts = inner.split(None, 1)
        head = parts[0]
        rest = parts[1].strip() if len(parts) > 1 else ""
        for sort, ctors in dtm.items():
            for i, (c, f) in enumerate(ctors):
                if c == head:
                    args = _split_args(rest) if rest else []
                    if len(args) != len(f):
                        return None
                    fields = []
                    for a in args:
                        v = _body_value(a, model, dtm, uninterp_map, known)
                        if v in (None, _UNRESOLVED):
                            return v
                        fields.append(v)
                    return {"ctor": i, "sort": sort, "fields": fields}
    return None


def _convert_function_body(body, arg_name, model, dtm, uninterp_map):
    """A one-argument function body to {"default": value, "rows": [...]}, or
    None. The accepted shape: an ite chain whose conditions are
    `(= arg value)`, with a final branch free of the argument as the default."""
    rows = []
    cur = body.strip()
    for _ in range(1000):
        if arg_name not in _symbols(cur):
            default = _body_value(cur, model, dtm, uninterp_map)
            if default is None:
                return None
            return {"default": default, "rows": rows}
        if not (cur.startswith("(ite") and cur.endswith(")")):
            return None
        parts = _split_args(cur[1:-1].strip())
        if len(parts) != 4 or parts[0] != "ite":
            return None
        cond = parts[1].strip()
        if not (cond.startswith("(=") and cond.endswith(")")):
            return None
        a, b = _split_eq(cond)
        if not ((a == arg_name and b != arg_name) or (b == arg_name and a != arg_name)):
            return None
        value = _body_value(b if a == arg_name else a, model, dtm, uninterp_map)
        result = _body_value(parts[2], model, dtm, uninterp_map)
        if value is None or result is None:
            return None
        rows.append({"argument": value, "result": result})
        cur = parts[3].strip()
    return None


def _extract_models(model_text, dtm, declared):
    defs = list(_define_fun_bodies(model_text))
    known = set(name for name, _r, _b, _a, _s in defs)
    consts, uninterp_map, function_tables, unconverted = {}, {}, {}, []
    pending = [(name, body) for name, _r, body, arg, _s in defs if arg is None]
    while pending:
        progressed, nxt = False, []
        for name, body in pending:
            v = _body_value(body, consts, dtm, uninterp_map, known)
            if v is _UNRESOLVED:
                nxt.append((name, body))
            elif v is None:
                unconverted.append({"name": name,
                                    "reason": "constant body does not name a value"})
            else:
                consts[name] = v
                progressed = True
        if not progressed and nxt:
            for name, body in nxt:
                unconverted.append({"name": name,
                                    "reason": "constant body references an unresolved constant"})
            break
        pending = nxt
    for name, _r, body, arg, _s in defs:
        if arg is None or name in consts:
            continue
        if arg == "?":
            unconverted.append({"name": name, "reason": "arity is not one"})
        elif name not in declared:
            unconverted.append({"name": name, "reason": "not a declared function"})
        else:
            table = _convert_function_body(body, arg, consts, dtm, uninterp_map)
            if table is None:
                unconverted.append({"name": name,
                                    "reason": "body is not an ite chain over the argument"})
            else:
                function_tables[name] = table
    return consts, uninterp_map, function_tables, unconverted


def _split_two(s):
    depth, cur, out, done = 0, "", [], False
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if depth == 0 and ch == " " and not done and cur.strip():
            out.append(cur.strip())
            cur = ""
            done = True
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out[0], out[1]


def _split_eq(text):
    inner = text[1:-1].strip()
    rest = inner[1:].strip()
    return _split_two(rest)
