#!/usr/bin/env python3
"""Classify one SMT-LIB source's lexical form, declared logic and command profile without solving."""

from pathlib import Path
import re
import subprocess

DETAIL_HEADS = {b"set-logic", b"set-info", b"set-option", b"declare-sort", b"define-sort", b"push", b"pop"}
DETAIL_BYTES = 4096
VALIDATOR_VALID, VALIDATOR_LIMIT, VALIDATOR_PARSE, VALIDATOR_TYPING = 0, 2, 3, 4
OUTSIDE_LOGIC_DIAGNOSTICS = ("Error Unbound identifier", "Error Quantified expressions are forbidden by the logic")
ILL_TYPED_DIAGNOSTICS = ("but was expected to be of type",)
SPECIAL = re.compile(rb'[()";|]')
SYMBOL = re.compile(rb"[ \t\r\n]*([^ \t\r\n()\";|]+)")
QUANTIFIER = re.compile(rb"\([ \t\r\n]*(?:forall|exists)(?=[ \t\r\n(])")
EMPTY_SORT_PARAMETERS = re.compile(rb"\(\s*define-sort\s+[^\s()]+\s*\(\s*\)")


def axis(value, *reasons):
    return {"class": value, "reasons": list(reasons)}


def scan_source(data, limit):
    """Exact top-level command scan of at most `limit` bytes; never interprets terms."""
    truncated = len(data) > limit
    view = data[:limit] if truncated else data
    heads, details = [], {}
    quantifier = False
    depth, mode, pending, start, offset = 0, None, False, 0, 0

    def malformed(reason):
        return {"lexical": "malformed", "reason": reason, "heads": heads, "details": details,
                "quantifier": quantifier, "scanned": len(view)}

    for line in view.split(b"\n"):
        if (mode is None and not pending and depth > 0 and b'"' not in line
                and b"|" not in line and b";" not in line):
            closes = line.count(b")")
            if depth > closes:
                depth += line.count(b"(") - closes
                if not quantifier and (b"forall" in line or b"exists" in line):
                    quantifier = QUANTIFIER.search(line) is not None
                offset += len(line) + 1
                continue
        pos = 0
        while pos < len(line):
            if mode is not None:
                close = line.find(b'"' if mode == "string" else b"|", pos)
                if close < 0:
                    break
                mode, pos = None, close + 1
                continue
            found = SPECIAL.search(line, pos)
            stop = found.start() if found else len(line)
            segment = line[pos:stop].split()
            if pending and segment:
                heads.append(segment[0])
                pending = False
            elif depth == 0 and segment:
                return malformed(f"top-level atom at byte {offset + pos}")
            if not found:
                break
            char = found.group()
            if char == b";":
                break
            if pending:
                return malformed(f"command without a head symbol at byte {offset + stop}")
            if char in (b'"', b"|"):
                if depth == 0:
                    return malformed(f"top-level atom at byte {offset + stop}")
                mode = "string" if char == b'"' else "quoted"
            elif char == b"(":
                if depth == 0:
                    start = offset + stop
                    head = SYMBOL.match(line, stop + 1)
                    if head:
                        heads.append(head.group(1))
                    elif line[stop + 1:].strip() and not line[stop + 1:].lstrip().startswith(b";"):
                        return malformed(f"command without a head symbol at byte {start}")
                    else:
                        pending = True
                elif not quantifier and QUANTIFIER.match(line, stop):
                    quantifier = True
                depth += 1
            else:
                depth -= 1
                if depth < 0:
                    return malformed(f"unbalanced ')' at byte {offset + stop}")
                if depth == 0 and heads and heads[-1] in DETAIL_HEADS:
                    end = offset + stop + 1
                    if end - start <= DETAIL_BYTES:
                        details[len(heads) - 1] = view[start:end]
            pos = stop + 1
        offset += len(line) + 1
    if truncated:
        return {"lexical": "truncated", "reason": f"scan budget of {limit} bytes exhausted",
                "heads": heads, "details": details, "quantifier": quantifier, "scanned": len(view)}
    if mode is not None:
        return malformed("unterminated string literal" if mode == "string" else "unterminated quoted symbol")
    if depth or pending:
        return malformed("unbalanced '(' at end of input")
    return {"lexical": "ok", "reason": None, "heads": heads, "details": details,
            "quantifier": quantifier, "scanned": len(view)}


def detail_tokens(scan, index):
    text = scan["details"].get(index)
    return None if text is None else text[1:-1].split()


def declared_value(scan, head, key=None):
    values = []
    for index, name in enumerate(scan["heads"]):
        if name != head:
            continue
        tokens = detail_tokens(scan, index)
        if tokens and key is None and len(tokens) == 2:
            values.append(tokens[1].decode("utf-8", "replace"))
        elif tokens and key is not None and len(tokens) == 3 and tokens[1] == key:
            values.append(tokens[2].decode("utf-8", "replace"))
    return values


def lexical_validity(scan, logic):
    if scan["lexical"] == "malformed":
        return "malformed", scan["reason"]
    declared = declared_value(scan, b"set-logic")
    effective = declared[0] if declared else logic
    if effective.startswith("QF_") and scan["quantifier"]:
        return "outside-declared-logic", f"quantifier in quantifier-free logic {effective}"
    return None, scan["reason"] or "lexically well formed"


def source_validity(scan, logic, verdict=(None, "independent validator not run")):
    """Combine the lexical scan and the pinned Dolmen verdict; disagreement stays unadjudicated."""
    lexical, lexical_reason = lexical_validity(scan, logic)
    validated, validator_reason = verdict
    reasons = [lexical_reason, validator_reason]
    declared = declared_value(scan, b"set-logic")
    if declared and declared[0] != logic:
        reasons.append(f"declared logic {declared[0]} differs from release logic {logic}")
    if lexical and validated and lexical != validated:
        return axis("unadjudicated", "independent readers disagree", *reasons)
    if lexical or validated:
        return axis(lexical or validated, *reasons)
    return axis("unadjudicated", *reasons)


def run_validator(validator, path, budgets, relaxed):
    argv = [validator, "--strict=true", "--color=never", f"--time={budgets['validator_seconds']}s",
            f"--size={budgets['validator_memory']}"]
    argv += ["--force-smtlib2-logic=ALL"] if relaxed else []
    try:
        result = subprocess.run([*argv, str(path)], stdin=subprocess.DEVNULL, capture_output=True,
                                timeout=budgets["validator_seconds"] + 10)
    except subprocess.TimeoutExpired:
        return None, "validator wall limit"
    lines = [line for line in result.stderr.decode("utf-8", "replace").splitlines()
             if "Error" in line or "Warning" in line]
    return result.returncode, (lines[0].strip()[:200] if lines else "")


def validate_source(validator, data, size, budgets, scratch):
    """Pinned competition Dolmen: typecheck under the declared logic, then under ALL to find a missing theory.

    Only diagnostics qualified on fixtures decide a class; any other diagnostic stays unadjudicated.
    """
    if size > budgets["validator_bytes"]:
        return None, f"input exceeds the {budgets['validator_bytes']}-byte validator budget"
    path = Path(scratch) / "source.smt2"
    path.write_bytes(data)
    try:
        code, message = run_validator(validator, path, budgets, False)
        if code == VALIDATOR_VALID:
            return "valid", "Dolmen typechecks the input under its declared logic"
        if code == VALIDATOR_PARSE:
            return "malformed", f"Dolmen parse error: {message}"
        if code != VALIDATOR_TYPING:
            return None, ("Dolmen limit reached" if code == VALIDATOR_LIMIT
                          else f"Dolmen exit {code} {message}".strip())
        if any(text in message for text in ILL_TYPED_DIAGNOSTICS):
            return "malformed", f"Dolmen sort error under the declared logic: {message}"
        relaxed, relaxed_message = run_validator(validator, path, budgets, True)
        if relaxed == VALIDATOR_VALID and message.startswith(OUTSIDE_LOGIC_DIAGNOSTICS):
            return "outside-declared-logic", f"Dolmen typechecks only outside the declared logic: {message}"
        return None, f"unqualified Dolmen diagnostic (exit {relaxed} under ALL): {message or relaxed_message}"
    finally:
        path.unlink()


def command_profile(scan, collection, logic, profile):
    if scan["lexical"] != "ok":
        return axis("unadjudicated", f"lexical scan {scan['lexical']}"), 0
    spec = profile["profiles"][collection]
    allowed = set(profile["commands"])
    suffix = set(profile["result_dependent"])
    outside, unknown, suffix_count, checks, logic_at = [], [], 0, 0, None
    heads = [head.decode("utf-8", "replace") for head in scan["heads"]]
    for index, head in enumerate(heads):
        tokens = detail_tokens(scan, index)
        if head in suffix:
            if checks:
                suffix_count += 1
            else:
                outside.append(f"{head} before any check-sat")
            continue
        if head not in allowed:
            outside.append(f"command {head} outside the profile")
            continue
        if logic_at is None and head not in ("set-info", "set-option", "set-logic"):
            outside.append(f"{head} before set-logic")
        if head in DETAIL_HEADS_TEXT and head != "set-info" and tokens is None:
            unknown.append(f"{head} longer than {DETAIL_BYTES} bytes")
        elif head == "set-logic":
            if logic_at is not None:
                outside.append("second set-logic")
            logic_at = index
        elif head == "set-option" and [token.decode() for token in tokens[1:]] not in profile["options"]:
            outside.append("set-option outside the profile")
        elif head == "declare-sort" and (len(tokens) != 3 or tokens[2] != b"0"):
            outside.append("declare-sort with nonzero arity")
        elif head == "define-sort" and not EMPTY_SORT_PARAMETERS.match(scan["details"][index]):
            outside.append("define-sort with parameters")
        elif head in ("push", "pop") and (not spec["push_pop"] or tokens[1:] != [b"1"]):
            outside.append(f"{head} outside the profile")
        elif head in profile["datatype_commands"] and "DT" not in logic:
            outside.append(f"{head} in a logic without datatypes")
        elif head == "check-sat":
            checks += 1
        elif head == "exit" and index != len(heads) - 1:
            outside.append("exit before the last command")
    if logic_at is None:
        outside.append("no set-logic")
    if spec["check_sat"] == "exactly-one" and checks != 1:
        outside.append(f"{checks} check-sat commands where exactly one is required")
    if spec["check_sat"] == "one-or-more" and checks < 1:
        outside.append("no check-sat command")
    if spec["exit_required"] and (not heads or heads[-1] != "exit"):
        outside.append("missing final exit")
    if outside:
        return axis("outside", *outside), suffix_count
    if unknown:
        return axis("unadjudicated", *unknown), suffix_count
    return axis("fits"), suffix_count


DETAIL_HEADS_TEXT = {head.decode() for head in DETAIL_HEADS}
