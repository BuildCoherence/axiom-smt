#!/usr/bin/env python3
"""Well-formedness checks for the SMT-LIB scripts the generators make.

Balanced parentheses (never negative, ending at zero, over the whole
script) plus a top-level command vocabulary check: every top-level form
must be one of the commands of the QF_UF incremental subset the scripts
use.
"""
import re

COMMANDS = ("set-logic", "declare-sort", "declare-fun", "define-fun",
            "push", "pop", "assert", "check-sat", "check-sat-assuming")

COMMAND = re.compile(r"\((set-logic|declare-sort|declare-fun|define-fun|"
                     r"push|pop|assert|check-sat|check-sat-assuming)\b")


def paren_scan(text):
    """cumulative paren depth over the script, ignoring ; comments."""
    depth = 0
    out = [0]
    in_comment = False
    for c in text:
        if in_comment:
            if c == "\n":
                in_comment = False
        elif c == ";":
            in_comment = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        out.append(depth)
    return out


def top_commands(text):
    """the leading command symbol of each top-level form, in order."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if c == ";":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if c == "(":
            if depth == 0:
                match = COMMAND.match(text, i)
                if match:
                    out.append(match.group(1))
            depth += 1
        elif c == ")":
            depth -= 1
        i += 1
    return out


def check_script(text):
    """problems found (empty list: well-formed)."""
    problems = []
    depths = paren_scan(text)
    if min(depths) < 0:
        problems.append("paren depth went negative")
    if depths[-1] != 0:
        problems.append(f"unbalanced parens: ends at depth {depths[-1]}")
    commands = top_commands(text)
    if not commands:
        problems.append("no top-level command found")
    for name in commands:
        if name not in COMMANDS:
            problems.append(f"command outside the vocabulary: {name}")
    if commands and commands[0] != "set-logic":
        problems.append("first command is not set-logic")
    depth = 0
    for name in commands:
        if name == "push":
            depth += 1
        elif name == "pop":
            depth -= 1
        if depth < 0:
            problems.append("pop below depth 0")
            break
    if depth != 0:
        problems.append(f"unbalanced push/pop: ends at depth {depth}")
    return problems
