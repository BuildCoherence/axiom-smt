#!/usr/bin/env python3
"""Scope-replay transformation for SMT-LIB scripts.

Splits an SMT-LIB script into top-level commands, identifies the maximal
level-1 scope blocks -- a (push 1) at depth 0 through its matching (pop 1),
kept intact including any nested push/pop -- that contain at least one
(check-sat), and emits a transformed script under one of three variants:

  GAP1  s_1 s_2 s_1 s_3 s_2 s_4 s_3 ...
        scope k is replayed once, right after scope k+1 (k = 1..n-1).
  GAP2  s_1 s_2 s_3 s_1 s_4 s_2 s_5 s_3 ...
        scope k is replayed once, right after scope k+2 (k = 1..n-2).
  REV   s_1 s_2 ... s_n s_n s_{n-1} ... s_1
        all scopes once in order, then all of them again in reverse order.

Everything outside the scope blocks (the preamble, the runs of level-0
commands between blocks, the postamble) stays in place and in order; only
the scope blocks are duplicated. A scope block is self-contained (its
declarations / define-funs are made and used inside its own push/pop), so
re-emitting it verbatim later is well-formed: level-0 declarations only
accumulate (never removed) and level-1 blocks are siblings (never open at
the same time). A replayed scope may therefore see more level-0 standing
asserts than its first occurrence had; the fresh re-solve arm answers that
exact prefix, so the replayed checks keep the correct expectation. The map
records, per replay, whether the standing-assert set changed.

Outputs per script: the transformed script, and a JSON map
   transformed check index (1-based)
        -> {scope: <0-based scope id>, occ: "first"|"replay",
            changed_standing: null(first)|bool, scope_orig_first_check: <int>}

The transformation is deterministic: the same input script and variant give
the same script and map bytes.

Usage:
  replay_scopes.py --variant GAP1 --corpus-root DIR --rel R1 [--rel R2 ...]
                   --out DIR
  replay_scopes.py --plan FILE --corpus-root DIR --out DIR
     (plan lines: variant<TAB>rel)
writes <out>/<variant>/<rel> and <out>/map/<variant>/<rel>.map.json.
"""
import argparse
import json
from pathlib import Path


def top_forms(text):
    """Split SMT-LIB text into top-level forms (robust to ; comments, "strings",
    |symbols|, matching parens). Same rule the driver's breadth_top_forms uses."""
    forms = []
    b = text
    i = 0
    depth = 0
    start = 0
    n = len(b)
    while i < n:
        c = b[i]
        if c == ";":
            while i < n and b[i] != "\n":
                i += 1
        elif c == '"':
            i += 1
            while i < n and b[i] != '"':
                if b[i] == "\\":
                    i += 1
                i += 1
            i += 1
        elif c == "|":
            i += 1
            while i < n and b[i] != "|":
                i += 1
            i += 1
        elif c == "(":
            if depth == 0:
                start = i
            depth += 1
            i += 1
        elif c == ")":
            depth -= 1
            i += 1
            if depth == 0:
                forms.append(b[start:i])
        else:
            i += 1
    return forms


def kind(f):
    t = f.lstrip()
    if t.startswith("(push"):
        return "push"
    if t.startswith("(pop"):
        return "pop"
    if t.startswith("(check-sat"):
        return "check"
    if t.startswith("(assert"):
        return "assert"
    return "other"


def count_checks(a):
    return sum(1 for f in a if kind(f) == "check")


def find_scopes(forms):
    """blocks: list of (start, end) inclusive index ranges for every level-1
    push..pop block. has_nested: True if any level-1 block holds a nested
    (depth>=2) push."""
    blocks = []
    in_block = False
    bstart = None
    depth = 0
    has_nested = False
    for i, f in enumerate(forms):
        k = kind(f)
        if k == "push":
            if depth == 0:
                in_block = True
                bstart = i
            depth += 1
            if depth >= 2:
                has_nested = True
        elif k == "pop":
            depth -= 1
            if depth == 0 and in_block:
                blocks.append((bstart, i))
                in_block = False
    if depth != 0:
        raise ValueError(f"unbalanced push/pop: ends at depth {depth}")
    return blocks, has_nested


def l0_count(ghost):
    """Number of (assert ...) commands at depth 0 within a list of forms."""
    depth = 0
    n = 0
    for f in ghost:
        k = kind(f)
        if k == "push":
            depth += 1
        elif k == "pop":
            depth -= 1
        elif k == "assert" and depth == 0:
            n += 1
    return n


def segment(forms, blocks):
    """Split forms into ordered segments. A level-1 block is a scope iff it
    holds >=1 check-sat; blocks without checks are absorbed into the gap.
    Returns (segments, scope_blocks) where each segment is
    ("gap", [forms]) or ("scope", scope_id, [forms]) and scope_blocks maps
    scope_id -> (start, end)."""
    is_scope = {}
    for a, b in blocks:
        if count_checks(forms[a:b + 1]) >= 1:
            is_scope[a] = b
    segments = []
    scope_blocks = {}
    i = 0
    gap = []
    sid = 0

    def flush():
        nonlocal gap
        if gap:
            segments.append(("gap", list(gap)))
            gap = []

    while i < len(forms):
        if i in is_scope:
            flush()
            b = is_scope[i]
            scope_blocks[sid] = (i, b)
            segments.append(("scope", sid, list(forms[i:b + 1])))
            sid += 1
            i = b + 1
        else:
            gap.append(forms[i])
            i += 1
    flush()
    return segments, scope_blocks


def replays_after(variant, k):
    """map first-occurrence scope id -> list of scope ids to replay right after
    it, producing the requested variant's scope sequence."""
    m = {}
    if variant == "GAP1":
        for i in range(0, k - 1):
            m.setdefault(i + 1, []).append(i)
    elif variant == "GAP2":
        for i in range(0, k - 2):
            m.setdefault(i + 2, []).append(i)
    elif variant == "REV":
        if k:
            m.setdefault(k - 1, []).extend(list(range(k - 1, -1, -1)))
    else:
        raise ValueError(f"unknown variant {variant}")
    return m


def transform_one(variant, text, map_path, out_path):
    forms = top_forms(text)
    blocks, has_nested = find_scopes(forms)
    segments, scope_blocks = segment(forms, blocks)
    n_scopes = len(scope_blocks)

    # gap-before per scope (the single gap segment immediately before it)
    gap_before = {}
    pre = []
    trailing = []
    for seg in segments:
        if seg[0] == "scope":
            gap_before[seg[1]] = list(pre)
            pre = []
        else:
            if not pre:
                pre = list(seg[1])
    # the gap after the last scope is everything still in `pre` (no more scopes)
    trailing = pre

    # level-0 assert baseline strictly before each scope (original order)
    baseline = {}
    running_orig = 0
    for seg in segments:
        if seg[0] == "gap":
            running_orig += l0_count(seg[1])
        else:
            baseline[seg[1]] = running_orig

    # 1-based index of the first check inside each scope (original)
    scope_starts = {a for a, _ in scope_blocks.values()}
    checks_before = {}
    cc = 0
    for i, f in enumerate(forms):
        if kind(f) == "check":
            cc += 1
        if i in scope_starts:
            checks_before[i] = cc
    scope_first_check = {sid: checks_before.get(a, 0) + 1
                         for sid, (a, b) in scope_blocks.items()}

    ra = replays_after(variant, n_scopes)
    output = []
    check_index = 0
    check_map = {}
    n_replays = 0
    n_changed = 0
    running = 0
    def emit_block(sid, occ):
        nonlocal running, check_index, n_replays, n_changed
        a, b = scope_blocks[sid]
        for f in forms[a:b + 1]:
            if kind(f) == "check":
                check_index += 1
                ch = None if occ == "first" else (running != baseline[sid])
                if occ == "replay" and ch:
                    n_changed += 1
                check_map[str(check_index)] = {
                    "scope": sid,
                    "occ": occ,
                    "changed_standing": ch,
                    "scope_orig_first_check": scope_first_check[sid],
                }
            output.append(f)
        if occ == "replay":
            n_replays += 1

    for sid in range(n_scopes):
        g = gap_before.get(sid, [])
        running += l0_count(g)
        output.extend(g)
        emit_block(sid, "first")
        for rsid in ra.get(sid, []):
            emit_block(rsid, "replay")
    output.extend(trailing)

    out_text = "\n".join(output) + "\n"
    # well-formedness check
    vforms = top_forms(out_text)
    vp = sum(1 for f in vforms if kind(f) == "push")
    vq = sum(1 for f in vforms if kind(f) == "pop")
    if vp != vq:
        raise ValueError("transformed script unbalanced push/pop")
    # depth never negative
    d = 0
    for f in vforms:
        if kind(f) == "push":
            d += 1
        elif kind(f) == "pop":
            d -= 1
        if d < 0:
            raise ValueError("transformed script: depth went negative")

    stats = {
        "variant": variant,
        "n_scopes": n_scopes,
        "has_nested": has_nested,
        "orig_checks": count_checks(forms),
        "trans_checks": check_index,
        "n_replays": n_replays,
        "n_replays_changed_standing": n_changed,
        "n_push": vp,
        "n_pop": vq,
    }
    with open(map_path, "w") as f:
        json.dump({"stats": stats, "map": check_map}, f)
    with open(out_path, "w") as f:
        f.write(out_text)
    return stats



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=("GAP1", "GAP2", "REV"),
                        help="the replay variant, with --rel")
    parser.add_argument("--plan",
                        help="plan file, lines variant<TAB>rel")
    parser.add_argument("--corpus-root", required=True,
                        help="the root the rel paths name into")
    parser.add_argument("--rel", action="append", default=[],
                        help="a corpus rel path; repeatable")
    parser.add_argument("--out", required=True,
                        help="output root; writes <variant>/<rel> and "
                             "map/<variant>/<rel>.map.json")
    args = parser.parse_args()
    pairs = []
    if args.plan:
        for line in open(args.plan):
            line = line.rstrip("\n")
            if line:
                pairs.append(tuple(line.split("\t")))
    if args.variant:
        pairs.extend((args.variant, rel) for rel in args.rel)
    if not pairs:
        parser.error("give --plan, or --variant with at least one --rel")
    out = Path(args.out)
    for variant, rel in pairs:
        text = (Path(args.corpus_root) / rel).read_text(errors="replace")
        script = out / variant / rel
        script.parent.mkdir(parents=True, exist_ok=True)
        map_path = out / "map" / variant / (rel + ".map.json")
        map_path.parent.mkdir(parents=True, exist_ok=True)
        transform_one(variant, text, str(map_path), str(script))
    print(f"transformed {len(pairs)} scripts into {out}")


if __name__ == "__main__":
    main()
