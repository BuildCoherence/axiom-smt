#!/usr/bin/env python3
"""Seeded UF/BV problems and lexical complete-model write-back."""

import argparse
import hashlib
import json
import os
import random
from dataclasses import dataclass
from pathlib import Path

from bv_lower_evidence import bounded, reference
from fuzz_qf_uf import TOKEN

SEED = 0x75666276
WIDTHS = [1, 2, 3, 4, 8, 16, 32, 63, 64, 65, 128, 256, 512, 1024, 1152]
FAMILIES = ["unary", "mixed", "nested", "predicate", "bool-argument",
            "independent-symbols", "defined-body", "narrow-arithmetic", "let", "permuted"]


@dataclass
class Form:
    start: int
    end: int
    items: list


@dataclass
class Atom:
    start: int
    end: int
    text: str


def forms(text):
    """Read forms with original spans; comments and quoted text never become commands."""
    stack, output, position = [], [], 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if match is None:
            raise ValueError(f"invalid SMT-LIB token at offset {position}")
        position = match.end()
        token = match.group(1)
        if token is None:
            continue
        start = match.start(1)
        if token == "(":
            stack.append((start, []))
        elif token == ")":
            if not stack:
                raise ValueError(f"unbalanced closing parenthesis at offset {start}")
            begin, items = stack.pop()
            node = Form(begin, position, items)
            (stack[-1][1] if stack else output).append(node)
        else:
            if not stack:
                raise ValueError(f"top-level atom at offset {start}")
            stack[-1][1].append(Atom(start, position, token))
    if stack:
        raise ValueError("unterminated SMT-LIB form")
    return output


def symbol(node):
    if not isinstance(node, Atom) or node.text.startswith('"'):
        raise ValueError("expected a symbol")
    return node.text[1:-1] if node.text.startswith("|") else node.text


def head(form):
    return symbol(form.items[0]) if form.items else ""


def sort_key(node):
    if isinstance(node, Atom):
        if symbol(node) == "Bool":
            return ("Bool",)
    elif len(node.items) == 3 and [symbol(item) for item in node.items[:2]] == ["_", "BitVec"]:
        width = symbol(node.items[2])
        if width.isdecimal() and int(width) > 0:
            return ("BitVec", int(width))
    raise ValueError("model write-back admits only Bool and positive-width BitVec sorts")


def declaration_signature(form):
    command = head(form)
    if command == "declare-const" and len(form.items) == 3:
        return symbol(form.items[1]), (), sort_key(form.items[2])
    if command == "declare-fun" and len(form.items) == 4 and isinstance(form.items[2], Form):
        return symbol(form.items[1]), tuple(sort_key(item) for item in form.items[2].items), sort_key(form.items[3])
    raise ValueError("malformed declared function or constant")


def definition_signature(form):
    if head(form) != "define-fun" or len(form.items) != 5 or not isinstance(form.items[2], Form):
        raise ValueError("model must contain complete define-fun forms")
    arguments, names = [], set()
    for parameter in form.items[2].items:
        if not isinstance(parameter, Form) or len(parameter.items) != 2:
            raise ValueError("malformed model formal parameter")
        name = symbol(parameter.items[0])
        if name in names:
            raise ValueError("duplicate model formal parameter")
        names.add(name)
        arguments.append(sort_key(parameter.items[1]))
    return symbol(form.items[1]), tuple(arguments), sort_key(form.items[3])


def model_forms(model):
    parsed = forms(model)
    if len(parsed) == 1 and parsed[0].items:
        wrapper = parsed[0]
        if isinstance(wrapper.items[0], Form):
            parsed = wrapper.items
        elif head(wrapper) == "model":
            parsed = wrapper.items[1:]
    if any(not isinstance(form, Form) for form in parsed):
        raise ValueError("invalid model wrapper")
    return parsed


def declaration_comments(text, form):
    position, comments = form.start, []
    while position < form.end:
        match = TOKEN.match(text, position)
        if match.group(1) is None and match.group().startswith(";"):
            comments.append(match.group() + "\n")
        position = match.end()
    return "".join(comments)


def bind_model(script, model):
    """Replace original declarations with exact-signature complete model definitions."""
    parsed = forms(script)
    checks = [form for form in parsed if head(form) == "check-sat"]
    if len(checks) != 1 or len(checks[0].items) != 1:
        raise ValueError("model write-back requires exactly one live check-sat")
    forbidden = {"push", "pop", "reset", "reset-assertions", "check-sat-assuming"}
    if any(head(form) in forbidden for form in parsed):
        raise ValueError("model write-back requires a non-incremental query")
    declared = {}
    for form in parsed:
        if head(form) in {"declare-fun", "declare-const"}:
            name, arguments, result = declaration_signature(form)
            if name in declared:
                raise ValueError(f"duplicate declaration: {name}")
            declared[name] = (form, arguments, result)
    definitions = {}
    for form in model_forms(model):
        name, arguments, result = definition_signature(form)
        if name in definitions:
            raise ValueError(f"duplicate model definition: {name}")
        if name not in declared:
            raise ValueError(f"model defines an undeclared symbol: {name}")
        _, expected_arguments, expected_result = declared[name]
        if (arguments, result) != (expected_arguments, expected_result):
            raise ValueError(f"model signature differs from declaration: {name}")
        definitions[name] = model[form.start:form.end]
    missing = set(declared) - set(definitions)
    if missing:
        raise ValueError("missing model definitions: " + ", ".join(sorted(missing)))
    edits = sorted((form.start, form.end, declaration_comments(script, form) + definitions[name])
                   for name, (form, _, _) in declared.items())
    chunks, start = [], 0
    for begin, end, replacement in edits:
        chunks.extend([script[start:begin], replacement])
        start = end
    chunks.append(script[start:])
    return "".join(chunks)


def declared_status(script):
    status = None
    for form in forms(script):
        if head(form) == "set-info" and len(form.items) == 3 and symbol(form.items[1]) == ":status":
            status = symbol(form.items[2])
            if status not in {"sat", "unsat", "unknown"}:
                raise ValueError("invalid declared status")
    return status


def literal(value, width):
    return f"(_ bv{value % (1 << width)} {width})"


def bv_sort(width):
    return f"(_ BitVec {width})"


def identity(term, width, rng):
    for _ in range(rng.randrange(1, 6)):
        operation = rng.choice(["bvadd", "bvsub", "bvxor", "bvor", "bvshl", "bvlshr", "bvand"])
        value = (1 << width) - 1 if operation == "bvand" else 0
        term = f"({operation} {term} {literal(value, width)})"
    return term


def problem(index, seed, width, family, expected_sat):
    rng = random.Random(f"{seed}:{index}")
    other_width = rng.choice([1, 3, 8, 65])
    output_width = rng.choice([1, 8, width])
    x, y = rng.getrandbits(width), rng.getrandbits(other_width)
    output = rng.getrandbits(output_width)
    flag = bool(rng.getrandbits(1))
    f = "|function with spaces|" if index % 7 == 0 else "f"
    declarations = [f"(declare-const x {bv_sort(width)})",
                    f"(declare-const y {bv_sort(other_width)})", "(declare-const flag Bool)"]
    assertions = [f"(assert (= x {literal(x, width)}))", f"(assert (= y {literal(y, other_width)}))",
                  f"(assert (= flag {'true' if flag else 'false'}))"]
    same = identity("x", width, rng)
    result_sort = bv_sort(output_width)
    extra = []
    if family in {"unary", "defined-body", "let"}:
        declarations.append(f"(declare-fun {f} ({bv_sort(width)}) {result_sort})")
        first, second = f"({f} x)", f"({f} {same})"
        if family == "defined-body":
            extra.append(f"(define-fun alias ((p {bv_sort(width)})) {result_sort} ({f} (bvadd p {literal(0, width)})))")
            second = "(alias x)"
        elif family == "let":
            second = f"(let ((p x) (q {same})) (let ((p q) (q p)) ({f} p)))"
    elif family == "mixed":
        declarations.append(f"(declare-fun {f} (Bool {bv_sort(width)} {bv_sort(other_width)}) {result_sort})")
        first = f"({f} flag x y)"
        second = f"({f} (not (not flag)) {same} (bvxor y {literal(0, other_width)}))"
    elif family == "nested":
        declarations.extend([f"(declare-fun g ({bv_sort(width)}) {bv_sort(width)})",
                             f"(declare-fun {f} ({bv_sort(width)}) {result_sort})"])
        first, second = f"({f} (g x))", f"({f} (g {same}))"
    elif family == "predicate":
        declarations.append(f"(declare-fun {f} ({bv_sort(width)}) Bool)")
        first, second = f"({f} x)", f"({f} {same})"
        assertions.extend([f"(assert (= {first} true))", f"(assert (= {second} {'true' if expected_sat else 'false'}))"])
    elif family == "bool-argument":
        declarations.append(f"(declare-fun {f} (Bool) {result_sort})")
        first, second = f"({f} flag)", f"({f} (not (not flag)))"
    elif family == "independent-symbols":
        declarations.extend([f"(declare-fun {f} ({bv_sort(width)}) {result_sort})",
                             f"(declare-fun g ({bv_sort(width)}) {result_sort})"])
        first, second = f"({f} x)", "(g x)"
        if expected_sat:
            assertions.extend([f"(assert (= {first} {literal(output, output_width)}))",
                               f"(assert (= {second} {literal(output ^ 1, output_width)}))"])
        else:
            assertions.extend([f"(assert (= {first} {second}))", f"(assert (distinct {second} ({f} {same})))"])
    elif family == "narrow-arithmetic":
        narrow = min(width, 16)
        operand = "x" if narrow == width else f"((_ extract {narrow - 1} 0) x)"
        declarations.append(f"(declare-fun {f} ({bv_sort(narrow)}) {result_sort})")
        first = f"({f} (bvmul {operand} {literal(1, narrow)}))"
        second = f"({f} (bvudiv {operand} {literal(1, narrow)}))"
    elif family == "permuted":
        declarations.append(f"(declare-fun {f} ({bv_sort(width)} {bv_sort(width)}) {result_sort})")
        first, second = f"({f} x {same})", f"({f} {same} x)"
    else:
        raise ValueError("unknown generated family")
    if family not in {"predicate", "independent-symbols"}:
        assertions.extend([f"(assert (= {first} {literal(output, output_width)}))",
                           f"(assert (= {second} {literal(output if expected_sat else output ^ 1, output_width)}))"])
    status = "sat" if expected_sat else "unsat"
    script = "\n".join(["(set-logic QF_UFBV)", f"(set-info :status {status})",
                          f'; seed {seed} case {index}; fake (check-sat)',
                          '(set-info :source "quoted (check-sat) ""text""")',
                          *declarations, *extra, *assertions, "(check-sat)", ""])
    return {"index": index, "script": script, "family": family, "width": width,
            "other_width": other_width, "output_width": output_width, "expected_hint": status,
            "assertions": len(assertions)}


def generate_problems(count=2000, seed=SEED, widths=None):
    widths = WIDTHS if widths is None else list(widths)
    if count < 1 or not widths or any(width < 1 for width in widths):
        raise ValueError("count and all widths must be positive")
    return [problem(index, seed, widths[(index // (2 * len(FAMILIES))) % len(widths)],
                    FAMILIES[(index // 2) % len(FAMILIES)], index % 2 == 0)
            for index in range(count)]


def generate(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    widths = args.widths or WIDTHS
    rows = generate_problems(args.count, args.seed, widths)
    manifest = {"seed": args.seed, "count": args.count, "widths": widths, "rows": []}
    paths = []
    for row in rows:
        path = directory / f"problem-{row['index']:06d}.smt2"
        path.write_text(row["script"])
        paths.append(str(path))
        manifest["rows"].append({key: value for key, value in row.items() if key != "script"}
                                | {"path": str(path), "sha256": hashlib.sha256(row["script"].encode()).hexdigest()})
    (directory / "problems.paths").write_text("".join(path + "\n" for path in paths))
    (directory / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"seed": args.seed, "count": len(rows), "widths": widths, "manifest": str(directory / "manifest.json")}))


def solver_paths(args):
    paths = {name: getattr(args, name) or os.environ.get("AXIOM_BENCH_" + name.upper()) for name in ["cvc5", "z3"]}
    if not all(paths.values()):
        raise ValueError("supply both reference solvers with --cvc5/--z3 or AXIOM_BENCH_CVC5/Z3")
    return paths


def confirm_model(args):
    directory = Path(args.output).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    bound = bind_model(Path(args.query).read_text(), Path(args.model).read_text())
    (directory / "bound.smt2").write_text(bound)
    results = {name: reference(binary, name, bound, directory / name) for name, binary in solver_paths(args).items()}
    summary = {"query": str(Path(args.query).resolve()), "model": str(Path(args.model).resolve()),
               "confirmed": all(result["answer"] == "sat" for result in results.values()), "solvers": results}
    (directory / "model-results.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))
    if not summary["confirmed"]:
        raise RuntimeError("model confirmation failed; bound query and solver outputs retained")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    generated = modes.add_parser("generate")
    generated.add_argument("--output", required=True)
    generated.add_argument("--count", type=int, default=2000)
    generated.add_argument("--seed", type=lambda text: int(text, 0), default=SEED)
    generated.add_argument("--widths", type=lambda text: [int(item) for item in text.split(",")])
    writeback = modes.add_parser("writeback")
    writeback.add_argument("--query", required=True)
    writeback.add_argument("--model", required=True)
    writeback.add_argument("--output", required=True)
    confirmation = modes.add_parser("confirm-model")
    confirmation.add_argument("--query", required=True)
    confirmation.add_argument("--model", required=True)
    confirmation.add_argument("--output", required=True)
    confirmation.add_argument("--cvc5")
    confirmation.add_argument("--z3")
    args = parser.parse_args()
    if args.mode == "generate":
        generate(args)
    elif args.mode == "writeback":
        Path(args.output).write_text(bind_model(Path(args.query).read_text(), Path(args.model).read_text()))
    else:
        confirm_model(args)


if __name__ == "__main__":
    main()
