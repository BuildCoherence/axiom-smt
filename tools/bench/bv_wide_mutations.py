#!/usr/bin/env python3
"""Plant path faults, require a named behavioral failure, and restore exact bytes."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from bv_lower_evidence import SOLVER_SECONDS, bounded
from bv_lower_mutations import replace_once

COMPOSE = "crates/axiom-smt/src/engine/bv_compose.rs"
WIDE = "crates/axiom-smt/src/engine/bv_compose/wide.rs"
PREFIX = "engine::bv_compose::wide_tests::"
ADMISSION_PREFIX = "engine::bv_compose::admission_plants::"
ADMISSIONS = (
    ("bvnot", "admitted_not"),
    ("bvand", "admitted_and"),
    ("bvor", "admitted_or"),
    ("bvxor", "admitted_xor"),
    ("bvnand", "admitted_nand"),
    ("bvnor", "admitted_nor"),
    ("bvxnor", "admitted_xnor"),
    ("concat", "admitted_concat"),
    ("extract", "admitted_extract"),
    ("repeat", "admitted_repeat"),
    ("zero_extend", "admitted_zero_extend"),
    ("sign_extend", "admitted_sign_extend"),
    ("rotate_left", "admitted_rotate_left"),
    ("rotate_right", "admitted_rotate_right"),
    ("bvcomp", "admitted_comp"),
    ("bvneg", "admitted_negate"),
    ("bvudiv", "admitted_udiv"),
    ("bvurem", "admitted_urem"),
    ("bvsdiv", "admitted_sdiv"),
    ("bvsrem", "admitted_srem"),
    ("bvsmod", "admitted_smod"),
    ("ite", "admitted_word_ite"),
    ("bvsdivo", "admitted_wide_sdivo"),
)


def stop(source):
    start = source.index("    for node in problem.nodes() {")
    end = source.index("        operation_name", start)
    before = source[start:end]
    return source[:start] + replace_once(before, "control.poll().map_err(ComposeError::Stopped)?;", "let _ = control;") + source[end:]


def shift(source):
    start = source.index("        IrKind::BitVector(BvKind::Shl) => {")
    end = source.index("        IrKind::BitVector(BvKind::LShr) => {", start)
    before = source[start:end]
    after = before.replace("word(nodes, args[0])", "word(nodes, exchanged)")
    after = after.replace("word(nodes, args[1])", "word(nodes, args[0])")
    after = after.replace("word(nodes, exchanged)", "word(nodes, args[1])")
    return source[:start] + after + source[end:]


def host_word(source):
    start = source.index("fn exact_word(")
    end = source.index("fn value(", start)
    return source[:start] + """fn exact_word(width: u32, bits: &[bool]) -> independent::Word {
    let value = bits.iter().take(64).enumerate().fold(0u64, |value, (index, &bit)| value | (u64::from(bit) << index));
    independent::Word::from_int(width, Integer::from(value))
}

""" + source[end:]


def output_inverter(source, operator):
    needle = "        .map(|bit| result.bit(bit))"
    condition = f'bit == 0 && operation_name(kind, id)? == Some("{operator}")'
    if operator == "ite":
        condition += " && width.is_some()"
    replacement = f"        .map(|bit| {{ let edge = result.bit(bit); Ok(if {condition} {{ edge.negate() }} else {{ edge }}) }})"
    source = replace_once(source, needle, replacement)
    return replace_once(source, "        .collect())\n}\n\nfn indexed_wire_ref", "        .collect::<Result<Vec<_>, ComposeError>>()?)\n}\n\nfn indexed_wire_ref")


def missing_circuit(source):
    start = source.index("    let mut operations = Vec::new();")
    return source[:start] + replace_once(source[start:], "        let source = projection(&manifest.nodes, node.id)?;",
                                         '        if operator == "bvudiv" { continue; }\n        let source = projection(&manifest.nodes, node.id)?;')


def model_flip(source):
    return replace_once(source, "    let candidate = Candidate { nodes };", """    let mut candidate = Candidate { nodes };
    if let Some(operation) = compiled.operations.iter().find(|operation| operation.operator == "bvudiv") {
        candidate.nodes.iter_mut().find(|node| node.source == operation.source).unwrap().bits[0] ^= true;
    }""")


def graph_gate(source):
    return replace_once(source, "        wires,\n        identities,", """        wires: {
            if let Some(BitWire::And(_, right)) = wires.iter_mut().find(|wire| matches!(wire, BitWire::And(_, _))) {
                right.negated = !right.negated;
            }
            wires
        },
        identities,""")


def admission_alterations():
    return [
        ("invert-output-" + operator, COMPOSE, ADMISSION_PREFIX + test,
         lambda source, operator=operator: output_inverter(source, operator))
        for operator, test in ADMISSIONS
    ] + [
        ("admitted-without-circuit", COMPOSE, ADMISSION_PREFIX + "admitted_udiv", missing_circuit),
        ("model-one-bit-flipped", COMPOSE, ADMISSION_PREFIX + "admitted_udiv", model_flip),
        ("circuit-one-gate-changed", COMPOSE, ADMISSION_PREFIX + "admitted_and", graph_gate),
    ]


def alterations():
    return [
        ("skip-wide-compare", COMPOSE, PREFIX + "wide_compare_rejects_changed_result",
         lambda source: replace_once(source, "        let record = bv_record(operation)?;", "        if operation.width > 4 { checked += 1; continue; }\n        let record = bv_record(operation)?;")),
        ("ignore-compare-budget", COMPOSE, PREFIX + "compare_budget_is_typed",
         lambda source: replace_once(source, "compiled.limits.compare_work,", "usize::MAX,")),
        ("ignore-compile-stop", COMPOSE, PREFIX + "compile_loop_polls_before_the_next_kind", stop),
        ("shift-operands-exchanged", COMPOSE, PREFIX + "shifts_and_models_are_checked_by_the_evaluator", shift),
        ("decode-wrong-edge", COMPOSE, PREFIX + "wide_model_roundtrips_every_bit",
         lambda source: replace_once(source, "        for &edge in &node.edges {", "        for (index, &edge) in node.edges.iter().enumerate() {\n            let edge = if node.width == Some(65) { node.edges[(index + 1) % node.edges.len()] } else { edge };")),
        ("wide-value-through-host-word", WIDE, PREFIX + "wide_model_roundtrips_every_bit", host_word),
        ("retain-width-five-bound", "crates/axiom-smt/src/engine/ir/bv.rs", PREFIX + "width_five_uses_compare",
         lambda source: replace_once(source, "            let width = self.bv_sort_width(view.sort)?;\n            Some(width)", "            let width = self.bv_sort_width(view.sort)?;\n            if width.get() > 4 { return Err(BvError::UnsupportedWidth(width.get())); }\n            Some(width)")),
        ("division-wrong-circuit", COMPOSE, ADMISSION_PREFIX + "admitted_udiv",
         lambda source: output_inverter(source, "bvudiv")),
        ("record-result-one-bit-short", COMPOSE, PREFIX + "width_five_uses_compare",
         lambda source: replace_once(source, "            result: source\n                .edges\n                .iter()", "            result: source\n                .edges\n                .iter().skip(1)")),
        ("accept-model-without-evaluator", WIDE, PREFIX + "decode_requires_independent_evaluation",
         lambda source: replace_once(source, "independent::evaluate(&table, control, node_budget)", "independent::BvEvalResult::Satisfied")),
    ]


def build_test(tree, log_path):
    command = ["cargo", "test", "--manifest-path", str(tree / "crates/axiom-smt/Cargo.toml"),
               "--lib", "--no-default-features", "--no-run", "--message-format=json"]
    with log_path.open("w") as log:
        child = subprocess.run(command, cwd=tree, stdout=log, stderr=subprocess.STDOUT)
    executables = set()
    for line in log_path.read_text().splitlines():
        try:
            artifact = json.loads(line)
        except json.JSONDecodeError:
            continue
        if (artifact.get("reason") == "compiler-artifact"
                and artifact.get("profile", {}).get("test")
                and artifact.get("executable") is not None):
            executables.add(artifact["executable"])
    executable = next(iter(executables)) if len(executables) == 1 else None
    return child.returncode, executable


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--only")
    parser.add_argument("--admissions", action="store_true", help="run the new signature plants only")
    args = parser.parse_args()
    tree = Path(args.tree).resolve()
    output = Path(args.output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    candidates = admission_alterations() if args.admissions else alterations() + admission_alterations()
    selected = [item for item in candidates if args.only is None or item[0] == args.only]
    if not selected:
        raise ValueError("unknown alteration")
    originals = {filename: (tree / filename).read_bytes() for _, filename, _, _ in selected}
    results = []
    try:
        for name, filename, test, mutate in selected:
            path = tree / filename
            original = originals[filename]
            altered = mutate(original.decode()).encode()
            path.write_bytes(altered)
            try:
                build_exit, executable = build_test(tree, output / (name + "-build.log"))
                runtime_exit = None
                with (output / (name + ".log")).open("w") as log:
                    if build_exit == 0 and executable is not None:
                        command = bounded([executable, test, "--exact"], SOLVER_SECONDS)
                        child = subprocess.run(command, cwd=tree, stdout=log, stderr=subprocess.STDOUT)
                        runtime_exit = child.returncode
                    else:
                        log.write(f"test was not run: build exit={build_exit}, executable={executable}\n")
                text = (output / (name + ".log")).read_text()
                red = runtime_exit == 101 and f"test {test} ... FAILED" in text
            finally:
                path.write_bytes(original)
            row = {"alteration": name, "test": test, "red": red, "exit": runtime_exit,
                   "build_exit": build_exit, "executable": executable, "seconds": SOLVER_SECONDS,
                   "original_sha256": hashlib.sha256(original).hexdigest(),
                   "altered_sha256": hashlib.sha256(altered).hexdigest(),
                   "restored_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                   "restored": path.read_bytes() == original}
            results.append(row)
            (output / "results.json").write_text(json.dumps(results, indent=2))
            print(name, "red" if red else "NOT RED", "restored", row["restored"], flush=True)
            if not red:
                raise RuntimeError("the alteration did not fail its named behavioral test")
    finally:
        for filename, original in originals.items():
            (tree / filename).write_bytes(original)
    print("planted", len(results), "red", sum(row["red"] for row in results), flush=True)


if __name__ == "__main__":
    main()
