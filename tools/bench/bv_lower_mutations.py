#!/usr/bin/env python3
"""Run behavioral alterations against the dormant lowering and restore exact bytes."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

PREFIX = "elaboration::bv_syntax::lowering::"


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"alteration anchor occurs {source.count(old)} times: {old!r}")
    return source.replace(old, new, 1)


def alterations():
    return [
        ("subtract-order", "lowering.rs", "tests::all_operator_kinds_and_operand_order",
         lambda s: replace_once(s, "self.arena.intern_bv_subtract(args[0], args[1])?", "self.arena.intern_bv_subtract(args[1], args[0])?")),
        ("extract-order", "lowering.rs", "tests::extract_indices_and_concat_parts",
         lambda s: replace_once(s, ".intern_bv_extract(self.context, args[0], high, low)?", ".intern_bv_extract(self.context, args[0], low, high)?")),
        ("concat-order", "lowering.rs", "tests::extract_indices_and_concat_parts",
         lambda s: replace_once(s, ".intern_bv_concat(self.context, args[0], args[1])?", ".intern_bv_concat(self.context, args[1], args[0])?")),
        ("sign-as-zero", "lowering.rs", "tests::all_operator_kinds_and_operand_order",
         lambda s: replace_once(s, ".intern_bv_sign_extend(self.context, args[0], count)?", ".intern_bv_zero_extend(self.context, args[0], count)?")),
        ("equal-first-two", "lowering.rs", "tests::adjacent_equalities_of_two_three_and_five",
         lambda s: replace_once(s, "for pair in args.windows(2) {", "for pair in args[..2].windows(2) {")),
        ("implies-left", "lowering.rs", "tests::implication_nests_right", mutate_implication),
        ("distinct-chain", "lowering.rs", "tests::distinct_keeps_all_four_operands",
         lambda s: replace_once(s, "Ok(self.arena.intern_bv_distinct(args)?)", "{ let mut result = self.arena.intern_bv_distinct(&args[..2])?; for pair in args[1..].windows(2) { let next = self.arena.intern_bv_distinct(pair)?; result = self.arena.intern_ground(Ground::And, boolean, &[result, next])?; } Ok(result) }")),
        ("constant-reverse", "lowering.rs", "tests::constant_two_hundred_bits_exact",
         lambda s: replace_once(s, "bits.push(integer.get_bit(bit));", "bits.push(integer.get_bit(width.get() - 1 - bit));")),
        ("constant-truncate", "lowering.rs", "tests::constant_two_hundred_bits_exact",
         lambda s: replace_once(s, "bits.push(integer.get_bit(bit));", "bits.push(bit < 64 && integer.get_bit(bit));")),
        ("sharing-repeat", "lowering.rs", "tests::thousand_uses_lowered_once",
         lambda s: replace_once(s, "if instances[instance].resolved.contains_key(&id) {", "if false && instances[instance].resolved.contains_key(&id) {")),
        ("ignore-stop", "lowering.rs", "tests::stop_inside_lowering_is_polled",
         lambda s: s.replace("self.control.poll().map_err(Failure::Stopped)?;", "let _ = self.control.poll();").replace("control.poll().map_err(Failure::Stopped)?;", "let _ = control.poll();")),
        ("expand-missing", "lowering.rs", "tests::all_operator_kinds_and_operand_order", mutate_missing),
        ("model-wrong-name", "lowering/pipe.rs", "pipe::original_names_receive_the_checked_model",
         lambda s: replace_once(s, 'text.push_str(&format!("(assert (= |{}| {literal}))", variable.name));', 'text.push_str(&format!("(assert (= |{}| {literal}))", "wrong name"));')),
    ]


def mutate_implication(source):
    source = replace_once(source, 'let mut right = *args.last().expect("prepared implication has operands");', 'let mut right = args[0];')
    source = replace_once(source, "for &left in args[..args.len() - 1].iter().rev() {", "for &left in &args[1..] {")
    return replace_once(source, "&[left, right])?;", "&[right, left])?;")


def mutate_missing(source):
    old = "if let Some(reason) = refusal(operator) {\n            return Err(Failure::Refused(reason));\n        }"
    new = "if operator == P::Negate { self.take()?; let sort = self.sort(sort)?; let zero = self.arena.intern_bv_constant(sort, &[])?; return Ok(self.arena.intern_bv_subtract(zero, args[0])?); }\n        " + old
    return replace_once(source, old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--only")
    args = parser.parse_args()
    tree = Path(args.tree).resolve()
    output = Path(args.output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    directory = tree / "crates/axiom-smt/src/elaboration/bv_syntax"
    selected = [item for item in alterations() if args.only is None or item[0] == args.only]
    if not selected:
        raise ValueError("unknown alteration")
    originals = {name: (directory / name).read_bytes() for name in {item[1] for item in selected}}
    results = []
    try:
        for name, filename, test, mutate in selected:
            original = originals[filename]
            path = directory / filename
            altered = mutate(original.decode()).encode()
            path.write_bytes(altered)
            log_path = output / f"{name}.log"
            command = ["cargo", "test", "--manifest-path", str(tree / "crates/axiom-smt/Cargo.toml"),
                       "--lib", "--no-default-features", PREFIX + test, "--", "--exact"]
            try:
                with log_path.open("w") as log:
                    result = subprocess.run(command, cwd=tree, stdout=log, stderr=subprocess.STDOUT)
                log = log_path.read_text()
                red = result.returncode == 101 and f"test {PREFIX + test} ... FAILED" in log
                row = {"alteration": name, "test": PREFIX + test, "exit": result.returncode, "red": red,
                       "original_sha256": hashlib.sha256(original).hexdigest(),
                       "altered_sha256": hashlib.sha256(altered).hexdigest()}
            finally:
                path.write_bytes(original)
            row["restored_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            row["restored"] = path.read_bytes() == original
            results.append(row)
            (output / "results.json").write_text(json.dumps(results, indent=2))
            print(name, "red" if red else "NOT RED", "restored", row["restored"], flush=True)
            if not red:
                raise RuntimeError(f"alteration {name} did not fail its named behavioral test")
    finally:
        for name, original in originals.items():
            (directory / name).write_bytes(original)
    print("alterations", len(results), "red", sum(row["red"] for row in results), flush=True)


if __name__ == "__main__":
    main()
