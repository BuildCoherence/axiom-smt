#!/usr/bin/env python3
"""Build isolated incorrect producers and require their named tests to fail."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import unittest


def versions():
    directory = "src/engine/lra/atoms/"
    return [
        ("negative_divisor", directory+"normalize.rs", "relation = relation.flipped();", "relation = relation;", "negative_divisor_flips_relation", "-x <= -1"),
        ("complement_strictness", directory+"normalize.rs", "Self::LessEqual => Self::Greater,", "Self::LessEqual => Self::GreaterEqual,", "complement_changes_side_and_strictness", "x <= 0; complement at x=0"),
        ("strict_relaxed", directory+"solver.rs", "                    bound.strict,", "                    false,", "strict_bound_cannot_be_relaxed", "x >= 0, x < 0"),
        ("different_rows_shared", directory+"table.rs", "        if let Some(variable) = self.rows.get(&normalized.terms) {", "        if let Some(variable) = self.rows.values().next() {", "different_coefficients_do_not_share_rows", "x+y <= 0; x+2y <= 0"),
        ("wrong_constant_side", directory+"normalize.rs", "let mut value = right.constant.sub(&left.constant);", "let mut value = left.constant.sub(&right.constant);", "constants_move_to_the_opposite_side", "x+1 <= 0"),
        ("false_equality_satisfied", directory+"solver.rs", "        for &literal in &self.disequalities {", "        for &literal in self.disequalities.iter().take(0) {", "false_equality_requires_a_split", "x != 0 at the zero assignment"),
        ("split_equality_omitted", directory+"table.rs", "Ok(vec![below, above, equal])", "Ok(vec![below, above])", "split_clause_retains_equality_case", "x < 0 or x > 0 fails at x=0"),
        ("conflict_premise_omitted", directory+"solver.rs", "            .premises\n            .iter()", "            .premises\n            .iter().skip(1)", "conflict_clause_includes_every_premise", "x <= 0, y <= 0, x+y >= 1"),
        ("pop_one_level_short", directory+"solver.rs", "let keep = self.levels.len() - count;", "let keep = self.levels.len() - count + 1;", "pop_restores_all_requested_levels", "root x>=0; levels x>=1, x>=2; pop two; x<=0"),
        ("delta_one", "src/engine/lra/tableau.rs", "entry.value.concrete(&epsilon)", "entry.value.concrete(&rational(1))", "model_uses_a_safe_concrete_delta", "0 < x < 1/100"),
    ]


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise AssertionError(f"mutation anchor count is {source.count(before)}")
    return source.replace(before, after, 1)


def run(arguments, log, cwd):
    with log.open("w") as output:
        result = subprocess.run(arguments, cwd=cwd, stdout=output, stderr=subprocess.STDOUT, check=False)
    return result.returncode, log.read_text()


class PlantedVersionsTest(unittest.TestCase):
    manifest = None
    scratch = None

    def test_ten_versions_turn_named_tests_red(self):
        source = self.manifest.parent
        working = self.scratch / "crate"
        working.mkdir(parents=True, exist_ok=True)
        workspace = source.parents[1]
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copy(workspace / name, working / name)
        for name in ("crates", ".cargo", "tools"):
            shutil.copytree(workspace / name, working / name, dirs_exist_ok=True,
                            copy_function=shutil.copy, ignore=shutil.ignore_patterns("target", "__pycache__"))
        target = self.scratch / "target"
        prefix = ["cargo", "test", "--package", "axiom-smt", "--offline", "--manifest-path", str(working / "Cargo.toml"), "--target-dir", str(target), "--lib"]
        code, text = run(prefix + ["engine::lra::atoms::tests", "--", "--nocapture"], self.scratch / "baseline.log", working)
        self.assertEqual(code, 0, "unmodified named tests must pass")
        self.assertIn("0 failed", text)
        records = []
        for name, relative, before, after, test, smallest in versions():
            path = working / "crates/axiom-smt" / relative
            original = path.read_text()
            changed = replace_once(original, before, after)
            path.write_text(changed)
            try:
                full_test = "engine::lra::atoms::tests::" + test
                code, text = run(prefix + [full_test, "--", "--exact", "--nocapture"], self.scratch / (name + ".log"), working)
                compiled = "could not compile" not in text and not re.search(r"error\[E\d+\]", text)
                red = code == 101 and compiled and f"{full_test} ... FAILED" in text and "0 passed; 1 failed" in text
                records.append({"name": name, "test": full_test, "smallest": smallest, "compiled": compiled, "red": red, "exit": code, "log": str(self.scratch / (name + ".log"))})
            finally:
                path.write_text(original)
        result = {"planted": len(records), "red": sum(record["red"] for record in records), "records": records}
        (self.scratch / "results.json").write_text(json.dumps(result, indent=2) + "\n")
        self.assertEqual(len(records), 10)
        self.assertEqual(sum(record["red"] for record in records), 10, "every incorrect producer must compile and turn its named test red")
        print(json.dumps({"planted": result["planted"], "red": result["red"]}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--scratch", required=True, type=Path)
    arguments = parser.parse_args()
    PlantedVersionsTest.manifest = arguments.manifest.resolve()
    PlantedVersionsTest.scratch = arguments.scratch.resolve()
    PlantedVersionsTest.scratch.mkdir(parents=True, exist_ok=True)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PlantedVersionsTest)
    result = unittest.TextTestRunner().run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
