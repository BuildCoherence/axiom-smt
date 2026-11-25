#!/usr/bin/env python3
"""Behavioral checks for generated originals, abstracts, and solver receipts."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import array_generated_problems as generated


def nodes(value):
    if isinstance(value, list):
        yield value
        for child in value:
            yield from nodes(child)


def files(root):
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*") if p.is_file()}


class GeneratorTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def test_full_seed_is_byte_identical_and_meets_each_minimum(self):
        first, second = self.root / "first", self.root / "second"
        rows = generated.generate(first)
        generated.generate(second)
        self.assertEqual(files(first), files(second))
        counts = Counter(row["group"] for row in rows)
        self.assertEqual({g: counts[g] for g in generated.GROUP_COUNTS}, generated.GROUP_COUNTS)
        self.assertGreaterEqual(sum(generated.GROUP_COUNTS.values()), 5000)
        self.assertEqual(counts["control"], 270)
        for group, count in generated.GROUP_COUNTS.items():
            statuses = Counter(row["intended"] for row in rows if row["group"] == group)
            self.assertEqual(statuses, {"sat": count // 2, "unsat": count // 2})
        seen_sizes = set()
        for row in rows:
            if row["group"] == "control":
                continue
            text = (first / "orig" / row["key"]).read_text()
            forms = generated.reference.reader.read_sexps(text)
            assertions = [f[1] for f in forms if isinstance(f, list) and f and f[0] == "assert"]
            seen_sizes.add(len(assertions))
            self.assertGreaterEqual(len(assertions), 2)
            self.assertLessEqual(len(assertions), 40)
            syntax = [n for a in assertions for n in nodes(a)]
            declarations = {f[1]: f[3] for f in forms
                            if isinstance(f, list) and f and f[0] == "declare-fun"}
            arrays = {str(t) for t in declarations.values() if isinstance(t, list) and t[0] == "Array"}
            array_constants = {k for k, v in declarations.items() if isinstance(v, list) and v[0] == "Array"}
            if row["group"] == "distinct":
                self.assertTrue(any(n[0] == "distinct" and len(n) >= 4 and
                                    isinstance(n[1], list) and n[1][0] == "store" for n in syntax))
            elif row["group"] == "array_ite":
                self.assertTrue(any(n[0] == "ite" and isinstance(n[2], list) and n[2][0] == "store" for n in syntax))
            elif row["group"] in ("two_index_sorts", "shared_index_sort"):
                self.assertEqual(len(arrays), 2)
                index_sorts = {t[1] for t in declarations.values() if isinstance(t, list) and t[0] == "Array"}
                self.assertEqual(len(index_sorts), 2 if row["group"] == "two_index_sorts" else 1)
            elif row["group"] == "singleton_sort":
                equalities = {frozenset(n[1:]) for n in syntax if n[0] == "=" and
                              len(n) == 3 and all(isinstance(x, str) for x in n[1:])}
                self.assertTrue(any(all(frozenset((a, b)) in equalities
                                        for pos, a in enumerate(constants) for b in constants[pos + 1:])
                                    for constants in ([k for k, v in declarations.items() if v == "I"],
                                                      [k for k, v in declarations.items() if v == "E"])))
            elif row["group"] == "deep_stores":
                self.assertTrue(any(n[0] == "let" for n in syntax))
            elif row["group"] == "long_chains":
                self.assertGreaterEqual(sum(n[0] == "store" for n in syntax), 14)
            elif row["group"] == "unused_aliases":
                self.assertTrue(any(k.startswith("unused") for k in declarations))
                self.assertTrue(any(n[0] == "=" and len(n) == 3 and
                                    all(isinstance(term, str) and term in array_constants for term in n[1:])
                                    for n in syntax))
                if int(Path(row["key"]).stem) % 4 < 2 and int(Path(row["key"]).stem) % 8 != 1:
                    reads = [n for n in syntax if n[0] == "select"]
                    self.assertTrue(any(n[1] == "a" for n in reads))
                    self.assertTrue(any(n[1] == "b" for n in reads))
                    self.assertEqual(len({n[2] for n in reads}), 2)
            array_ite = any(n[0] == "ite" and len(n) == 4 and
                            (isinstance(n[2], str) and n[2] in array_constants or
                             isinstance(n[2], list) and n[2][0] == "store") for n in syntax)
            self.assertTrue(row["group"] in ("distinct", "two_index_sorts", "singleton_sort") or array_ite)
        self.assertIn(2, seen_sizes)
        self.assertIn(40, seen_sizes)
        alias_templates = [r["original_sha256"] for r in rows if r["group"] == "unused_aliases" and
                           int(Path(r["key"]).stem) % 8 == 1]
        self.assertEqual(len(set(alias_templates)), 50)

    def test_cli_runs_from_unrelated_directories(self):
        destinations = []
        for name in ("one", "two"):
            cwd = self.root / name
            cwd.mkdir()
            destination = cwd / "out"
            with (cwd / "generation.log").open("w") as stream:
                proc = subprocess.run([sys.executable, "-B", str(HERE / "array_generated_problems.py"),
                                       "generate", "--seed", "12345", "--per-group", "2",
                                       "--out-dir", str(destination)], cwd=cwd,
                                      stdout=stream, stderr=subprocess.STDOUT, check=False)
            self.assertEqual(proc.returncode, 0)
            destinations.append(destination)
        self.assertEqual(files(destinations[0]), files(destinations[1]))

    def test_another_seed_changes_originals(self):
        a = generated.problem("long_chains", 0, 1)[0]
        b = generated.problem("long_chains", 0, 2)[0]
        self.assertNotEqual(a, b)

    def fake_solver(self, name, disagree=False):
        path = self.root / name
        path.write_text("#!/usr/bin/env python3\nimport re,sys\n"
                        "if '--version' in sys.argv:\n print('fixture solver 1'); sys.exit()\n"
                        "text=sys.stdin.read()\n"
                        "status=re.search(r':status (sat|unsat)',text)[1]\n" +
                        ("status='unsat' if status=='sat' else 'sat'\n" if disagree else "") +
                        "print(status)\n")
        path.chmod(0o755)
        return str(path)

    def test_judges_keep_every_disagreement_and_identify_binaries(self):
        destination = self.root / "generated"
        generated.generate(destination, per_group=2)
        cvc5, z3 = self.fake_solver("cvc5"), self.fake_solver("z3", disagree=True)
        judgments = generated.judge(destination, cvc5, z3, jobs=2)
        self.assertEqual(len(judgments), 286)
        self.assertTrue(all(j["expected"] == "kept-apart" for j in judgments))
        self.assertEqual(json.loads((destination / "manifest.json").read_text()), [])
        self.assertEqual(len(json.loads((destination / "kept-apart.json").read_text())), 286)
        self.assertEqual(len(json.loads((destination / "control-manifest.json").read_text())), 270)
        identities = json.loads((destination / "solver-identities.json").read_text())
        self.assertEqual(identities["z3"]["sha256"], generated.digest(z3))
        self.assertIn(identities["cvc5"]["sha256"], (destination / "generated-summary.tsv").read_text())
        for row in generated.read_problems(destination):
            self.assertTrue((destination / "orig" / row["key"]).exists())

    def test_judges_reject_changed_originals(self):
        destination = self.root / "generated"
        rows = generated.generate(destination, per_group=2)
        original = destination / "orig" / rows[0]["key"]
        original.write_text(original.read_text() + "; altered\n")
        with self.assertRaisesRegex(ValueError, "changed generated input"):
            generated.manifest_item(destination, rows[0], "sat")

    def test_solver_commands_use_stdin_and_all_bounds(self):
        for name in ("cvc5", "z3"):
            command = generated.solver_command(name, "/solver", "/runner", "28-31")
            self.assertEqual(command[:4], ["taskset", "-c", "28-31", "/runner"])
            self.assertIn(str(generated.MEMORY_KB), command)
            self.assertEqual(command[command.index("timeout"):command.index("/solver")],
                             ["timeout", "-s", "KILL", "120"])
        self.assertIn("-in", generated.solver_command("z3", "/solver", "", ""))

    def test_solver_locations_resolve_from_environment(self):
        destination = self.root / "generated"
        generated.generate(destination, per_group=2)
        environment = {**os.environ, "AXIOM_BENCH_CVC5": self.fake_solver("cvc5"),
                       "AXIOM_BENCH_Z3": self.fake_solver("z3")}
        with (self.root / "judgment.log").open("w") as stream:
            proc = subprocess.run([sys.executable, "-B", str(HERE / "array_generated_problems.py"),
                                   "judge", "--out-dir", str(destination), "--jobs", "2"],
                                  cwd=self.root, env=environment, stdout=stream,
                                  stderr=subprocess.STDOUT, check=False)
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(len(json.loads((destination / "manifest.json").read_text())), 16)


if __name__ == "__main__":
    unittest.main()
