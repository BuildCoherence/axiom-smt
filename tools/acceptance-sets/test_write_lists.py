#!/usr/bin/env python3
"""Tests for write_lists.py: the column layout, relative paths, and the
missing-file failure."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("write_lists.py")


class WriteListsTests(unittest.TestCase):
    def build(self, root):
        out_root = root / "out-root"
        for rel in ("gen/gen-10.smt2", "gen/gen-11.smt2",
                    "genb/m-301.smt2", "genb/m-302.smt2",
                    "assume-a/s700000.smt2", "assume-b/s700001.smt2",
                    "assume-hand/k01.smt2", "ite/x.smt2",
                    "controls/c.smt2", "new-argument/n1.smt2",
                    "hand/k01-hand.smt2"):
            p = out_root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("(set-logic QF_UF)\n")
        corpus = root / "corpus-root"
        breadth = root / "breadth-root"
        for base, rels in ((corpus, ("c1.smt2", "c2.smt2")),
                          (breadth, ("b1.smt2",))):
            base.mkdir(parents=True, exist_ok=True)
            for rel in rels:
                (base / rel).write_text("(set-logic QF_UF)\n")
        source = root / "source-lists"
        source.mkdir()
        files = {
            "gen.tsv": "gen-10\t/src/gen/gen-10.smt2\n",
            "genb.tsv": "m-301\t/src/genb/m-301.smt2\n",
            "assume.tsv": ("a-s700000\t/src/assume/a/s700000.smt2\n"
                           "a-k01\t/src/assume-hand/k01.smt2\n"),
            "hand.tsv": ("ite-x\t/src/ite/ite-x.smt2\n"
                         "control-c\t/src/controls/c.smt2\n"
                         "na-n1\t/src/new-argument/n1.smt2\n"
                         "k01-hand\t/src/hand/k01-hand.smt2\n"),
            "breadth.tsv": f"b1\t{breadth / 'b1.smt2'}\tshape-1\n",
            "corpus-91.tsv": f"c1\t{corpus / 'c1.smt2'}\n",
            "corpus-rest.tsv": f"c2\t{corpus / 'c2.smt2'}\n",
            "quick-gen.tsv": "gen-11\t/src/gen/gen-11.smt2\n",
            "quick-genb.tsv": "m-302\t/src/genb/m-302.smt2\n",
            "quick-assume.tsv": "b-s700001\t/src/assume/b/s700001.smt2\n",
        }
        for name, content in files.items():
            (source / name).write_text(content)
        return source, out_root, corpus, breadth

    def invoke(self, root, out, missing=None):
        source, out_root, corpus, breadth = self.build(root)
        if missing:
            (out_root / missing).unlink()
        return subprocess.run([sys.executable, str(MODULE_PATH),
                               "--source-lists", str(source),
                               "--out-root", str(out_root),
                               "--corpus-root", str(corpus),
                               "--breadth-root", str(breadth),
                               "--out", str(out)],
                              capture_output=True, text=True)

    def test_lists_are_written_with_relative_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "lists"
            result = self.invoke(root, out)
            self.assertEqual(result.returncode, 0, result.stderr)
            for name in ("gen.tsv", "genb.tsv", "assume.tsv", "hand.tsv",
                         "breadth.tsv", "corpus-91.tsv", "corpus-rest.tsv",
                         "quick-gen.tsv", "quick-genb.tsv",
                         "quick-assume.tsv"):
                lines = (out / name).read_text().splitlines()
                self.assertTrue(lines, name)
                for line in lines:
                    cols = line.split("\t")
                    self.assertGreaterEqual(len(cols), 2, line)
                    for col in cols[1:]:
                        self.assertFalse(col.startswith("/"), line)
            self.assertEqual((out / "gen.tsv").read_text().splitlines(),
                             ["gen-10\tgen/gen-10.smt2"])
            hand = (out / "hand.tsv").read_text().splitlines()
            self.assertIn("ite-x\tite/x.smt2", hand)
            self.assertIn("control-c\tcontrols/c.smt2", hand)
            self.assertIn("na-n1\tnew-argument/n1.smt2", hand)
            self.assertIn("k01-hand\thand/k01-hand.smt2", hand)
            assume = (out / "assume.tsv").read_text().splitlines()
            self.assertIn("a-s700000\tassume-a/s700000.smt2", assume)
            self.assertIn("a-k01\tassume-hand/k01.smt2", assume)
            self.assertEqual((out / "breadth.tsv").read_text().splitlines(),
                             ["b1\tb1.smt2\tshape-1"])
            self.assertEqual((out / "corpus-91.tsv").read_text().splitlines(),
                             ["c1\tc1.smt2"])

    def test_missing_file_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            result = self.invoke(root, root / "lists",
                              missing="gen/gen-10.smt2")
            self.assertEqual(result.returncode, 1)
            self.assertIn("gen-10", result.stderr)


if __name__ == "__main__":
    unittest.main()
