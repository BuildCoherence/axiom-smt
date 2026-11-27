import unittest
import tempfile
import shutil
from pathlib import Path
import array_problem_abstract as problem
import array_reference_vectors as reference


class ConstructorTests(unittest.TestCase):
    def test_constructor_application_and_role_are_preserved(self):
        original = "(declare-sort I 0) (declare-sort E 0) (declare-fun e () E) (assert (= ((as const (Array I E)) e) ((as const (Array I E)) e))) (check-sat)"
        text, roles = problem.Builder(original).build()
        self.assertIn("(declare-fun kon_0 (E) A0)", text)
        self.assertIn("(kon_0 e)", text)
        self.assertNotIn("(declare-fun K_", text)
        self.assertEqual(roles.rstrip().split("\t")[-1], "kon_0")

    def test_every_admitted_abstract_keeps_its_atoms(self):
        _, rows = reference.read_table(reference.TABLE)
        checked = 0
        for row in rows:
            if row["expected"] != "admitted":
                continue
            original = (reference.FIXTURE / "orig" / (row["row"] + ".smt2")).read_text()
            old, old_roles = reference.abstract.Builder(original).build()
            new, roles = problem.Builder(original).build()
            self.assertEqual(old, new, row["row"])
            self.assertEqual([line + "\tnone" for line in old_roles.splitlines()], roles.splitlines())
            checked += 1
        self.assertEqual(checked, 33)

    def test_pinned_table_reproduces_byte_for_byte(self):
        with tempfile.TemporaryDirectory() as temporary:
            table = Path(temporary) / "array_rows.tsv"
            shutil.copy2(reference.TABLE, table)
            self.assertEqual(reference.generate(table, reference.FIXTURE, verbose=False), 42)
            self.assertEqual(table.read_bytes(), reference.TABLE.read_bytes())

    def test_admitted_reference_reductions_are_unchanged(self):
        _, rows = reference.read_table(reference.TABLE)
        count = 0
        for row in rows:
            if row["expected"] != "admitted":
                continue
            original = reference.FIXTURE / "orig" / (row["row"] + ".smt2")
            reduced = reference.translator.Translator(reference.translator.parse_file(str(original))).translate()
            expected = reference.FIXTURE / "oracle" / row["oracle"]
            self.assertEqual(reduced["_text"].encode(), expected.read_bytes(), row["row"])
            count += 1
        self.assertEqual(count, 33)


if __name__ == "__main__":
    unittest.main()
