#!/usr/bin/env python3
"""Tests for the QF_AX array reference table tool.

Covers: the table shape and its header pins, offline
recomputation (check), the abstract builder (declared sorts,
declared select/store, true equality, kept lets, role table),
the matcher's refusal of every lemma-contract violation, and
the evaluator's refusal of altered lifted-model cells.
"""
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import array_reference_vectors as n


def tampered_table(tmp, mutate):
    header, rows = n.read_table(n.TABLE)
    mutate(rows)
    path = Path(tmp) / "array_rows.tsv"
    n.write_table(path, rows,
                  {"cvc5": ("x", "x"), "z3": ("x", "x")},
                  n.oracle_sha256s(), n.counts_of(rows, n.FIXTURE))
    return path


def model_from_lift(original, translated, stored):
    const_sorts, _ = n.evaluator.original_sorts(original)
    translated_sorts, _ = n.evaluator.original_sorts(translated)
    consts = {name: (value, translated_sorts[name])
              for name, value in stored["const_values"].items()}
    index_values = {}
    for array, rows in stored["rows"].items():
        index_values.setdefault(const_sorts[array][1], set()).update(rows)
    for sort, values in index_values.items():
        represented = {value for value, value_sort in consts.values()
                       if value_sort == sort}
        missing = sorted(values - represented)
        witnesses = sorted(name for name, args, result
                           in translated["funs"].values()
                           if not args and result == sort
                           and name.startswith("__w") and name[3:].isdigit())
        if len(missing) > len(witnesses):
            raise ValueError("stored rows exceed available witnesses")
        for i, witness in enumerate(witnesses):
            value = missing[i] if i < len(missing) else sorted(values)[0]
            consts[witness] = (value, sort)
    funcs = {}
    for name, args, result in translated["funs"].values():
        if not name.startswith("sel_"):
            continue
        array_sort, index_sort = (sort for _, sort in args)
        body = stored["sort_defaults"][array_sort]
        for array, rows in sorted(stored["rows"].items()):
            array_value, sort = consts[array]
            if sort != array_sort:
                continue
            for index, value in sorted(rows.items()):
                body = ["ite", ["and",
                                ["=", "array", ["as", array_value, array_sort]],
                                ["=", "index", ["as", index, index_sort]]],
                        ["as", value, result], body]
        funcs[name] = {"params": ["array", "index"],
                       "psorts": [array_sort, index_sort],
                       "body": body, "ret": result}
    return consts, funcs


class TableTests(unittest.TestCase):
    def test_table_shape(self):
        header, rows = n.read_table(n.TABLE)
        self.assertEqual(len(rows), 42)
        self.assertEqual(sum(1 for r in rows
                             if not r["row"].startswith("h_")), 24)
        self.assertEqual(sum(1 for r in rows
                             if r["expected"] == "admitted"), 33)
        self.assertEqual(sum(1 for r in rows
                             if r["expected"] == "refused"), 9)
        for r in rows:
            if r["expected"] == "refused":
                self.assertIn(r["class"], n.REFUSAL_CLASSES)
                self.assertTrue(r["cvc5"] in ("sat", "unsat"))
                self.assertTrue(r["z3"] in ("sat", "unsat"))
            else:
                self.assertEqual(r["class"], "")

    def test_header_pins_current_tools(self):
        header, _ = n.read_table(n.TABLE)
        pin = dict(ln[2:].split(" ", 1) for ln in header
                   if ln.startswith("# tool_sha256")
                   or ln.startswith("# oracle_sha256"))
        self.assertEqual(pin.get("tool_sha256"), n.tool_sha256())
        want = dict(n.oracle_sha256s())
        for ln in header:
            if ln.startswith("# oracle_sha256"):
                _, k, v = ln[2:].split(" ", 2)
                self.assertEqual(want.pop(k, None), v)
        self.assertFalse(want)

    def test_check_is_green_on_committed_table(self):
        self.assertEqual(n.check(verbose=False), [])

    def test_check_detects_tampered_count(self):
        def m(rows):
            for r in rows:
                if r["row"] == "cvc_read5":
                    r["n_row"] = "17"
        with tempfile.TemporaryDirectory() as td:
            path = tampered_table(td, m)
            problems = n.check(path=path, verbose=False)
            self.assertTrue(any("cvc_read5" in p and "n_row" in p
                                for p in problems), problems)

    def test_check_detects_tampered_expected(self):
        def m(rows):
            for r in rows:
                if r["row"] == "cvc_read5":
                    r["expected"] = "refused"
        with tempfile.TemporaryDirectory() as td:
            path = tampered_table(td, m)
            problems = n.check(path=path, verbose=False)
            self.assertTrue(any("cvc_read5" in p and "class" in p
                                for p in problems), problems)

    def test_check_detects_missing_model(self):
        def m(rows):
            for r in rows:
                if r["row"] == "h_adm_two_sorts":
                    r["model"] = "nope.lift"
        with tempfile.TemporaryDirectory() as td:
            path = tampered_table(td, m)
            problems = n.check(path=path, verbose=False)
            self.assertTrue(any("h_adm_two_sorts" in p and "missing" in p
                                for p in problems), problems)


class AbstractTests(unittest.TestCase):
    def _build(self, name):
        with tempfile.TemporaryDirectory() as td:
            abst, roles = n.build_abstract(
                n.FIXTURE / "orig" / (name + ".smt2"), out_dir=td)
            return Path(abst).read_text(), Path(roles).read_text()

    def test_declared_sorts_and_functions(self):
        text, roles = self._build("h_adm_two_sorts")
        self.assertIn("(set-logic QF_UF)", text)
        self.assertNotIn("(Array", text)
        self.assertIn("(declare-sort A0 0)", text)
        self.assertIn("(declare-sort A1 0)", text)
        self.assertIn("(declare-fun sel_0 (A0 Idx) Elem)", text)
        self.assertIn("(declare-fun sto_0 (A0 Idx Elem) A0)", text)
        self.assertIn("(declare-fun sel_1 (A1 Idx2) Elem)", text)
        for line in roles.splitlines():
            parts = line.split("\t")
            self.assertTrue(parts[0].startswith("A"))
            self.assertEqual(len(parts), 5)

    def test_equality_is_true_equality(self):
        text, _ = self._build("h_adm_two_sorts")
        self.assertNotIn("|=|", text)
        self.assertIn("(= ", text)

    def test_let_is_kept(self):
        text, _ = self._build("h_adm_let_arr")
        self.assertIn("(let", text)


class MatcherTests(unittest.TestCase):
    def _translation(self, name):
        with tempfile.TemporaryDirectory() as td:
            res, _ = n.translate_in_memory(n.FIXTURE / "orig" /
                                           (name + ".smt2"), td, name)
            return res["_text"]

    def test_matcher_refuses_each_flip(self):
        text = self._translation("cvc_read5")
        orig = str(n.FIXTURE / "orig" / "cvc_read5.smt2")
        with tempfile.TemporaryDirectory() as td:
            for kind in ("swap-indexes", "drop-disjunct", "change-e",
                         "witness-twice", "drop-ext", "drop-witness"):
                alt = n.flip_lemmas(text, kind)
                self.assertIsNotNone(alt, kind)
                p = Path(td) / (kind + ".smt2")
                p.write_text(alt)
                m = n.matcher.match(orig, str(p))
                self.assertFalse(m["accepted"], kind)

    def test_flip_without_instance_returns_none(self):
        text = self._translation("h_adm_one_elem")
        for kind in ("swap-indexes", "drop-disjunct", "change-e",
                     "witness-twice", "drop-ext", "drop-def",
                     "drop-witness"):
            self.assertIsNone(n.flip_lemmas(text, kind), kind)


class ModelTests(unittest.TestCase):
    def test_relift_preserves_each_arrays_rows_and_satisfies_original(self):
        for name in ("h_adm_two_sorts", "h_adm_distinct3"):
            with self.subTest(fixture=name), tempfile.TemporaryDirectory() as td:
                original_path = n.FIXTURE / "orig" / (name + ".smt2")
                original = n.reader.parse_script(str(original_path))
                translated = n.reader.parse_script(
                    str(n.FIXTURE / "oracle" / (name + ".smt2")))
                stored = n.evaluator.load_lift(
                    n.FIXTURE / "models" / (name + ".lift"))
                output = Path(td) / (name + ".lift")
                ok, info = n.evaluator.lift(
                    original, translated,
                    model_from_lift(original, translated, stored), output)
                self.assertTrue(ok, info)
                self.assertEqual(n.evaluator.load_lift(output)["rows"],
                                 stored["rows"])
                evaluation = n.evaluator.evaluate_original(
                    str(original_path), str(output))
                self.assertTrue(evaluation["all_true"], evaluation)

    def test_lift_partitions_rows_by_index_sort(self):
        name = "h_adm_two_sorts"
        original = n.reader.parse_script(
            str(n.FIXTURE / "orig" / (name + ".smt2")))
        translated = n.reader.parse_script(
            str(n.FIXTURE / "oracle" / (name + ".smt2")))
        stored = n.evaluator.load_lift(
            n.FIXTURE / "models" / (name + ".lift"))
        translated_sorts, _ = n.evaluator.original_sorts(translated)
        consts = {name: (value, translated_sorts[name])
                  for name, value in stored["const_values"].items()}
        funcs = {}
        for name, args, result in translated["funs"].values():
            if not name.startswith("sel_"):
                continue
            default = stored["sort_defaults"][args[0][1]]
            for array, rows in stored["rows"].items():
                if consts[array][1] == args[0][1]:
                    self.assertEqual(set(rows.values()), {default})
            funcs[name] = {"params": ["array", "index"],
                           "psorts": [sort for _, sort in args],
                           "body": default, "ret": result}
        with tempfile.TemporaryDirectory() as td:
            output = Path(td) / "two-sorts.lift"
            ok, info = n.evaluator.lift(
                original, translated, (consts, funcs), output)
            self.assertTrue(ok, info)
            rows = n.evaluator.load_lift(output)["rows"]
        self.assertEqual({array: set(values) for array, values in rows.items()},
                         {array: set(values)
                          for array, values in stored["rows"].items()})
        const_sorts, _ = n.evaluator.original_sorts(original)
        for array, values in rows.items():
            for value in values:
                self.assertEqual(n.evaluator.symbol_sort(value),
                                 const_sorts[array][1], (array, value))

    def test_lift_values_covers_all_columns(self):
        lift = (n.FIXTURE / "models" / "h_adm_two_sorts.lift").read_text()
        vals = set(n._lift_values(lift))
        for line in lift.splitlines():
            p = line.split("\t")
            self.assertIn(p[2], vals)
            if len(p) >= 4 and p[0] == "row":
                self.assertIn(p[3], vals)

    def test_altered_cell_is_refused(self):
        name = "h_adm_two_sorts"
        lift_path = n.FIXTURE / "models" / (name + ".lift")
        model = lift_path.read_text()
        self.assertTrue(n.evaluator.evaluate_original(
            str(n.FIXTURE / "orig" / (name + ".smt2")),
            str(lift_path))["all_true"])
        lines = model.splitlines()
        for i, line in enumerate(lines):
            p = line.split("\t")
            if p[0] == "const" and len(p) >= 3 and p[1] == "e1":
                p[2] = "__fresh"
                lines[i] = "\t".join(p)
                break
        with tempfile.TemporaryDirectory() as td:
            alt = Path(td) / "alt.lift"
            alt.write_text("\n".join(lines) + "\n")
            out = n.evaluator.evaluate_original(
                str(n.FIXTURE / "orig" / (name + ".smt2")), str(alt))
            self.assertFalse(out["all_true"])

    def test_ill_sorted_row_is_refused(self):
        name = "h_adm_two_sorts"
        lift_path = n.FIXTURE / "models" / (name + ".lift")
        script = n.reader.parse_script(
            str(n.FIXTURE / "orig" / (name + ".smt2")))
        const_sorts, _ = n.evaluator.original_sorts(script)
        # the well-sorted lift has no ill-sorted row
        self.assertEqual(n.evaluator.check_row_sorts(str(lift_path), const_sorts), [])
        # a row at an index value of the other index sort is refused, like the
        # array evaluator's RowSortMismatch
        ill = lift_path.read_text() + "row\ta\t@Idx2_0\t@Elem_0\n"
        with tempfile.TemporaryDirectory() as td:
            alt = Path(td) / "ill.lift"
            alt.write_text(ill)
            self.assertTrue(n.evaluator.check_row_sorts(str(alt), const_sorts))
            out = n.evaluator.evaluate_original(
                str(n.FIXTURE / "orig" / (name + ".smt2")), str(alt))
            self.assertFalse(out["all_true"])
            self.assertEqual(out["reason"], "ill-sorted row")


if __name__ == "__main__":
    unittest.main(verbosity=2)
