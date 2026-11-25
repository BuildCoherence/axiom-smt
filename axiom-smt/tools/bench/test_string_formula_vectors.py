#!/usr/bin/env python3
"""Unit tests for the whole-formula vector tool: the materialised regular
languages, the SMT-LIB parser, the offline evaluator, and the offline
fixture check. Offline: no solver is run."""

import importlib.util
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("string_formula_vectors.py")
_spec = importlib.util.spec_from_file_location("string_formula_vectors", MODULE_PATH)
n = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(n)


class MaterialisationTests(unittest.TestCase):
    def test_all_and_allchar(self):
        u = n.uni()
        self.assertEqual(n.RE("all").language(), set(u))
        self.assertEqual(n.RE("allchar").language(),
                         {w for w in u if len(w) == 1})

    def test_range_and_its_traps(self):
        a = n.ALPHABET[0]
        c = n.ALPHABET[2]
        self.assertEqual(n.RE("range", word=((a,), (c,))).language(),
                         {(cp,) for cp in n.ALPHABET if a <= cp <= c})
        self.assertEqual(n.RE("range", word=((c,), (a,))).language(), set())
        self.assertEqual(
            n.RE("range", word=((a, n.ALPHABET[1]), (a,))).language(), set())

    def test_to_re_and_empty_word(self):
        self.assertEqual(n.RE("to_re", word=(n.ALPHABET[0],)).language(),
                         {(n.ALPHABET[0],)})
        self.assertEqual(n.RE("to_re", word=()).language(), {()})

    def test_star_plus_pow_loop(self):
        a = n.RE("to_re", word=(n.ALPHABET[0],))
        self.assertEqual(n.RE("star", children=[n.RE("none")]).language(),
                         {()})
        self.assertEqual(n.RE("plus", children=[n.RE("none")]).language(),
                         set())
        self.assertEqual(n.RE("pow", children=[a], n=0).language(), {()})
        self.assertEqual(
            n.RE("pow", children=[a], n=3).language(),
            {(n.ALPHABET[0],) * 3})
        self.assertEqual(n.RE("loop", children=[a], n1=0, n2=1).language(),
                         {(), (n.ALPHABET[0],)})
        self.assertEqual(n.RE("loop", children=[a], n1=2, n2=1).language(),
                         set())

    def test_comp_is_the_universe_complement(self):
        a = n.RE("to_re", word=(n.ALPHABET[0],))
        c = n.RE("comp", children=[a]).language()
        self.assertIn((), c)
        self.assertIn((n.ALPHABET[1],), c)
        self.assertNotIn((n.ALPHABET[0],), c)

    def test_diff_inter_union_concat_opt(self):
        a = n.RE("to_re", word=(n.ALPHABET[0],))
        b = n.RE("to_re", word=(n.ALPHABET[1],))
        self.assertEqual(
            n.RE("diff", children=[n.RE("allchar"), b]).language(),
            {(cp,) for cp in (n.ALPHABET[0], n.ALPHABET[2])} |
            {(n.OUT,)})
        self.assertEqual(
            n.RE("inter", children=[n.RE("allchar"), a]).language(),
            {(n.ALPHABET[0],)})
        self.assertEqual(n.RE("union", children=[a, b]).language(),
                         {(n.ALPHABET[0],), (n.ALPHABET[1],)})
        self.assertEqual(
            n.RE("concat", children=[a, b]).language(),
            {(n.ALPHABET[0], n.ALPHABET[1])})
        self.assertEqual(n.RE("opt", children=[a]).language(),
                         {(), (n.ALPHABET[0],)})

    def test_plus_of_a_letter_is_the_nonempty_runs(self):
        s = n.RE("plus", children=[n.RE("to_re", word=(n.ALPHABET[0],))
                                   ]).language()
        self.assertEqual(s, {(n.ALPHABET[0],), (n.ALPHABET[0],) * 2,
                             (n.ALPHABET[0],) * 3})

    def test_every_random_expression_stays_in_the_universe(self):
        import random
        u = set(n.uni())
        for i in range(60):
            e = n.random_re(random.Random(i))
            self.assertEqual(e.language() <= u, True)
            self.assertTrue(e.render())


class WordFunctionTests(unittest.TestCase):
    def test_at_and_substr_traps(self):
        self.assertEqual(n.REF.w_at((0x61, 0x62, 0x61), 3), ())
        self.assertEqual(n.REF.w_at((), 0), ())
        self.assertEqual(n.REF.w_substr((0x61, 0x62, 0x61), -1, 2), ())
        self.assertEqual(n.REF.w_substr((0x61, 0x62, 0x61), 1, 99),
                         (0x62, 0x61))

    def test_indexof_empty_needle_boundaries(self):
        w = (0x61, 0x62, 0x61)
        self.assertEqual(n.REF.w_indexof(w, (), 3), 3)
        self.assertEqual(n.REF.w_indexof(w, (), 4), -1)

    def test_replace_empty_needle(self):
        self.assertEqual(n.REF.w_replace((0x61, 0x62), (), (0x58,)),
                         (0x58, 0x61, 0x62))
        self.assertEqual(n.REF.w_replace_all((0x61, 0x62), (), (0x58,)),
                         (0x61, 0x62))

    def test_conversion_traps(self):
        self.assertEqual(n.REF.w_to_int(()), -1)
        self.assertEqual(n.REF.w_from_int(-1), ())
        self.assertEqual(n.REF.w_from_code(0x30000), ())
        self.assertEqual(n.REF.w_to_code((0x61, 0x62)), -1)


class ParserTests(unittest.TestCase):
    def test_literals(self):
        self.assertEqual(n.parse_term("x"), ("sym", "x"))
        self.assertEqual(n.parse_term("42"), ("int", 42))
        self.assertEqual(n.parse_term("-3"), ("int", -3))
        self.assertEqual(n.parse_term("true"), ("bool", True))
        self.assertEqual(n.parse_term('"ab"'), ("word", (0x61, 0x62)))

    def test_nested_and_bound(self):
        t = n.parse_term('(str.in_re x ((_ re.loop 1 3) (str.to_re "0")))')
        self.assertEqual(t[0], "op")
        self.assertEqual(t[1], "str.in_re")
        self.assertEqual(t[2][0], ("sym", "x"))
        self.assertEqual(t[2][1][0], "bound")
        self.assertEqual(t[2][1][1], "re.loop")
        self.assertEqual(t[2][1][2], [1, 3])
        t2 = n.parse_term('((_ re.^ 2) re.allchar)')
        self.assertEqual(t2, ("bound", "re.^", [2], ("sym", "re.allchar")))

    def test_unicode_escape_and_quote(self):
        self.assertEqual(n.parse_term(r'"a\u{2ffff}b"'),
                         ("word", (0x61, 0x2FFFF, 0x62)))
        self.assertEqual(n.parse_term(r'"q\"\\z"'),
                         ("word", (0x71, 0x22, 0x5c, 0x7a)))

    def test_malformed_inputs_are_rejected(self):
        for text in ("(x)", "x y", '("ab', "(str.to_re)",
                    "((_ re.^ 2)", "((_ re.^ a) x)"):
            with self.assertRaises(ValueError, msg=text):
                n.parse_term(text)

    def test_split_top_level_keeps_original_text(self):
        text = '(= (str.at x -1) "A (b)") (>= n 7)'
        self.assertEqual(
            n.split_top_level(text),
            ['(= (str.at x -1) "A (b)")', "(>= n 7)"])
        self.assertEqual(n.split_top_level('(= "a" "b") (= c d)'),
                         ['(= "a" "b")', '(= c d)'])
        with self.assertRaises(ValueError):
            n.split_top_level("(= a")
        with self.assertRaises(ValueError):
            n.split_top_level('("a b c") ( = a )'[:15])


    def setUp(self):
        self.model = {"x": (0x30, 0x31), "y": (0x41,), "n": 3, "m": -2,
                      "b": True}
        self.consts = ["x", "y", "n", "m", "b"]

    def ev(self, text):
        return n.eval_term(n.parse_term(text), self.model, self.consts)

    def test_core(self):
        self.assertEqual(self.ev("(= x x)"), True)
        self.assertEqual(self.ev("(= x y)"), False)
        self.assertEqual(self.ev("(distinct x y)"), True)
        self.assertEqual(self.ev("(not b)"), False)
        self.assertEqual(self.ev("(and b (not b))"), False)
        self.assertEqual(self.ev("(or (not b) b)"), True)
        self.assertEqual(self.ev("(xor b b)"), False)
        self.assertEqual(self.ev("(=> b (not b))"), False)
        self.assertEqual(self.ev('(ite b "01" "A")'), (0x30, 0x31))

    def test_integers(self):
        self.assertEqual(self.ev("(+ n m)"), 1)
        self.assertEqual(self.ev("(- n m)"), 5)
        self.assertEqual(self.ev("(* n m)"), -6)
        self.assertEqual(self.ev("(- n)"), -3)
        self.assertEqual(self.ev("(< n m)"), False)
        self.assertEqual(self.ev("(<= m m)"), True)
        self.assertEqual(self.ev("(> n m)"), True)
        self.assertEqual(self.ev("(>= n n)"), True)

    def test_word_functions(self):
        self.assertEqual(self.ev("(str.len x)"), 2)
        self.assertEqual(self.ev('(str.++ "0" x)'), (0x30, 0x30, 0x31))
        self.assertEqual(self.ev("(str.at x 1)"), (0x31,))
        self.assertEqual(self.ev("(str.at x 3)"), ())
        self.assertEqual(self.ev("(str.substr x -1 2)"), ())
        self.assertEqual(self.ev('(str.indexof x "1" 0)'), 1)
        self.assertEqual(self.ev('(str.contains x "01")'), True)
        self.assertEqual(self.ev('(str.prefixof y x)'), False)
        self.assertEqual(self.ev('(str.suffixof "1" x)'), True)
        self.assertEqual(self.ev('(str.< x y)'), True)
        self.assertEqual(self.ev('(str.<= x x)'), True)
        self.assertEqual(self.ev('(str.replace x "0" "A")'), (0x41, 0x31))
        self.assertEqual(self.ev('(str.replace_all x "0" "A")'), (0x41, 0x31))
        self.assertEqual(self.ev("(str.is_digit x)"), False)
        self.assertEqual(self.ev('(str.is_digit (str.at x 0))'), True)
        self.assertEqual(self.ev("(str.to_int x)"), 1)
        self.assertEqual(self.ev("(str.from_int 7)"), (0x37,))
        self.assertEqual(self.ev("(str.from_int -1)"), ())
        self.assertEqual(self.ev("(str.to_code y)"), 0x41)
        self.assertEqual(self.ev("(str.from_code 196607)"), (0x2FFFF,))
        self.assertEqual(self.ev("(str.from_code -1)"), ())

    def test_membership(self):
        self.assertEqual(self.ev('(str.in_re x (re.range "0" "A"))'), False)
        self.assertEqual(self.ev('(str.in_re y (re.range "0" "A"))'), True)
        self.assertEqual(self.ev('(str.in_re y re.allchar)'), True)
        self.assertEqual(self.ev("(str.in_re x re.none)"), False)
        self.assertEqual(self.ev('(str.in_re "01" ((_ re.^ 2) (re.++ '
                                   '(str.to_re "0") (str.to_re "1"))))'), False)
        self.assertEqual(self.ev('(str.in_re "01" ((_ re.loop 2 2) '
                                   '(str.to_re "0")))'), False)
        self.assertEqual(self.ev('(str.in_re "00" ((_ re.loop 2 2) '
                                   '(str.to_re "0")))'), True)
        self.assertEqual(self.ev("(str.in_re x (re.comp re.none))"), True)

    def test_rejects_unknown_terms(self):
        for text in ("(str.replace_re x re.all y)", "(unknown x)",
                     "((_ re.foo 1) x)"):
            with self.assertRaises(ValueError, msg=text):
                self.ev(text)


class FixtureIntegrityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.header, cls.colheader, cls.rows = \
            n.read_fixture(n.FIXTURE)

    def test_header_counts(self):
        def count(prefix):
            hits = [ln for ln in self.header if ln.startswith(prefix)]
            self.assertEqual(len(hits), 1, (prefix, self.header))
            return int(hits[0].split()[-1])

        self.assertEqual(count("# rows"), len(self.rows))
        self.assertEqual(count("# models"),
                         sum(1 for r in self.rows if r["kind"] == "model"))
        self.assertEqual(count("# nonmodels"),
                         sum(1 for r in self.rows
                             if r["kind"] == "nonmodel"))

    def test_column_header(self):
        self.assertEqual(self.colheader, "\t".join(n.COLUMNS))

    def test_row_shape(self):
        for r in self.rows:
            self.assertIn(r["kind"], ("model", "nonmodel"))
            if r["kind"] == "model":
                self.assertEqual(r["first_false"], "")
            else:
                self.assertTrue(r["first_false"].isdigit())

    def test_every_row_recomputes_offline(self):
        for r in self.rows:
            kind, ff, consts, model, _ = n.recompute_row(r)
            self.assertEqual(kind, r["kind"],
                             "formula=%r model=%r" % (r["formula"],
                                                      r["model"]))
            self.assertEqual(ff,
                             None if r["first_false"] == ""
                             else int(r["first_false"]))
            self.assertTrue(
                any(n.CONSTANTS[c] == "String" for c in consts))
            self.assertTrue(any(n.CONSTANTS[c] == "Int" for c in consts))
            self.assertTrue(2 <= len(consts) <= 3)

    def test_no_duplicate_formulas(self):
        keys = [(r["formula"], r["model"]) for r in self.rows]
        self.assertEqual(len(set(keys)), len(keys))

    def test_verdicts_are_valid(self):
        for r in self.rows:
            self.assertIn(r["cvc5"], ("", "ok"))
            self.assertIn(r["z3"], ("", "ok"))

    def test_checks_for_never_doubles_the_assert(self):
        # script_for wraps every check element in (assert ...), so an
        # element may never already carry an assert.
        for r in self.rows:
            kind, ff, _consts, _model, _values = n.recompute_row(r)
            row = {"kind": kind,
                   "first_false": 0 if ff is None else ff,
                   "asserts": n.split_top_level(r["formula"][1:-1])}

            for solver in ("cvc5", "z3"):
                for chk, _expected in n.checks_for(row, solver):
                    for a in chk:
                        self.assertFalse(
                            a.lstrip().startswith("(assert "),
                            (solver, a))


if __name__ == "__main__":
    unittest.main(verbosity=2)
