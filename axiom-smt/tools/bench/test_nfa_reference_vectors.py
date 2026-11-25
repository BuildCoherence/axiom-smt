#!/usr/bin/env python3
"""Unit tests for the independent regular-language membership evaluator and the
offline fixture check.  Offline: no solver is run."""

import importlib.util
import tempfile
import unittest
from pathlib import Path


MODULE_PATH = Path(__file__).with_name("nfa_reference_vectors.py")
_spec = importlib.util.spec_from_file_location("nfa_reference_vectors", MODULE_PATH)
n = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(n)

NONE = ("none",)
ALL = ("all",)
ALLCHAR = ("allchar",)
A = 97  # 'a'
B = 98  # 'b'
NUL = 0
S0 = 0xD800   # low surrogate
S1 = 0xDFFF   # high surrogate
A0 = 0xE000   # first non-surrogate astral
F = 0xFFFF
P = 0x10000   # first astral
MAXCP = 0x2FFFF


def T(w):
    return ("tore", tuple(w))


def RNG(lo, hi):
    return ("range", (lo,), (hi,))


def mem(r, w):
    return n.mem(r, tuple(w))

# (expression, word, expected) -- hand-derived.
MEM_CASES = [
    # atoms
    (NONE, (), False),
    (NONE, (A,), False),
    (ALL, (), True),
    (ALL, (A, B, A), True),
    (ALLCHAR, (A,), True),
    (ALLCHAR, (), False),                       # rejects empty word
    (ALLCHAR, (A, B), False),                   # rejects two-symbol word
    (T(()), (), True),
    (T(()), (A,), False),
    (T((A,)), (A,), True),
    (T((A,)), (B,), False),
    (T((A, B)), (A, B), True),
    (T((A, B)), (B, A), False),
    (T((A, B)), (A,), False),
    # range
    (RNG(A, B), (A,), True),
    (RNG(A, B), (B,), True),
    (RNG(A, B), (NUL,), False),
    (RNG(B, A), (A,), False),                  # reversed range is none
    (RNG(B, A), (), False),
    (RNG(B, A), (B,), False),
    (("range", (A, B), (99,)), (99,), False),   # two-char endpoint is none
    (("range", (A,), (A, B)), (A,), False),      # two-char endpoint is none
    # union
    (("union", T((A,)), T((B,))), (A,), True),
    (("union", T((A,)), T((B,))), (B,), True),
    (("union", T((A,)), T((B,))), (NUL,), False),
    # concatenation
    (("concat", T((A,)), T((B,))), (A, B), True),
    (("concat", T((A,)), T((B,))), (B, A), False),
    (("concat", T((A,)), T((B,))), (A,), False),
    (("concat", T(()), T((A,))), (A,), True),   # empty left
    (("concat", T(()), T((A,))), (), False),
    (("concat", T((A,)), T(())), (A,), True),   # empty right
    (("concat", T((A,)), T(())), (), False),
    # star
    (("star", T((A,))), (A, A, A), True),
    (("star", T((A,))), (), True),
    (("star", T((A,))), (B,), False),
    (("star", T(())), (), True),                # star of nullable {eps}
    (("star", T(())), (A,), False),
    (("star", NONE), (), True),                 # star of none is {eps}
    (("star", NONE), (A,), False),
    (("star", RNG(A, B)), (A, B, A), True),
    (("star", RNG(A, B)), (NUL,), False),
]

MEM_CASES += [
    # plus
    (("plus", T((A,))), (A,), True),
    (("plus", T((A,))), (A, A), True),
    (("plus", T((A,))), (), False),
    (("plus", T(())), (), True),                # plus of {eps} is {eps}
    (("plus", T(())), (A,), False),
    # opt
    (("opt", T((A,))), (), True),
    (("opt", T((A,))), (A,), True),
    (("opt", T((A,))), (B,), False),
    (("opt", T((A,))), (A, A), False),
    # inter
    (("inter", ALLCHAR, T((A,))), (A,), True),
    (("inter", ALLCHAR, T((A,))), (B,), False),
    (("inter", ALL, NONE), (), False),           # all & none is none
    (("inter", T((A,)), ("comp", T((A,)))), (A,), False),   # a & ~a is none
    (("inter", T((A,)), ("comp", T((A,)))), (B,), False),
    (("inter", RNG(A, B), RNG(B, 99)), (B,), True),
    (("inter", RNG(A, B), RNG(B, 99)), (A,), False),
    # comp
    (("comp", T((A,))), (A,), False),
    (("comp", T((A,))), (B,), True),
    (("comp", T((A,))), (), True),
    (("comp", ALL), (), False),                  # complement of all is none
    (("comp", ALL), (A,), False),
    (("comp", ALL), (NUL,), False),
    (("comp", ALLCHAR), (), True),
    (("comp", ALLCHAR), (A,), False),
    (("comp", ALLCHAR), (A, B), True),
    (("comp", ("comp", T((A,)))), (A,), True),   # double complement
    (("comp", ("comp", T((A,)))), (B,), False),
    # diff
    (("diff", ALLCHAR, T((A,))), (A,), False),
    (("diff", ALLCHAR, T((A,))), (B,), True),
    (("diff", ALLCHAR, T((A,))), (NUL,), True),
    (("diff", ALLCHAR, T((A,))), (A, B), False),
    (("diff", NONE, T((A,))), (A,), False),
    (("diff", T((A,)), T((A,))), (A,), False),   # a - a is none
    (("diff", T((A,)), T((A,))), (B,), False),
    # power (re.^)
    (("power", T((A,)), 0), (), True),           # re.^ 0 is {eps} only
    (("power", T((A,)), 0), (A,), False),
    (("power", T((A,)), 0), (A, A), False),
    (("power", T((A,)), 2), (A, A), True),
    (("power", T((A,)), 2), (A,), False),
    (("power", T((A,)), 2), (A, A, A), False),
    (("power", ALL, 0), (), True),
    (("power", ALL, 0), (A,), False),
    (("power", ("union", T(()), T((A,))), 2), (), True),
    (("power", ("union", T(()), T((A,))), 2), (A,), True),
    (("power", ("union", T(()), T((A,))), 2), (A, A), True),
    (("power", ("union", T(()), T((A,))), 2), (A, A, A), False),
    # loop
    (("loop", T((A,)), 0, 1), (), True),
    (("loop", T((A,)), 0, 1), (A,), True),
    (("loop", T((A,)), 0, 1), (A, A), False),
    (("loop", T((A,)), 1, 2), (), False),
    (("loop", T((A,)), 1, 2), (A,), True),
    (("loop", T((A,)), 1, 2), (A, A), True),
    (("loop", T((A,)), 1, 2), (A, A, A), False),
    (("loop", T((A,)), 2, 1), (), False),       # loop (2,1) is none
    (("loop", T((A,)), 2, 1), (A,), False),
    (("loop", ALL, 0, 1), (), True),            # loop(all,0,1) is all
    (("loop", ALL, 0, 1), (A, B), True),
    # deeper compositions
    (("concat", ("star", T((A,))), T((B,))), (A, A, B), True),  # a*b
    (("concat", ("star", T((A,))), T((B,))), (B, A), False),
    (("concat", ("star", T((A,))), T((B,))), (B,), True),
    (("concat", ("star", T((A,))), T((B,))), (A,), False),
    (("union", T((A, B)), ("star", T((NUL,)))), (A, B), True),
    (("union", T((A, B)), ("star", T((NUL,)))), (NUL, NUL), True),
    (("union", T((A, B)), ("star", T((NUL,)))), (A,), False),
]

# surrogate / non-ASCII code points are ordinary symbols
MEM_CASES += [
    (ALLCHAR, (S0,), True),                    # surrogate is a one-char word
    (ALLCHAR, (S1,), True),
    (ALLCHAR, (P,), True),
    (T((S0,)), (S0,), True),
    (T((S0,)), (S1,), False),
    (T((S0, S1)), (S0, S1), True),             # two-symbol surrogate word
    (T((S0, S1)), (S0,), False),
    (RNG(S0, S1), (S0,), True),                # surrogate range
    (RNG(S0, S1), (S1,), True),
    (RNG(S0, S1), (A0,), False),
    (RNG(S0, S1), (NUL,), False),
    (ALL, (P,), True),                         # astral single symbol
    (ALL, (MAXCP,), True),
    (("comp", T((P,))), (P,), False),
    (("comp", T((P,))), (NUL,), True),
    (("star", RNG(S0, S1)), (S0, S1), True),
    (("star", RNG(S0, S1)), (A0,), False),
    (("power", T((P,)), 2), (P, P), True),
    (("power", T((P,)), 2), (P,), False),
]

# (expression, expected_emptiness_string) over the ASCII corpus words.
EMPTY_CASES = [
    (NONE, "empty"),
    (ALL, ""),                                  # unbounded: expected blank
    (ALLCHAR, ""),                             # charset unbounded: blank
    (T(()), "nonempty"),
    (T((A,)), "nonempty"),
    (RNG(A, B), "nonempty"),
    (RNG(B, A), "empty"),                      # reversed range is empty
    (("range", (A, B), (99,)), "empty"),        # two-char endpoint is empty
    (("union", NONE, NONE), "empty"),
    (("union", NONE, T((A,))), "nonempty"),
    (("inter", T((A,)), T((B,))), "empty"),    # {a} & {b} is empty
    (("inter", T((A,)), ALLCHAR), "nonempty"),
    (("comp", ALL), "empty"),                  # comp(all) is empty
    (("comp", T((A,))), ""),                   # unbounded: blank
    (("power", T((A,)), 0), "nonempty"),       # {eps}
    (("power", NONE, 2), "empty"),             # none^2 is empty
    (("loop", T((A,)), 2, 1), "empty"),        # loop (2,1) is empty
    (("star", NONE), "nonempty"),              # {eps}
]


class EvaluatorTests(unittest.TestCase):
    def test_membership_hand_derived(self):
        for expr, word, expected in MEM_CASES:
            self.assertEqual(
                mem(expr, word), expected,
                msg="mem(%s, %s)" % (n.smte(expr), word))

    def test_membership_count(self):
        self.assertGreaterEqual(len(MEM_CASES), 40)

    def test_emptiness_hand_derived(self):
        for expr, expected in EMPTY_CASES:
            self.assertEqual(
                n.expected_emptiness(expr, n.ascii_words()), expected,
                msg="expected_emptiness(%s)" % n.smte(expr))

    def test_smte_roundtrip_known(self):
        self.assertEqual(n.smte(ALLCHAR), "re.allchar")
        self.assertEqual(n.smte(T(())), '(str.to_re "")')
        self.assertEqual(n.smte(T((97, 98))), '(str.to_re "ab")')
        self.assertEqual(n.smte(RNG(A, B)), '(re.range "a" "b")')
        self.assertEqual(n.smte(("power", T((A,)), 0)),
                         '((_ re.^ 0) (str.to_re "a"))')
        self.assertEqual(n.smte(("loop", T((A,)), 2, 1)),
                         '((_ re.loop 2 1) (str.to_re "a"))')
        self.assertEqual(n.smte(("tore", (0xFFFF,))),
                         '(str.to_re "\\u{ffff}")')


class FixtureCheckTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.path = Path(cls._tmp.name) / "fx.tsv"
        n.generate(cls.path)

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def _write_mutated(self, rows):
        out = Path(self._tmp.name) / ("mut_%d.tsv" % (hash(tuple(id(r) for r in rows[:3])) % 100000))
        n.write_fixture(out, rows)
        return out

    def test_check_passes_on_generated_fixture(self):
        self.assertEqual(n.check(self.path), [])

    def test_check_detects_changed_value(self):
        rows = n.read_fixture(self.path)[2]
        for r in rows:
            if r["kind"] == "member":
                r["expected"] = "false" if r["expected"] == "true" else "true"
                break
        errs = n.check(self._write_mutated(rows))
        self.assertTrue(any(e[0] == "mismatch" for e in errs), errs)

    def test_check_detects_missing_row(self):
        rows = n.read_fixture(self.path)[2]
        rows.pop(7)
        errs = n.check(self._write_mutated(rows))
        self.assertTrue(any(e[0] == "missing" for e in errs), errs)

    def test_check_detects_duplicate_row(self):
        rows = list(n.read_fixture(self.path)[2])
        rows.append(dict(rows[7]))
        errs = n.check(self._write_mutated(rows))
        self.assertTrue(any(e[0] == "duplicate" for e in errs), errs)

    def test_tracked_is_seeded_sample_of_full(self):
        with tempfile.TemporaryDirectory() as d:
            tracked = Path(d) / "t.tsv"
            full = Path(d) / "f.tsv"
            n.generate(tracked)
            n.generate(full, full=True)
            tk = n.read_fixture(tracked)[2]
            fl = n.read_fixture(full)[2]
            tk_m = sum(1 for r in tk if r["kind"] == "member")
            tk_e = sum(1 for r in tk if r["kind"] == "empty")
            fl_m = sum(1 for r in fl if r["kind"] == "member")
            fl_e = sum(1 for r in fl if r["kind"] == "empty")
            self.assertEqual((tk_m, tk_e), (4000, 3024))
            self.assertEqual((fl_m, fl_e), (120264, 3024))
            tracked_set = set((r["kind"], r["expr"], r["word"]) for r in tk)
            full_set = set((r["kind"], r["expr"], r["word"]) for r in fl)
            self.assertTrue(tracked_set <= full_set)


if __name__ == "__main__":
    unittest.main(verbosity=2)
