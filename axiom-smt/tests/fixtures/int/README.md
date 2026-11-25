# Integer and mixed Int/Real reference vectors

Expected answers for ground formulas over a fixed bounded signature of exact integers, reals, and total integer division
and modulus by zero, computed by an independent plain-Python reference (integers and fractions.Fraction, written from
the SMT-LIB standard, sharing nothing with the Rust code) and confirmed by two reference SMT solvers through ground
queries. 2337 rows: a seeded 2000-formula corpus plus 321 exhaustive rows plus 16 boundary rows.

Signature: three Int constants ix, iy, iz; one Real constant rx; one Boolean constant cb; one unary function h of Int ->
Int. Every row is fully grounded by its valuation, so each formula has one exact truth value.

Columns (tab-separated): formula a fully parenthesized prefix s-expression over the signature; model the valuation,
semicolon-separated tokens: V<i>=<value> defines the i-th shared value (an integer, a real, or true / false);
C<name>=<i> gives a constant's value; Fh:<i>-><j> a row of h; Dh=<i> its default; Zd<i>-><j> a div-by-zero row
(numerator value to result) and Zd\*=<i> its default, likewise Zm<i>-><j> and Zm\*=<i> for mod; expected true or false;
cvc5, z3 ok | disagree | unverified | empty (not yet confirmed).

ok: the solver's ground query confirmed the row's expected value. disagree: the solver's ground answer contradicts the
reference (a finding). unverified: the solver was absent, errored, timed out, or answered unknown.

Semantics: SMT-LIB Ints and Reals_Ints, exact integers and rationals in lowest terms; +, \*, - are n-ary at Int and at
Real; - is left associative; integer div and mod are Euclidean: for nonzero n, m = n \* q + r with 0 <= r < \|n\|, q is
(div m n) and r is (mod m n), so q is the floor of m / n for positive n and the ceiling for negative n; by zero, div and
mod are total, each reading its own interpretation (row per numerator value, else the default); a real division by zero
never occurs in this table; to_real is the same value, to_int is the floor, is_int is true exactly on integral values; =
and distinct are n-ary over one sort, so a mixed comparison must pass through to_real; comparisons chain left to right
((< a b c) is a < b and b < c); h is applied by its argument value, one row per value, else its default. The zero
interpretations are written in the query as (= (div <numerator> 0) <result>) and (= (mod <numerator> 0) <result>) at the
numerators that occur.

Stratification: every one of the 20 operator kinds appears in at least 100 corpus rows, at least 120 corpus rows reach a
zero divisor of div or mod, at least 120 are mixed through to_real, at least 100 hit a row of h and at least 100 read
its default, and the corpus is about half true and half false. The exhaustive rows cover div and mod at every m and n in
-7 .. 7 (n = 0 through the interpretation), abs on -3 .. 3, to_int and is_int at -5/2, -2, -1/2, 0, 1/2, 2, 5/2, and
every comparison of to_real of an integer in -2 .. 2 with a real in -1 .. 1; the boundary rows cover div and mod of
200-digit integers by small and large negative divisors, abs, to_int of to_real, and to_real at 200 digits.

The 19 operator-level meanings are evaluate() in tools/bench/int_reference_vectors.py. Solver binaries are passed via
AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3; on the development workstation they sit in the solvers directory of the 2026 SMT-COMP
QF_BVFP dataset. The header records each binary's sha256, not its path. Commands: python3
tools/bench/int_reference_vectors.py {generate|confirm|check}; generate is deterministic (twice byte-identical); check
recomputes every expected value offline with no solver; confirm runs both solvers, asserting each row's formula true or
negated and re-asserting the opposite (the two answers must agree on sat / unsat).
