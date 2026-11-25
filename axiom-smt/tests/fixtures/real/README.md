# Bounded real-UF reference vectors

Expected answers for ground formulas over a fixed bounded signature of exact reals, uninterpreted functions, and total
division by zero, computed by an independent plain-Python reference (fractions.Fraction, written from the SMT-LIB
standard, sharing nothing with the Rust code) and confirmed by two reference SMT solvers through ground queries. 3834
rows: a seeded 2000-formula corpus plus 1826 exhaustive rows plus 8 boundary rows.

Signature: three Real constants cx, cy, cz; one Boolean constant cb; one declared-sort constant cg over sort U with two
distinct members a and b; one binary uninterpreted function f of Real x Real -> Real; one unary uninterpreted function g
of Real -> U. Every row is fully grounded by its valuation, so each formula has one exact truth value.

Columns (tab-separated): formula a fully parenthesized prefix s-expression over the signature; model the valuation,
semicolon-separated tokens: V<i>=<value> defines the i-th shared value (a real, true / false, or U0 / U1); C<name>=<i>
gives a constant's value; F<name>:<args>-><i> a function row; D<name>=<i> a function's default; Z<i>-><j> a
division-by-zero row (numerator value to result) and Z\*=<i> its default; expected true or false; cvc5, z3 ok | disagree
| unverified | empty (not yet confirmed).

ok: the solver's ground query confirmed the row's expected value. disagree: the solver's ground answer contradicts the
reference (a finding). unverified: the solver was absent, errored, timed out, or answered unknown.

Semantics: SMT-LIB Real, exact rationals in lowest terms; numerals and decimals denote the same rational (0.5 is 1/2);
+, \*, - are n-ary; - is left associative; comparisons chain ((< a b c) is a < b and b < c); = is n-ary at one sort;
distinct is pairwise over values; ite, not, and, or, xor are at every sort; => is right associative; division is total:
(/ x 0) is some value, read from the model's division interpretation (row per numerator value, else the default); a
function is applied by its argument values, one row per value combination, else its default. Division by zero is written
in the query as (/ <numerator> 0.0), and the members of U as the distinct constants a and b.

Stratification: every operator kind appears in at least 100 corpus rows, at least 100 corpus rows hit a function row, at
least 100 hit a function default, at least 60 reach a zero divisor, and the corpus is about half true and half false.
The exhaustive rows cover every kind over a small value set {-2, -1/2, 0, 1/3, 1, 3/2} including every three-operand
chainable comparison; the boundary rows cover 200-digit numerators and denominators, a 30-place decimal, and exactness
rows (0.1 + 0.2 = 0.3; 1/3 \* 3 = 1).

The 18 operator-level meanings are evaluate() in tools/bench/real_reference_vectors.py. Solver binaries are passed via
AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3; on the development workstation they sit in the solvers directory of the 2026 SMT-COMP
QF_BVFP dataset. The header records each binary's sha256, not its path. Commands: python3
tools/bench/real_reference_vectors.py {generate|confirm|check}; generate is deterministic (twice byte-identical); check
recomputes every expected value offline with no solver; confirm runs both solvers, asserting each row's formula true or
negated and re-asserting the opposite (the two answers must agree on sat / unsat).
