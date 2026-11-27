# Bounded bit-vector reference vectors

Exhaustive expected answers for the bounded bit-vector signature (widths 1..4), computed by an independent integer
evaluator and confirmed by two reference SMT solvers through ground QF_BV queries. 6860 rows: 2 unary operators (bvneg,
bvnego) x 2^w and 20 binary operators x 4^w per width.

Columns (tab-separated): operator one of: bvneg bvadd bvsub bvmul bvnego bvuaddo bvsaddo bvusubo bvssubo bvumulo bvsmulo
bvsdivo bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge bvequal bvdistinct width 1..4 operands unsigned decimal; one
value for unary operators, two for binary expected evaluator answer: unsigned decimal, or true / false cvc5, z3 ok |
disagree | unverified | empty (not yet confirmed)

ok: the solver's ground query confirmed the row's expected value. disagree: the solver's ground answer contradicts the
evaluator (a finding). unverified: the solver was absent, errored, timed out, or answered unknown.

Semantics: SMT-LIB two's complement; unsigned 0..2^w-1; signed by the top bit; modular add/sub/mul/neg; overflow
predicates true exactly when the exact result does not fit; bvsdivo is two-ary, true iff x is the minimum signed value
and y is -1 (division by zero is false).

Solver binaries are passed as arguments or via AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3; on the development workstation they
sit in the solvers directory of the 2026 SMT-COMP QF_BVFP dataset. The header records each binary's sha256, not its
path. Commands: python3 tools/bench/bv_reference_vectors.py {generate|confirm|check}

## Shift and division vectors (shift-division-vectors.tsv)

Expected answers for the eight shift and division operators of the SMT-LIB FixedSizeBitVectors theory: `bvshl`,
`bvlshr`, `bvashr`, `bvudiv`, `bvurem`, `bvsdiv`, `bvsrem`, `bvsmod`, computed by an independent integer evaluator and
confirmed by the two reference solvers through ground QF_BV queries. 18912 rows: exhaustive at widths 1..4 (every
operand pair, 2720 rows) plus, at the real widths 5 7 8 12 16 24 32 33 64 65 100, per operator the 144 boundary pairs
over the 12 values 0 1 2 3 w-1 w w+1 2^(w-1)-1 2^(w-1) 2^(w-1)+1 2^w-2 2^w-1 (they contain the zero divisor, the
smallest signed value against minus one, and shift amounts just below, at and above the width) and 40 seeded pairs (seed
`<op>:<w>`), 16192 rows.

Columns (tab-separated): `operator` one of the eight; `width` 1..100; `operands` two unsigned decimal integers;
`expected` the evaluator answer as an unsigned decimal integer; `cvc5`, `z3` ok | disagree | unverified | empty (not yet
confirmed). Operands and results are unsigned decimal of any size; a width-100 row carries 33-digit integers.

Semantics: "negative" means the top bit is set and `neg(x) = 2^w - x` modulo `2^w`. `bvshl` is `a * 2^b` modulo `2^w`
when `b < w`, else 0; `bvlshr` is `floor(a / 2^b)` when `b < w`, else 0; `bvashr` is the signed value of `a` shifted
right with sign fill, and by an amount >= w it is 0 for a non-negative `a` and all ones for a negative `a`. `bvudiv` is
`floor(a / b)` when `b` is not 0, else all ones; `bvurem` is `a mod b` when `b` is not 0, else `a`. `bvsdiv` and
`bvsrem` are the four sign cases over `bvudiv` and `bvurem`: the sign of a `bvsrem` result follows the dividend
(`bvsrem a 0 = a`); a `bvsdiv` by zero is all ones for a non-negative `a` and 1 for a negative `a`; the smallest signed
value divided by minus one is itself. `bvsmod` takes `u = bvurem(|a|, |b|)`; `u = 0` gives 0, else the sign follows the
divisor: both non-negative `u`, `a` negative only `neg(u) + b`, `b` negative only `u + b`, both negative `neg(u)`, all
modulo `2^w` (`bvsmod a 0 = a`).

The eight operator-level meanings are `evaluate()` in `tools/bench/bv_shift_division_vectors.py`. The header records the
tool's sha256, each solver binary's sha256 (not its path), its flags, and its version. Solver binaries come from
`AXIOM_BENCH_CVC5` / `AXIOM_BENCH_Z3` or `--cvc5` / `--z3`; the optional run wrapper and CPU affinity come from
`AXIOM_SMT_RUNNER` / `AXIOM_CPU_SET` or `--runner` / `--cpu-set`. Commands:
`python3 tools/bench/bv_shift_division_vectors.py {generate|confirm|check}`.

## Wide vectors (wide-vectors.tsv)

Boundary and seeded expected answers for the bounded bit-vector signature, at widths 1, 2, 8, 63, 64, 65, 128, 257,
computed by an independent integer evaluator and confirmed by the two reference solvers through ground QF_BV queries.
38018 rows over 22 operators: the four word-producing operators (`bvneg`, `bvadd`, `bvsub`, `bvmul`), the seventeen
Boolean operators (the eight comparisons, the seven overflow predicates, `bvequal`, `bvdistinct`), and `bvselect`. The
widths include one bit and several beyond the small inline path (63, 64, 65, 128, 257), so both evaluation paths are
exercised against independent references. Per operator and width: boundary operands (0, 1, all ones, the minimum and
maximum signed value, the values around 2^(w/2)) in all pairs for binary operators, plus a seeded sample of operand
pairs (seed `45327`, 200 per operator and width); `bvselect` uses those words at index 0, the middle index, and w-1.

Columns (tab-separated): `operator` one of the 22; `width` one of 1, 2, 8, 63, 64, 65, 128, 257; `operands` unsigned
decimal, one value for the unary operators, two for the binary operators, and `word,index` for `bvselect`; `expected`
the evaluator answer as an unsigned decimal integer for the word-producing operators, or true / false; `cvc5`, `z3` ok |
disagree | unverified | empty (not yet confirmed). Operands and results are unsigned decimal of any size; a width-257
row carries 78-digit integers.

Semantics: SMT-LIB two's complement; unsigned 0..2^w-1; signed by the top bit; modular add/sub/mul/neg; overflow
predicates true exactly when the exact result does not fit; `bvsdivo` is true iff the first operand is the minimum
signed value and the second is -1 (a zero divisor is false); `bvselect` is the bit at the index, 0 the least
significant.

The 22 operator-level meanings are `evaluate()` in `tools/bench/bv_wide_vectors.py`. The header records the tool's
sha256, each solver binary's sha256 (not its path), its flags, and its version. Solver binaries come from
`AXIOM_BENCH_CVC5` / `AXIOM_BENCH_Z3` or `--cvc5` / `--z3`; the optional run wrapper and CPU affinity come from
`AXIOM_SMT_RUNNER` / `AXIOM_CPU_SET` or `--runner` / `--cpu-set`. Commands:
`python3 tools/bench/bv_wide_vectors.py {generate|confirm|check}`.

## Wide reference vectors (wide-reference-vectors.tsv)

Expected answers for the 35 word-producing, shape, and relational operators of the SMT-LIB FixedSizeBitVectors theory,
at widths 8, 16, 32, 33, 64, 65, 100 — the 28 arithmetic, relational, and overflow operators, plus `concat`, `extract`,
`zero_extend`, `sign_extend`, `repeat`, `rotate_left`, `rotate_right` — computed by an independent integer evaluator and
confirmed by the two reference solvers through ground QF_BV queries. 16867 rows.

Columns (tab-separated): `operator` one of the 35, with the SMT-LIB index clause where the form carries one
(`extract[i,j]`, `zero_extend[k]`, `sign_extend[k]`, `repeat[k]`, `rotate_left[k]`, `rotate_right[k]`); `width` the
operand width, or for `concat` the two operand widths comma-separated, the first operand the high half; `operands`
unsigned decimal, one per operand; `expected` the evaluator answer as an unsigned decimal integer for the word-producing
operators, or true / false; `cvc5`, `z3` ok | disagree | unverified | empty (not yet confirmed). Operands and results
are unsigned decimal of any size; a width-100 row carries 33-digit integers.

Semantics: "negative" means the top bit is set and `neg(x) = 2^w - x` modulo `2^w`; `bvnot` is `2^w - 1 - x`; the
bitwise operators act bit by bit, `bvnand`, `bvnor`, `bvxnor` being the complements of `bvand`, `bvor`, `bvxor`;
`bvcomp` is the one-bit result, 1 iff the operands are equal. `concat` puts its first operand in the high half;
`extract[i,j]` is `floor(a / 2^j)` modulo `2^(i-j+1)`; `zero_extend` and `sign_extend` add bits, the sign extension
filling with the sign bit; `repeat` writes the word k times; the rotate index is taken modulo the width.

Regenerate with `tools/bench/bv_wide_reference_vectors.py` (its `expected()` is the operator-level meaning); the header
records the tool's sha256, each solver binary's sha256 (not its path), its flags, and its version.

## Formula-level vectors (formulas.tsv)

Whole small QF_BV problems for the same signature: variables, one asserted conjunction, and an answer, whose answers
come from the independent integer evaluator plus the two solvers, not from the solver under test. 490 rows: 34 named
cases plus a seeded 456-formula corpus (depth at most 4, 1 to 3 variables, seed 0x0B10F) stratified so every operator
appears in at least 20 formulas, every width in at least 80, at least 35 percent of rows are sat and at least 35 percent
unsat, and at least 40 rows have exactly one satisfying assignment.

Columns (tab-separated): id a stable id; vars space-separated name:width pairs (width 1..4, at most 3); formula ONE
fully parenthesized prefix s-expression over the signature (a constant is (\_ bvN w), a variable is its name); expected
sat or unsat; witness sat rows only, the numerically smallest satisfying assignment as space-separated name=value; count
the number of satisfying assignments (0 for unsat); cvc5, z3 ok | disagree | unverified | empty.

Grammar of the formula column (the root is Boolean): an expression is a variable name, a constant (\_ bvN w), or ( op
expr ... ) with op in the signature. bvneg, bvadd, bvsub, bvmul take same-width word operands and yield a word. bvult,
bvule, bvugt, bvuge, bvslt, bvsle, bvsgt, bvsge and the overflow predicates bvnego, bvuaddo, bvsaddo, bvusubo, bvssubo,
bvumulo, bvsmulo, bvsdivo take word operands and yield Boolean. = is n-ary and homogeneous; distinct takes 2 or 3
same-width words. not takes one Boolean; and, or, xor take two or more Booleans; => takes two Booleans; ite takes
(Boolean, T, T).

The 20 operator-level meanings are evaluate() in tools/bench/bv_reference_vectors.py. The witness is the
lexicographically smallest satisfying assignment, variables in declaration order, values ascending. Regenerate and
verify with python3 tools/bench/bv_formula_vectors.py: generate is deterministic (twice byte-identical); confirm runs
both solvers, asserting each sat row's witness as equalities and, for rows with at most 16 satisfying assignments,
re-asserting the formula with every witness excluded (must be unsat); check recomputes every status, witness, and count
offline with no solver.

## Wide-width reference vectors (wide-reference-vectors.tsv)

Expected answers for the arithmetic, bitwise, comparison, overflow and shape operators at the real widths 8, 16, 32, 33,
64, 65 and 100, computed by an independent integer evaluator and confirmed by both reference SMT solvers through ground
QF_BV queries. The bounded table above is exhaustive at widths 1 to 4; this table adds the real widths the bit-vector
division lane's circuits, trusted compare and independent evaluator are tested against. 16,867 rows.

Columns (tab-separated): operator with its indices (`extract[3,2]`, `sign_extend[37]`, `rotate_left[19]`; `concat` and
the other operators have none) | operand widths, one per operand or `wa,wb` for `concat` | operands, unsigned decimal,
one for unary and `concat` width one, two for binary | expected, the evaluator's answer, unsigned decimal at the result
width or `true` / `false` | cvc5, z3: `ok` | `disagree` | `unverified` | empty (not yet confirmed).

Rows per width: the boundary set 0, 1, 2, `2^(w-1) - 1`, `2^(w-1)`, `2^(w-1) + 1`, `2^w - 2`, `2^w - 1` (8 values); all
64 boundary pairs and 16 seeded pairs per binary operator; the 8 boundary and 16 seeded values per unary operator; shape
operators on their own index sets: `extract` over its (i, j) list, `zero_extend` and `sign_extend` with k in 0, 1, w,
37, `repeat` at widths 1, 3, 8, 33 with k in 1, 2, 3, 5, rotations with k in 0, 1, w-1, w, w+1, `2*w+3`, and `concat` on
fixed operand-width pairs. The order is deterministic; the header pins the tool's `sha256`, both solvers' `sha256`,
versions, flags and per-operator row counts.

Semantics (SMT-LIB FixedSizeBitVectors): unsigned 0..2^w-1; signed by the top bit; modular add/sub/mul/neg; overflow
predicates true exactly when the exact result does not fit; `concat` puts its first operand in the high half, so its
value is `a * 2^(width of b) + b`; `(_ extract i j)` is `floor(a / 2^j) modulo 2^(i - j + 1)`; `_ zero_extend k` keeps
the value and widens to `w + k`; `_ sign_extend k` reinterprets the signed value modulo `2^(w + k)`; `_ repeat k` writes
`a` k times (width `k * w`); `_ rotate_left k` and `_ rotate_right k` rotate by k modulo the width (k may exceed it).

Solver binaries come by argument or via `AXIOM_BENCH_CVC5` / `AXIOM_BENCH_Z3`; on the development workstation they sit
in the 2026 SMT-COMP QF_BVFP dataset's solvers directory (Z3 is the `z3-bin` binary, run with `-in`); the header records
each binary's `sha256` and version, not its path. Regenerate and verify:
`python3 tools/bench/bv_wide_reference_vectors.py {generate|confirm|check}` — `generate` is deterministic (twice
byte-identical), `confirm` checks both solvers asserting each `ok` row as an equality, `check` recomputes every expected
value offline.

## Shape and bitwise vectors (shape-vectors.tsv)

Bounded expected answers for the shape and bitwise families: widths 1..4 exhaustive over every operand pair and every
admitted parameter, plus seeded wide rows at the host-word edge widths 31, 32, 33, 63, 64, 65, 257 and 1024. 4638 rows.
Expected answers come from plain Python integers in tools/bench/bv_shape_vectors.py and are confirmed by cvc5 and Z3
through ground QF_BV queries; a row the solvers disagree on or do not answer fails `confirm` and is never dropped.

Columns (tab-separated): operator, width, params (comma-separated, empty for the bitwise family), operands
(comma-separated unsigned decimals; `concat` lists the high word first, the low word second), expected (unsigned
decimal; the one-bit result of `bvcomp` is 1 or 0), cvc5, z3 (ok | disagree | unverified | empty).

The operator column names zero_extend, sign_extend, rotate_left and rotate_right as `zext`, `sext`, `rotl` and `rotr`;
the solver queries use the full indexed SMT-LIB forms.

Small rows enumerate over the whole admitted parameter range at each width: `extract` over every i >= j, `repeat` over
1..w+1, zero_extend, sign_extend, rotate_left, rotate_right over 0..w+1, `concat` over every pair of small widths. Wide
rows use one seeded operand pair per operator and the boundary parameters 0, 1, w-1, w, w+1 (plus 2^31 and 2^32-1 for
the rotations); wide `concat` covers (w,1), (1,w) and (w,w); wide `extract` covers (0,0), (1,0), (1,1), (w-1,0) and
(w-1,1). Wide `repeat` rows are bounded to a result width of at most 4300 bits, and the wide extension counts stop at
w+1, so the table stays under 600 kB; the 2^31 and 2^32-1 extension counts, whose results cannot be materialized, are
covered by the width-check tests instead.

Semantics: SMT-LIB two's complement; unsigned 0..2^w-1; bit 0 is the least significant bit; `concat` puts its second
argument in the low part; `(_ extract i j)` returns bits j..i; rotations are by n modulo the width. Every row is queried
with the real QF_BV symbols. The header records each solver binary's sha256, not its path. Commands: python3
tools/bench/bv_shape_vectors.py {generate|confirm|check}
