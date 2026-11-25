# Integer reference table

`generated-problems.tsv` is the reference table of quantifier-free linear integer arithmetic problems. Every row was
asked to two independent reference solvers and kept only when both answers agreed; a sat row carries a witness from the
first solver, checked exactly (with exact rationals) against the row's own atoms before keeping. The fixture's header
pins the seed, the two solver binaries by sha256, and the per-group counts of sat and unsat rows.

## Columns

Each row is tab-separated: `id`, `group`, `variables`, `sorts`, `atoms`, `nodes`, `assertions`, `status`, `witness`.

- `sorts`: comma-separated, `Int` or `Real` per variable, so mixed problems exist.
- `atoms`: `;`-separated cells `R,left,lc,right,rc`. `R` is one of `L` (`<=`), `l` (`<`), `G` (`>=`), `g` (`>`), `E`
  (`=`), `D` (distinct). `left` and `right` are comma-separated rational coefficients over the variables; `lc` and `rc`
  are the left and right constants. The atom is `left*x + lc R right*x + rc`.
- `nodes`: `;`-separated; `a,K` asserts atom `K`, `n,K` negates node `K`, and `&,A,B` / `|,A,B` / `>,A,B` / `^,A,B`
  combine nodes `A` and `B` with and, or, implication, xor. Atoms are ite-free by construction.
- `assertions`: comma-separated node indices; the problem is the conjunction.
- `witness`: for sat rows, comma-separated exact rationals (`n` or `n/d`) naming a model; empty for unsat rows.

## Groups

Nine groups, four hundred problems each, seed `20261013`:

- `boxes`: bounded integer variables with a few extra rows, both sides.
- `gcd`: equalities whose coefficients share a common divisor the constant does not share; infeasible over the integers,
  feasible over the reals. Unsat by construction, in single and multiple rows.
- `parity`: a row `c*x <= s` and `c*x >= s` with `s` not a multiple of the row's coefficient gcd, plus box rows over the
  other variables; real-feasible, integer-infeasible, no equality. Unsat by construction.
- `unbounded`: no bound on some integer variable; branch and bound can spin on these, which is the class that needs a
  budget.
- `difference`: difference constraints only, `x - y <= c`, the QF_IDL shape; negative cycles (unsat) and none (sat).
- `large`: coefficients and constants past 2^64, exact arithmetic required.
- `rounding`: strict and rounded bounds over integer variables, the class where rational bounds force rounding of
  integer solutions.
- `mixed`: `Int` and `Real` variables together (QF_LIRA); glue atoms equate an integer variable with a real one, plus
  integer rows and rational rows.
- `clauses`: Boolean structure, clauses over integer atoms, ite-free.

## Logic per group

`difference` is posed as QF_IDL; `mixed` as QF_LIRA; every other group as QF_LIA. Both solvers are run under a time and
memory limit; a row is kept only on agreement.

## Verification

`tools/lia/generated_problems.py check` re-verifies the file: header counts, and an exact rational evaluation of every
sat witness against every assertion. A Rust test in `src/engine/theory/lia/table_tests.rs` asserts the same counts and
re-checks every sat witness with the crate's exact rationals, integral variables included.
