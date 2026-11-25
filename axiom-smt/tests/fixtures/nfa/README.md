# NFA reference vectors

Independent expected membership answers from `tools/bench/nfa_reference_vectors.py`, cross-checked with cvc5 and Z3;
ground truth for the NFA library operations (union, concatenation, star, intersection, complement, emptiness). The
tracked fixture holds only the rows a solver answered: the seeded membership sample plus every emptiness row. Header: 14
`#` lines (tool sha256, seeds, solver versions + binary sha256, flags, counts), then 6 column names, then one row per
record:

kind: `member` (per expression+word) or `empty` (per expr); expr: SMT-LIB syntax; word: code-point list (`[97,98]`,
blank for `empty`); expected: `true`/`false` (member) or `empty`/`nonempty` (blank when not decidable by bounded
enumeration); cvc5 / z3: solver verdicts, blank until `confirm`. For `empty` rows with a blank `expected`, the reference
is the two-solver agreement.

Regenerate: `generate` (tracked, no solvers; `--full --out /tmp/x` for the full table), `confirm` (fill cvc5/z3; solvers
via AXIOM_BENCH_CVC5 / AXIOM_BENCH_Z3), `check` (offline recompute + row-set integrity). Solvers are named in the header
by binary sha256; `generate` is deterministic (byte-identical); membership is confirmed on the seeded sample, emptiness
on every row.
