# Single-variable string-constraint membership vectors

Reference table for the string membership kernel. Each row is the constraints of **one** string variable and the
expected answer, `sat` or `unsat`, as decided by both pinned solvers (cvc5 and Z3) on the row written as SMT-LIB. A row
the two solvers disagree on, or one of them does not answer, is kept apart in `kept-apart.tsv` and never dropped from
the count.

## Columns

| column        | meaning                                        |
| ------------- | ---------------------------------------------- |
| `id`          | stable row identifier (`m00000`, ...)          |
| `constraints` | the constraint set, in the compact DSL (below) |
| `expected`    | `sat`, `unsat`, or blank (kept apart)          |
| `cvc5`        | cvc5's verdict on the row                      |
| `z3`          | Z3's verdict on the row                        |

The header lines (`#`) name the generator and each solver by the SHA-256 of its file, and count the rows.

## The constraint DSL

One line per row; constraints separated by `;`. Every node is `name(args)`:

- constraints: `in(expr)`, `notin(expr)`, `eq([..])`, `neq([..])`
- expressions: `none()`, `all()`, `allchar()`, `tore([..])`, `range(lo, hi)`, `concat(e, e)`, `union(e, e)`,
  `inter(e, e)`, `diff(e, e)`, `star(e)`, `plus(e)`, `opt(e)`, `comp(e)`, `pow(n, e)`, `loop(lo, hi, e)`
- a word is a code-point list, e.g. `tore([97, 98])` is the word `ab`

The fifteen operators mirror the SMT-LIB RegLan operators: `concat` is `re.++`, `comp` is the unary `re.comp`
(complement), `pow(n, e)` is `(_ re.^ n) e`, and `loop(lo, hi, e)` is `(_ re.loop lo hi) e`.

## Generation

`tools/bench/membership_reference_vectors.py` builds the rows deterministically (a fixed seed): boundary cases, a
guaranteed block for every one of the fifteen operators, random constraint sets, and extra blocks guaranteeing at least
a hundred complement rows and a hundred negative rows. `generate` runs both solvers over the rows and fills `expected`;
`check` re-verifies the table offline (structure, solver agreement, coverage); `confirm` takes the kernel's
`witnesses.tsv` and `cores.tsv` (written by the table test under the scratch logs) and has both solvers confirm every
witness (the row plus `(assert (= x witness))` is `sat`) and every core (the core's constraints alone are `unsat`).

The alphabet of the generated words is `a`, `b`, `c` (code points 97, 98, 99); expressions are at most four deep; loop
and power bounds stay small so the reference builds are bounded.
