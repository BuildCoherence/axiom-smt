# reference-vectors.tsv

Expected answers for exact polynomial arithmetic and real-root structure, computed by an independent evaluator (Python
`fractions`/ints only, no SymPy) and confirmed row-by-row by SymPy 1.14.0 (pure-python ground types).

## Columns (tab-separated, one row per fact)

`kind, poly_a, poly_b, aux, root_index, interval, expected`

- poly_a / poly_b:
  - multivariate (MVP): terms `"[e0,e1,e2]coef"` in canonical order joined by `|`; canonical rational `coef` (integer or
    n/d, d>0); zero -> `0`.
  - univariate (UV): dense ascending-degree list `"c0;c1;...;cn"`; zero -> `0`.
- aux: deriv variable 0/1/2 | eval point `"a|b|c"` | compare 2nd-root index | `""`.
- root_index: zero-based ascending index among distinct real roots, or `""`.
- interval: open rational interval `"lo,hi"` | singleton `"@r"` | `""`.
- expected: per kind (below).

## Row kinds

- add/sub/mul/sq/deriv/eval: expected = MVP normal form, or a rational (eval).
- ident: expected = `ZERO` | `SAME` | `DIFFERENT` (AC2 exact-arithmetic identities).
- roots: expected = `n=<distinct>|mult=<m0,m1,..>|sqf=<UV>` (sqf primitive, positive LC).
- root_interval: `interval` isolates root `root_index` of poly_a; expected = `1`.
- sign: expected = `-1` | `0` | `+1` of poly_b at the root named by poly_a/root_index.
- compare: expected = `less` | `equal` | `greater`, poly_a root `root_index` vs poly_b root `aux`.

## Regenerate

    python3 axiom-smt/tools/num/reference_vectors.py generate --out reference-vectors.tsv
    python3 axiom-smt/tools/num/reference_vectors.py check --fixture reference-vectors.tsv
    python3 axiom-smt/tools/num/reference_vectors.py confirm --fixture reference-vectors.tsv

The same seed gives byte-identical output; the header pins tool sha256, seed, SymPy version, grounds; `check` refuses
malformed/duplicate/missing rows.

# resultant-vectors.tsv

Expected answers for the resultants and discriminants of the elimination kernel, computed by an independent evaluator
(Python `fractions`/ints only, no SymPy: the Sylvester matrix's determinant over the polynomial ring of the remaining
variables) and confirmed row-by-row by SymPy 1.14.0 (pure-python ground types).

## Columns (tab-separated, one row per fact)

`kind, poly_a, poly_b, var, expected`

- poly_a / poly_b: an MVP cell in the format above (univariate rows use only the first exponent).
- var: 0 | 1 | 2, the eliminated variable's index.
- expected: an MVP cell, the value under the kernel's conventions.

## Row kinds

- res: deg >= 1 in var for both operands; the two references agree.
- res_common: the operands share a factor; expected 0.
- res_lcpoly: at least one leading coefficient in var is a polynomial.
- res_wide: integer coefficients of at least 100 digits.
- res_swap: an operand-exchange pair; both orders appear.
- res_const_f / res_const_g: one operand a nonzero constant; expected `c ** deg(the other)`.
- res_zero_f_const / res_zero_g_const: one operand 0, the other a nonzero constant; expected 1.
- res_zero_zero: both 0; expected 0.
- res_zero_f / res_zero_g: one operand 0, the other nonconstant; expected 0.
- disc: m = deg(poly_a, var) >= 2; expected the kernel discriminant.
- disc_lin: m < 2; expected 1.

Conventions fixed in the kernel: `res(c, g) = c ** deg(g)` for a nonzero constant c; res(0, c) = res(c, 0) = 1 for a
nonzero constant c; res(0, 0) = 0; res(0, g) = res(f, 0) = 0 whenever the other operand is not a nonzero constant;
`res(g, f) = (-1) ** (deg f * deg g) * res(f, g)`; disc(f) = 1 for m < 2. Rows carrying a convention where SymPy's own
value differs (0 for every zero-operand resultant, and for the discriminant of a polynomial constant in the eliminated
variable) are kept in the table and marked by kind.

One known SymPy 1.14.0 defect is corrected, not bent: its `resultant` is sign-wrong when deg(poly_a, var) < deg(poly_b,
var) and the product of the degrees is odd (its subresultant PRS swaps the operands without the exchange factor); the
generator calls it in the order that avoids the swap and transports the value by the exchange identity.

## Regenerate

    python3 axiom-smt/tools/num/resultant_vectors.py generate --out resultant-vectors.tsv
    python3 axiom-smt/tools/num/resultant_vectors.py check --fixture resultant-vectors.tsv
    python3 axiom-smt/tools/num/resultant_vectors.py confirm --fixture resultant-vectors.tsv

The same seed gives byte-identical output; the header pins tool sha256, seed, SymPy version, grounds and row count;
`check` refuses malformed, duplicate or missing rows.
