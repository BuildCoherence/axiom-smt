# Solver notes (findings)

Where a reference solver accepts or answers differently from the logic's rule. In every case, our refusal (or
acceptance) is the standard's rule; the solvers are the lenient ones.

## Linearity (the twenty borderline forms, `borderline-linear.smt2`)

- **02** `(* (+ 1 2) x)`: z3 rejects (it does not fold `(+ 1 2)` to a constant before the linearity check). cvc5
  accepts, and the logic's text says the product is linear (the constant folds). **We accept, matching cvc5 and the
  logic.**
- **04** `(/ x 0)`: z3 gives `unknown` (it does not error on a division by a zero constant). cvc5 errors, and the
  logic's text says division by a zero constant is refused. **We reject (the logic's rule); z3 is lenient.**

## Evidence B (the malformed forms, `malformed.smt2`)

Thirteen of the sixty-one malformed forms are accepted by at least one solver (the other forty-eight are refused by
both, matching us). In each, our refusal is the standard's rule; the solvers are lenient:

| form             | accepted by | why it is not the logic's rule                                      |
| ---------------- | ----------- | ------------------------------------------------------------------- |
| `(=> b b b)`     | cvc5, z3    | `=>` is binary; the solvers fold n-ary `=>`                         |
| `(and b)`        | cvc5, z3    | `and` is n-ary ≥2; 1-arg is malformed, the solvers accept it        |
| `(or b)`         | cvc5, z3    | `or` is n-ary ≥2; same                                              |
| `(< x)`          | z3          | `<` is binary (or a chain ≥2); 1-arg is malformed, z3 is lenient    |
| `(<= x)`         | z3          | same                                                                |
| `(>= x)`         | z3          | same                                                                |
| `(xor b)`        | z3          | `xor` is n-ary ≥2; z3 is lenient                                    |
| `(= b x)`        | z3          | `=` requires same-sort; Bool vs Real is a sort error, z3 is lenient |
| `(distinct b x)` | z3          | `distinct` requires same-sort; z3 is lenient                        |
| `(< b x)`        | z3          | `<` requires same-sort; z3 is lenient                               |

## Reference solvers (pinned by sha256)

| solver | sha256                                                             |
| ------ | ------------------------------------------------------------------ |
| cvc5   | `4c62d48fee2f3ad1addefcd59ced56d12ff118236bf0be77a916a3bea15c9bf8` |
| z3     | `4f7324cf63c31d6b2915b61e977c719b982b0ab8294876b9225f471cdf571bfb` |
