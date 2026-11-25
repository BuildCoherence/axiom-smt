# Real-text reader fixtures

Fixtures for the dormant linear-Real text reader (`src/elaboration/real_syntax.rs`). Each file records what the reader
prepares or refuses, and how the reference solvers answer the same forms. Nothing here is read by the public API; it is
test-side evidence only.

## Files

- `malformed.smt2` — the malformed forms the reader refuses, one per `;` comment line, each with the reader's typed
  error kind. The preamble declares the same symbols the reader test uses. A solver that accepts one of these is a
  finding recorded in `solver-notes.md`.
- `borderline-linear.smt2` — twenty borderline product/division forms, each with the reader's linearity decision and the
  two solvers' answers.
- `solver-notes.md` — the findings (where a solver accepts or answers differently from the logic's rule).

## Reference solvers (pinned by sha256)

| solver | sha256                                                             |
| ------ | ------------------------------------------------------------------ |
| cvc5   | `4c62d48fee2f3ad1addefcd59ced56d12ff118236bf0be77a916a3bea15c9bf8` |
| z3     | `4f7324cf63c31d6b2915b61e977c719b982b0ab8294876b9225f471cdf571bfb` |

Example form: `(assert (= 0 (* (+ 1 2) x)))` — a folded constant times a variable, linear under the rule that folds
arithmetic on literals first.
