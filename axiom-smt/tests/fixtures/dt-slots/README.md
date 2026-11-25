# Slot reduction fixtures

- `blocksworld_*.smt2`: three SMT-LIB 2026 `QF_DT/20230720-blocksworld` benchmarks (Federico Mora, 2023; CC BY 4.0),
  byte-for-byte: an UNSAT unrolling of zero steps and of one step, and a SAT unrolling of one step.
- `critique-*.smt2`: scripts that are SAT (z3 and cvc5) but whose naive slot reduction is UNSAT. Each file's head
  comment names the hole; the validator must refuse every one, and the CLI must never answer `unsat` on them.
