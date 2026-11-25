# Quantified Skolem vectors

Independent reference pairs for the Skolem witness step in `src/certify/quantified.rs`. Each row pairs an assertion with
one Skolemizable block in it and the Skolemized assertion the step must reconstruct from the assertion alone; the
planted wrong step shows a corruption the step must refuse.

## Grammar

The grammar of `tests/fixtures/quantified-instances/`: sorts `U` and `V`, constants `ca`, `cb`, `cv`, functions `f` and
`g`, predicates `p`, `q`, `qv`, equality, `and`, `or`, `not`, `=>`, and nested `forall` and `exists`. Most assertions
sit under a universal block, so a nested block has a universal context. Witnesses are named `sk0`, `sk1`, ... in de
Bruijn order: `sk<i>` is the witness of the block's variable with index `i`, and has identity `i` in a fresh stream.

## Skolemization

The block is an existential in positive position or a universal in negative position, reached from the root through
`not`, `and`, `or` and `=>` and through universal context only. The Skolemized assertion replaces the block by its body,
with each block variable replaced by its witness applied to every enclosing universal variable, outermost first. It is
computed by a Python Skolemizer on named variables with capture-avoiding substitution, independent of the checker's de
Bruijn arithmetic. A block whose variables share a name with an enclosing binder, or whose enclosing binders share a
name, is not chosen.

## The table

`pairs.tsv` is tab-separated with a solver-identity header. A path is a list of argument positions from the root, a
quantifier's body being position 0. A witness cell lists `(name (argument sorts) result (dependency indices))` per block
variable in de Bruijn order; a dependency index is the enclosing variable's de Bruijn index at the block.

A row is kept only when cvc5 and Z3 each give the original and the Skolemized assertion the same decided answer (`sat`
or `unsat`) and answer `unsat` for `(and skolemized (not original))`: the pair is equisatisfiable, and the Skolemized
assertion entails the original. The header counts the rows set aside.

Each row plants one wrong step:

- `constant_witness`: the witnesses drop their dependencies; the step refuses it with `WrongDependencies`;
- `reversed`: a block of the wrong polarity, Skolemized the same way; refused with `PolarityMismatch`;
- `wrong_occurrence`: one witness occurrence in the conclusion becomes an original constant; refused with
  `ConclusionDiffers`.

## Solvers

cvc5 runs with finite model finding; Z3 runs with its defaults. The header names each binary by its SHA-256, its version
and its flags. The Z3 path must be the solver binary, not a wrapper script.

## Rust test

`skolem_table_rows_are_checked` in `src/certify/quantified_table_tests.rs` reads this table, builds each assertion
through the fixture builder, and confirms each Skolem step is accepted on a fresh stream and each planted wrong step is
refused with its kind's refusal. It fails on a malformed row, on a row count other than the header's or below 200, on a
missing wrong kind, and on a row whose solver cells do not show the pair equisatisfiable.
