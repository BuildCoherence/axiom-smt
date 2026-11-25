# Quantified instance vectors

Independent reference vectors for the universal-instance kernel in `src/certify/quantified.rs`. Each row pairs an
original universal assertion with a substitution vector and the instance the kernel must reconstruct from the assertion
alone; the planted wrong claim shows a corruption the kernel must refuse.

## Grammar

- Sorts `U`, `V`.
- Constants `ca`, `cb` (sort `U`), `cv` (sort `V`); stand-ins `wu` (sort `U`), `wv` (sort `V`) for an unsubstituted
  occurrence.
- Function `f` (`U -> U`), function `g` (`U V -> U`).
- Predicates `p` (`U -> Bool`), `q` (`U U -> Bool`), `qv` (`U V -> Bool`).
- Equality (`=`) on `U` and `V`; connectives `and`, `or`, `not`, `=>`.
- Nested `forall` and `exists` inside the body, whose binders may shadow a block variable; root universal blocks of one
  to three variables of mixed sorts.

Seven rows (`r1` to `r7`) are written by hand; the rest (`g000` onwards) come from a seeded random generator. In a
generated row every block variable occurs in the body and one occurs at least twice.

## Substitution convention

The vector is in de Bruijn index order: `vector[0]` replaces the innermost bound variable of the instantiated block (the
last binder), the last entry the outermost. Every vector term is closed (no free bound index); the kernel refuses an
open term with `OpenSubstitution`. The kernel only instantiates a block that is the assertion's root; a block under any
connective, or under negation, is refused with `NotARootUniversalBlock`.

## The table

`instances.tsv` is tab-separated with a solver-identity header. Columns: `id`, `assertion`, `vector`, `expected`,
`wrong_kind`, `wrong_vector`, `wrong`, `cvc5_expected`, `z3_expected`, `cvc5_wrong`, `z3_wrong`. The `assertion`,
`expected` and `wrong` fields are SMT-LIB terms; a vector field is one list of closed terms in de Bruijn order; the
solver cells are `sat`, `unsat` or `unknown`.

The expected instance is computed by a plain Python capture-avoiding substituter on named variables, independent of the
kernel's de Bruijn arithmetic. A row is kept only when cvc5 and Z3 both answer `unsat` for
`(and assertion (not expected))`, which shows the instance is entailed.

Each row plants one wrong claim:

- `unsubstituted`: one occurrence of a block variable is replaced by a stand-in before substitution;
- `wrong_term`: one occurrence of a block variable is replaced by a different closed term of its sort;
- `ill_sorted`: one vector entry has the other sort; the substituter refuses it, so `wrong` and the wrong solver cells
  are `-`.

An occurrence plant is made only at a variable that occurs at least twice, since changing a variable's only occurrence
gives another valid instance. An occurrence plant is kept only when at least one solver answers `sat` for
`(and assertion (not wrong))`, which shows it is not entailed. A row whose occurrence plants are all still entailed
falls back to an ill-sorted vector; the header counts these fallbacks and the plants set aside.

## Solvers

cvc5 runs with finite model finding, so it can answer `sat` over the uninterpreted sorts; Z3 runs with its defaults. The
header names each binary by its SHA-256, its version and its flags. The Z3 path must be the solver binary, not a wrapper
script.

## Rulings

The instance is accepted only on exact structural identity. A conclusion that differs only by a commuted equality (or by
the argument order of a non-commutative function) is refused with `ConclusionDiffers`; equality is not treated as
symmetric by the checker.

## Rust test

`src/certify/quantified_table_tests.rs` reads this table, builds each assertion through the fixture builder, parses the
vectors and instances, and confirms every expected instance is `Accepted`, every occurrence plant is
`ConclusionDiffers`, and every ill-sorted vector is `SortMismatch`. It fails on a malformed row, on a row count other
than the header's or below 200, and on a row whose solver cells do not show its claims.
