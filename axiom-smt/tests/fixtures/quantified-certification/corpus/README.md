# Quantified reference corpus

A seeded corpus of closed SMT-LIB quantified formulas, each pinned to a fixed finite interpretation, with the expected
truth of every formula under that interpretation. Every formula is confirmed by **cvc5** and **Z3** (both decide and
agree with the expected value on script A = pinning + formula and script B = pinning + negated formula).

## Contents

- `manifest.tsv` — corpus header, one row per tracked file:
  `id<TAB>kind<TAB>rel_path<TAB>sha256<TAB>line_count<TAB>expected_count` (`kind` is `model` or `obligations`).
- `summary.tsv` — one row per interpretation: `id<TAB>kind<TAB>elements<TAB>obligations<TAB>true_count<TAB>false_count`.
- `interpretations/<id>/model.tsv` — the interpretation, machine-readable.
- `interpretations/<id>/obligations.tsv` — the formulas and expected truths.

## Model file format (`model.tsv`)

Tab-separated, one fact per line, no JSON, no nesting:

- `sort <name> <e0,e1,...>` — a sort and its elements, in fixed order (comma-separated, no spaces).
- `sym <name> <result_sort> <arg0,arg1,...>` — a symbol; `result_sort` is a sort name or `Bool`; the args are sort names
  or `Bool` (empty for a constant).
- `fact <name> <arg-values> <value>` — one table row; `<arg-values>` is empty for a constant, otherwise the
  element/`true`/`false` values comma-separated; `<value>` is an element name or `true`/`false`.

## Obligations file format (`obligations.tsv`)

Tab-separated, one closed formula per line:

`<obligation-id> <TAB> <SMT-LIB formula> <TAB> <true|false>`

`<obligation-id>` is `<interp-id>.o<0-7>`; `<true|false>` is the expected truth of the formula under the interpretation.

## Formula language

`forall`, `exists` (1–3 binders, any of the uninterpreted sorts or `Bool`); `not`, `and`, `or`, `=>`, `xor`, `ite`, `=`
(Bool–Bool), `distinct` (3 args); `let`; nested function applications; equality between terms of an uninterpreted sort.
Shadowing (a binder over a variable or over a constant name), vacuous binders, and `forall`/`exists` in both directions
of alternation are all exercised.

## Confirmation

Each obligation is confirmed by both solvers on both scripts. Only confirmed obligations are tracked; timeouts,
`unknown`, and disagreements would be recorded and listed (there are none in this corpus). See the corpus report for
solver versions, flags, and hashes.
