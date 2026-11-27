# Datatype text fixtures

Pinned solver binaries:

| Binary | SHA-256                                                            |
| ------ | ------------------------------------------------------------------ |
| cvc5   | `4c62d48fee2f3ad1addefcd59ced56d12ff118236bf0be77a916a3bea15c9bf8` |
| Z3     | `4f7324cf63c31d6b2915b61e977c719b982b0ab8294876b9225f471cdf571bfb` |

`malformed.tsv` records 96 scripts, the expected typed refusal, and the exact half-open byte span. `valid.tsv` records
69 hand-written terms with their expected sorts. The in-crate tests execute both tables. Sort and function names use
separate namespaces. The former `m045` own-sort constructor is now a valid row; its malformed replacement duplicates an
existing defined function. A term parameter may have the name of a sort; the former `m049` is now valid, and its
replacement checks a sort parameter that shadows its datatype head.

`malformed-results.tsv` retains both solvers' results for all 96 current malformed rows. `classification.tsv` records
the refusal rules and every solver-accepted row against the SMT-LIB 2.6 reference, with sections, line numbers, and
quotes. Open interpretations remain marked open; a profile exclusion is distinguished from a standard syntax error.

`groups.tsv` contains 40 declaration files generated with seed `260610`: 280 datatype declaration groups, including
plain and parametric mutual recursion, enumerations, records, lists, and trees. `terms.tsv` contains 1,500 original
terms, their prepared graph prints, result sorts, and both solvers' answers. Every answer is `unsat` for the original
and printed term's `distinct`, or `xor` for a Boolean term, under the original declarations. Generated let names avoid
every visible name. Match cases retain their order and local binders.

`borderline.tsv` preserves scripts and outcomes for declaration forms and parser differences. An error followed by `sat`
is an error. The global name-uniqueness, argument-only constructor inference, wildcard exclusion, and excluded
declaration forms follow the dormant reader's ruled vocabulary. Solver acceptance does not relax those refusals. The
namespace borderline rows retain both solvers' outcomes for constructors, selectors, declared functions, and sort
symbols that share a spelling. Function-name duplicates remain refused even when a reference solver accepts them.

The printer uses the existing lexical reader to retain a simple name when possible and quotes other names. cvc5 rejects
quoted symbols in match patterns; the fixture records that limitation. Z3 rejects the original combined nine-head
declaration, while accepting its separate groups and the three-head group with differing arities. The generated
comparison files use separate independent groups. The reader accepts the combined form.

`dt_text.py` in `tools/bench/` takes solver paths from `AXIOM_BENCH_CVC5` and `AXIOM_BENCH_Z3` or `--cvc5` and `--z3`.
Its test runs from any directory. The ignored in-crate driver takes `DT_TEXT_PATHS` and `DT_TEXT_OUTPUT`;
`DT_TEXT_NODE_BUDGET` supplies a preparation bound. `DT_TEXT_TERMS` and `DT_TEXT_PRINTED` select term printing.
`DT_TEXT_SIGNATURES` and `DT_TEXT_SIGNATURES_PRINTED` select signature round trips. `DT_TEXT_PRINTED_FILE` prints a
whole file during a one-file driver invocation.

Signature equality compares datatype and declared-sort tables plus function and definition parameter/result sorts; term
bodies are checked by the independent solver comparisons. This module has no public caller and writes no engine store.
