# Array reference vectors

Independent reference for the eager reduction of QF_AX to QF_UF: a fixed table (`array_rows.tsv`) cross-checked against
cvc5 and Z3, plus oracle tools in `tools/bench/array_oracle/` (translator, evaluator, matcher, abstract builder, shared
SMT-LIB reader). Every Rust unit of the array chain is tested against this table offline.

Contents:

- `orig/` — SMT-LIB originals (24 library + 18 hand-written)
- `abstract/` — the same problem with each array sort as a declared sort, select and store as declared functions, and no
  lemmas; text today's reader accepts. Beside each `*.smt2` a `*.roles` role table
- `models/` — lifted array models of the 20 sat admitted rows
- `oracle/` — pinned translation output of the 33 admitted rows, byte-equal to a fresh oracle translation
- `array_rows.tsv` — the table
- `model_check.tsv` — the independent model check: the twenty base models, the lane's single-value alterations, and the
  oracle's falsifying alterations, each written as assertions over the original and answered by both reference solvers
- `synthetic_check.tsv` — a seeded sample of the synthetic evaluation cases, each written as assertions over the
  original and answered by both reference solvers

## Table

Header pins the tool sha256, each oracle file sha256, both solver versions and binary sha256s and flags, and the counts.
Columns:

```
row  logic  cvc5  z3  expected  class  n_instances_raw  n_row  n_other
n_ext  n_defs  n_witnesses  model  oracle
```

- `expected` is `admitted` or `refused`
- `class` is one of `nested`, `interpreted-sort`, `const-array`, `function-over-arrays`; blank when admitted
- `n_instances_raw` counts axiom instances before duplicates are merged (the admission bound is compared with it); the
  lemma counts are blank for refused rows
- `model` is the lifted model in `models/`; blank for unsat rows
- `oracle` is the pinned translation in `oracle/`; blank for refused rows

## Role table

`abstract/<row>.roles`: one tab-separated line per array sort of the original, in file order:

```
<sort name>  <index sort>  <element sort>  <select name>  <store name>
```

Example (`h_adm_two_sorts.roles`):

```
A0	Idx	Elem	sel_0	sto_0
A1	Idx2	Elem	sel_1	sto_1
```

The abstract form declares `<sort name>` as a fresh sort, `<select name> (<sort name> <index sort>) <element sort>` and
`<store name> (<sort name> <index sort> <element sort>) <sort name>` as fresh functions; every original atom and let
binding is kept as-is, and `let` is kept where the reader accepts it (the Rust side shares subterms by construction).

## Lifted model

`models/<row>.lift`: tab-separated lines, values are model symbols (the abstract model's element names):

- `const <name> <value> <sort>` — every constant of the original; array-sorted constants get an array-sort value
  `__AryN_k`
- `row <array> <index value> <element value>` — one line per row of an array-sorted constant
- `default <array sort> <element value>` — exactly one default per array sort

The oracle evaluator re-checks every original assertion against the lift; `check` does this offline.

## The rows

24 library files of the smt-comp-2026 `QF_AX` library, chosen per family by size. A row is named by its family and its
file: the row `storecomm_X` is the library file `non-incremental/QF_AX/storecomm/X.cvc.smt2`, and likewise for the other
families. The fixture with oracle translations stays under 2 MB.

- `cvc_read5` — `cvc/read5.smt2`, chosen by name
- `storecomm` (9) — the nine sat files of the smallest group (`t1_np_nf_ai_00010`); the tenth of that group
  (`storecomm_storecomm_invalid_t1_np_nf_ai_00010_004`, unsat, let-bound) is left out — let-constant coverage is carried
  by the swap file
- `storeinv` (6) — the six smallest of the family (the 888-byte tie broken lexicographically)
- `swap` (8) — the eight smallest, except the third of the 839-byte tie (`swap_invalid_t3_np_nf_ai_00002_005`, its
  assertion shape is duplicated by `002` and `006` under index renaming), in place of which
  `swap_invalid_t3_np_nf_ai_00009_005` (needs let-constants: 14 definition constants in its translation) is included.
  `swap_invalid_t3_np_nf_ai_00002_002` (nested lets) is among the smallest and is kept.

Note: the `_invalid_` files are the sat ones and the plain `_t` files the unsat ones — the names refer to the store
property, not to satisfiability.

18 hand-written rows; per row, the reduction mistake it catches:

| row                   | status                        | catches                                                                                                                                                                                                                                       |
| --------------------- | ----------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `h_adm_rw_theorem`    | admitted, sat                 | read-over-write plus read-through; dropping the L1 instance for the same-index read corrupts the row-lemma count                                                                                                                              |
| `h_adm_unsat`         | admitted, unsat               | no array pair at all: the translation must carry the original assertions untouched; the engine must answer unsat                                                                                                                              |
| `h_adm_distinct3`     | admitted, sat                 | `distinct` over 3 arrays is 3 compared pairs, not a scalar predicate                                                                                                                                                                          |
| `h_adm_distinct4`     | admitted, sat                 | `distinct` over 4 arrays is 6 pairs                                                                                                                                                                                                           |
| `h_adm_chained_eq`    | admitted, sat                 | chained `(= a b c)` decomposes into 2 compared pairs                                                                                                                                                                                          |
| `h_adm_ite`           | admitted, sat                 | array-sorted `ite`, also as the array of a store: instances under `ite` must be emitted                                                                                                                                                       |
| `h_adm_let_arr`       | admitted, sat                 | store under `let`: the let-bound array is a named constant; instances under the let must be emitted                                                                                                                                           |
| `h_adm_two_sorts`     | admitted, sat                 | two index sorts in one problem: per-sort numbering must not be mixed                                                                                                                                                                          |
| `h_adm_one_elem`      | admitted, sat                 | a model that gives one element: solvers answer sat/sat; the reduction's sat is right because the lifted model (one row plus the shared default) satisfies every original assertion, and no array comparison exists, so zero lemmas are needed |
| `h_ref_bool_elem`     | refused: interpreted-sort     | Bool element sort is not a declared sort; the model lift is undefined for built-in sorts                                                                                                                                                      |
| `h_ref_bool_idx`      | refused: interpreted-sort     | Bool index sort: the index-set closure is undefined for built-in sorts                                                                                                                                                                        |
| `h_ref_const_plain`   | refused: const-array          | `(as const ...)` store-all: the eager scheme has no const-array axioms; cvc5 needs `--arrays-exp` for it                                                                                                                                      |
| `h_ref_const_store`   | refused: const-array          | store over a const array                                                                                                                                                                                                                      |
| `h_ref_fun_arg`       | refused: function-over-arrays | a declared function with an array argument                                                                                                                                                                                                    |
| `h_ref_fun_ret`       | refused: function-over-arrays | a declared function with an array result                                                                                                                                                                                                      |
| `h_ref_fun_elem_only` | refused: function-over-arrays | a function over element sorts only: QF_AX has constants only, any function symbol is refused                                                                                                                                                  |
| `h_ref_nested_elem`   | refused: nested               | an array sort as the element sort of an array sort                                                                                                                                                                                            |
| `h_ref_nested_idx`    | refused: nested               | an array sort as the index sort of an array sort                                                                                                                                                                                              |

## Tool

`tools/bench/array_reference_vectors.py` (standard library only):

- `generate` — recompute the offline columns, rewrite the table
- `confirm` — run cvc5 and Z3 over every original, compare with the table; a disagreement or no-answer fails
- `check` — recompute every row offline, without a solver, fail on any difference; the header pins the tool and oracle
  hashes
- `flip-check` — prove a wrong expected value cannot stand: alter each lemma kind of every admitted translation (swapped
  L2 indices, dropped index-equality disjunct, changed L1 element, a witness used twice, dropped/negated extensionality
  and definition lemmas, dropped witness) — the matcher must refuse each; alter model cells of every sat row — at least
  five alterations per row must falsify an original assertion, alterations that leave it true are counted apart
- `abstract` — build the abstract form and role table of one original

Solvers are located by `AXIOM_BENCH_CVC5` / `AXIOM_BENCH_Z3` (or `--cvc5` / `--z3`); the run wrapper and CPU affinity by
`AXIOM_SMT_RUNNER` / `AXIOM_CPU_SET` (or `--runner` / `--cpu-set`). `test_array_reference_vectors.py` covers the table,
the abstract builder, the matcher refusals and the model evaluation.

## Model check

`tools/bench/array_model_check.py` (standard library only; the oracle reader, evaluator and translator as pinned
modules):

- `--mode models` (the default) — write the twenty base models, the lane's single-value alterations, and the oracle's
  falsifying alterations as assertions over the original QF_AX, and ask both reference solvers. Writes `model_check.tsv`
  (one row per model: its id, kind, detail, and the two solver verdicts).
- `--mode synthetic` — the synthetic evaluation check (below).

A row without two answers, or with a solver disagreement, is reported and fails the tool. Solvers are located by
`AXIOM_BENCH_CVC5` / `AXIOM_BENCH_Z3` (or `--cvc5` / `--z3`); the run wrapper and CPU affinity by `AXIOM_SMT_RUNNER` /
`AXIOM_CPU_SET` (or `--runner` / `--cpu`). `test_array_model_check.py` covers the pinned fixtures and the
model-to-assertions translation.

The pinned `model_check.tsv`: twenty base models sat by both; the single-value alterations split 136 (vetoed, unsat by
both) and 273 (accepted, sat by both); and the oracle's 574 falsifying alterations unsat by both. The Rust lane pins the
counts and every row's verdict (`model_check_tests`), and a cross-check pins the Rust evaluator's veto of each of the
oracle's 574 (`the_oracle_falsifying_alterations_are_vetoed_by_the_rust_lane` in the seam tests).

## Synthetic evaluation check

`tools/bench/array_model_check.py --mode synthetic` writes a seeded sample of the synthetic evaluation cases (the
`array_eval` deep test's universe) as assertions over the QF_AX skeleton and asks both reference solvers; every verdict
must equal the kernel's and both solvers'. Writes `synthetic_check.tsv`.

The sample rule and seed are pinned here: **3,000** cases drawn by **seed 20261014** from the full **94,608**-case
universe, enumerated in the deep test's order (the 18 x 18 array-value assignments, then its 62 terms — 42 array terms
probed at 3 indices and 20 scalar terms — then both assertions), with a seeded uniform sample taken. The same seed and
rule regenerate the same rows; `test_array_model_check.py` pins the sample, the rule, and the verdicts, and
`the_reference_solvers_agree_with_the_kernel_on_a_seeded_sample` pins them against the kernel.

## Generated problems

`array_generated_problems.py` imports the reference tool and keeps its pinned bytes unchanged.
`generate --seed N --out-dir DIR` writes original QF_AX problems, their chain abstract forms and role tables, and a
deterministic `problems.tsv` containing relative names and input hashes. The generated problems stay outside the
repository. The default seed is recorded in `generated-summary.tsv`; `--per-group N` makes a smaller diagnostic sample.

The eight admitted groups contain 5,000 problems, with half intended sat and half intended unsat in each group:
three-to-five-array `distinct` (1,000), array `ite` in select/store/equality (1,000), different index sorts (1,000),
shared index sorts (400), all constants of an index or element sort pairwise equated (400), stores under nested lets and
Boolean structure (400), compared long store chains over shared indices (400), and unused arrays plus aliases read at
different indices (400). Assertion counts range from 2 to 40. The alias group retains 150 plain array aliases read at
two syntactically different indices, each with an array-ite store theorem, plus 50 unsat distinct symbol renamings of a
saved admitted alias template with an abnormal end. The saved assertions and declarations are retained; only symbol
names and status metadata change. Equating named constants does not constrain unnamed domain elements in every possible
model.

The 200 interpreted-sort, nested-array, and non-role-function controls retain their table refusal reasons. Another 50
restore the declared-sort constant-array controls, and 20 make the constructor meaning decide unsat. The chain input
builder array_problem_abstract.py preserves constructor applications as declared functions and records that function in
a sixth role column; none marks an absent constructor. Admission refuses a constructor role before checking interpreted
index or element sorts. The pinned reference builder and table remain unchanged. The harness also reads existing
five-column roles, whose constructor role is absent.

`judge --out-dir DIR` runs cvc5 and Z3 on every original, including controls. Solver paths come from
`AXIOM_BENCH_CVC5`/`AXIOM_BENCH_Z3` or `--cvc5`/`--z3`; the optional wrapper and affinity come from
`AXIOM_SMT_RUNNER`/`AXIOM_CPU_SET` or `--runner`/`--cpu-set`. Each solver has a 60-second internal limit, a 120-second
kill limit, and a 16,000,000-KiB virtual-memory limit. Z3 receives the original on standard input with `-in`. cvc5 uses
the reference flags, including `--arrays-exp` for the controls. Binary versions, binary hashes, and the seed are
recorded in the summary header. Per-problem stdout, stderr, return codes, timings, and configurations remain beside the
generated set.

The common solver answer supplies the expected status. Disagreements and missing answers remain in `kept-apart.json`
with their full originals and logs; they are omitted only from the agreed-status manifest. Separate manifests drive the
existing Rust harness for admitted problems and refusal controls. Intended statuses are generator checks, never
substitutes for the judges. `test_array_generated_problems.py` checks two complete byte-identical generations, group
counts and syntax, both intended statuses, directory independence, solver discovery, input hashes, and retained
disagreements.

The driver's `table` mode reads `array_rows.tsv` itself, rebuilds chain abstracts from the originals, runs them through
the existing Rust harness, and writes every status, refusal-reason, validation, or oracle-count difference in full.
`--require-certified` also requires certificates for unsat rows. Its `run --stop-on-wrong` mode stops on a wrong
unplanted status and records the problem before scheduling further inputs. Budgets remain the harness defaults unless
its explicit budget flags are supplied. An abnormal end produces an `abnormal` row, a separate total, an entry in
`abnormal-paths.list`, and a non-zero driver exit. A caught abnormal end is normalized without its message; a non-zero
process exit takes precedence over a written answer. The `audit` mode counts saved row files and process exit records
without running a solver or opening its logs. Rows bind to unique manifest keys and file identities; the manifest
supplies the expected status. Returned file and declared fields must match that binding. Right requires engine agreement
and evaluation for sat, matching for unsat, and certification when `--require-certified` is selected. An answer missing
a required check is counted as `answered, not shown` and makes the exit non-zero. Cached rows require a zero-exit
completion for the same key; an unfinished or unsuccessful process is run again. `--cache-source` reuses compatible
completed rows from a read-only saved run. Legacy completions bind through the pinned manifest hash and exact per-file
input list.
