---
type: architecture
component: axiom-division-gate
lifecycle: implemented
shape: [service, pipeline]
summary: "The division gate inventories the release, runs bounded pilots, and judges six entry conditions from retained receipts."
owns:
  - axiom-smt/tools/bench/division_gate.py
  - axiom-smt/tools/bench/all_logic_admission.py
  - axiom-smt/tools/bench/admission_source.py
  - axiom-smt/tools/bench/division_pilot.py
  - axiom-smt/tools/bench/test_division_gate.py
  - axiom-smt/tools/bench/test_all_logic_admission.py
  - axiom-smt/tools/bench/test_division_pilot.py
  - axiom-smt/tools/bench/division_sweep.py
  - axiom-smt/tools/bench/test_division_sweep.py
  - axiom-smt/tools/bench/division_scramble.py
  - axiom-smt/tools/bench/test_division_scramble.py
  - axiom-smt/tools/bench/fixtures/division-gate/**
---

# Division gate — `axiom-smt/tools/bench/division_gate.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The division gate inventories the release, runs bounded pilots, and judges six entry conditions from retained receipts.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"all_logic_admission.py, summary.json, division_gate.py, division_pilot.py, division_scramble.py, division_sweep.py, reports/"| G
    B["bench_cache.py"]:::neighbour -->|"division_scramble.scramble"| G
    subgraph this["axiom-smt/tools/bench"]
        G["Division gate"]:::component
    end
    G -->|"canonical_json, digest, DIVISIONS, SEEDS"| S["Selection materializer"]:::neighbour
    G -->|"REFERENCE_BINARIES"| Q["qbench.py"]:::neighbour
    G -->|"execute, model-validation report"| M["full_corpus/model_validation.py"]:::neighbour
    G -->|"Limits"| P["Proof supervision"]:::neighbour
    G -->|"fuzz ledger rows"| F["fuzz_qf_uf.py"]:::neighbour
    G -->|"single-query answers, unsat cores, capture preparation"| C["axiom-smt binary"]:::neighbour
    G -->|"typecheck exit codes"| D>"Dolmen"]:::external
    G -->|"core answers"| R>"cvc5, Z3"]:::external
    G -->|"seed inputs from originals"| X>"SMT-COMP scrambler"]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the gate's operator, its Python neighbours, and the solvers, scrambler, and checker it
launches.

## 1. Boundary

### Owns

| Area              | Files                        | Responsibility                                                                                       |
| ----------------- | ---------------------------- | ---------------------------------------------------------------------------------------------------- |
| Release inventory | `all_logic_admission.py`     | The command freezes, shards, and summarizes one row per release member and declared benchmark.       |
| Source reading    | `admission_source.py`        | The reader scans bytes, adjudicates source validity with Dolmen, and classifies the command profile. |
| Gate evaluation   | `division_gate.py`           | The evaluator imports receipts and reports each condition as `pass`, `fail`, or `incomplete`.        |
| Pilot runner      | `division_pilot.py`          | The runner freezes a pilot schedule, launches pinned runs, assembles gate input, and replays it.     |
| Division sweep    | `division_sweep.py`          | The runner pins every original and seeded input and runs them one job per core.                      |
| Scrambling        | `division_scramble.py`       | The tool checks the official scrambler against the retained seed inputs and writes the absent ones.  |
| Admission profile | `fixtures/division-gate/**`  | The profile lists the commands and option pairs the official scrambler accepts.                      |
| Checks            | `test_*.py` beside the tools | The checks exercise denominators, pins, receipt imports, faults, and replay.                         |

### Does not own

- **Model checking** — `axiom-smt/tools/bench/full_corpus/model_validation.py` runs Dolmen on candidate models under
  proof supervision. No architecture doc covers it; its report schema is the reference.
- **Fuzz generation** — `axiom-smt/tools/bench/fuzz_qf_uf.py` generates cases and writes the hash-chained ledger that
  the gate imports.
- **Official selection and seeds** — `axiom-selection-materializer` owns the division map, the selected identities, and
  the scrambler seeds.
- **Developer flow** — `axiom-smt/docs/user-flows/division-protocol.md` states the operator steps.

### Dependency direction

The gate imports the inventory reader and the selection materializer. The pilot imports the gate, never the reverse. The
benchmark cache calls the scrambler helper to prepare shared Single Query and Incremental inputs.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                         | Consumer                               | Counterpart        | Contract                                                                                                                                                         |
| ---------------------------- | -------------------------------------- | ------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `all_logic_admission.py`     | Benchmark operator                     | external           | The command freezes a protocol, runs resumable shards, and writes per-row axes without solving any input.                                                        |
| `summary.json`               | Benchmark operator                     | external           | The summary counts every inventory row per logic and axis, and states whether the inventory is complete.                                                         |
| `division_gate.py`           | Benchmark operator                     | external           | The command writes one report with six independent condition verdicts and a separate pilot verdict.                                                              |
| `division_pilot.py`          | Benchmark operator                     | external           | The command freezes, runs, reports, and replays one pilot schedule; replay exits nonzero on any verdict mismatch.                                                |
| `division_sweep.py`          | Benchmark operator                     | external           | The command freezes, runs, reports, replays one sweep, adopts matching model reports, and binds default-build fuzz ledgers; a wrong answer stops later launches. |
| `division_scramble.py`       | Benchmark operator                     | external           | The command validates the scrambler or scrambles absent seed inputs, and writes one receipt; a mismatch exits nonzero.                                           |
| `reports/`                   | Benchmark operator                     | external           | Each pilot report holds the gate verdicts for the base receipts or for one named fault laid over them. See I-14.                                                 |
| `division_scramble.scramble` | `axiom-smt/tools/bench/bench_cache.py` | axiom-solver-batch | The function returns official seeded bytes or a refusal reason. Optional incremental mode passes `-incremental true` and prepends `:print-success true`.         |

## 3. Operational shape

### Service

| Route/Operation                       | Outcome classes                                                         | Terminal states                                                |
| ------------------------------------- | ----------------------------------------------------------------------- | -------------------------------------------------------------- |
| `all_logic_admission.py freeze`       | Pinned protocol, or a hash mismatch                                     | `protocol.json`, or no output directory                        |
| `all_logic_admission.py run`          | Complete shards, spent attempts, or a changed pin                       | Shard rows and receipts, or refusal                            |
| `division_gate.py`                    | Six verdicts, each `pass`, `fail`, or `incomplete`                      | One report file                                                |
| `division_pilot.py freeze`            | Pinned schedule and hashed declaration, or too few originals            | `protocol.json`, or no output directory                        |
| `division_pilot.py run`, `fault-run`  | Receipt per launched entry, or a refused pin                            | Receipts and ledger events                                     |
| `division_pilot.py candidate-cores`   | Core receipt per UNSAT entry, or an error receipt                       | Core receipts                                                  |
| `division_sweep.py run`               | Receipt per launched entry, a refused pin, or a wrong answer            | Receipts and ledger events, or a stop                          |
| `division_sweep.py run --stage cores` | Core receipt per declared sample entry, or a core a reference calls SAT | Core receipts, or a stop                                       |
| `division_scramble.py validate`       | Every retained seed input reproduced, or named mismatches               | Validation receipt; nonzero exit on a mismatch                 |
| `division_scramble.py scramble`       | Per row and seed: validated, scrambled, refused, or differing           | Seed inputs and a run receipt; nonzero exit on differing bytes |
| `division_scramble.scramble`          | Single Query or Incremental preparation, or a missing/refused source    | Prepared bytes, or a refusal reason                            |
| `division_pilot.py replay`            | Every retained verdict reproduced, or a named mismatch                  | Exit status zero, or nonzero with mismatches                   |

### Pipeline

1. Inventory freeze pins the release archives, organizer files, profile, Dolmen, candidate, and inventory code.
2. Inventory shards read each archive by member order and write one row per member and declared benchmark.
3. Pilot freeze picks originals by label hash, pins each seed input and both builds, and hashes the risk declaration.
4. Pilot sweep runs the default build on each pinned entry under `SWEEP_SECONDS` and the memory limit.
5. Pilot audit reruns every UNSAT answer on the certify build and validates every SAT model through the model path.
6. Fault runs write planted evidence into a separate fault directory beside the base receipts.
7. Pilot cores run the unsat-core build on the track form of each UNSAT entry and re-solve each returned core.
8. Scrambler validation re-scrambles every retained seed input from its original and seed and compares the bytes.
9. Scrambling writes each row's absent seed inputs and keeps each refusal as a receipt row. The shared byte helper also
   prepares incremental inputs with the official incremental option and success prefix.
10. Sweep freeze pins every original, the seed inputs it schedules, the builds, and the hashed risk declaration.
11. Sweep freeze may schedule each selected row's primary-seed input at `SELECTION_SECONDS` and declare a core sample.
12. Sweep runs execute originals in plain competition mode and seed inputs in track mode, one job per core.
13. Selection-limit runs repeat each scheduled input at `SELECTION_SECONDS` under their own stage.
14. Sweep cores run the declared sample through the track's core path and re-solve each core with cvc5 and Z3, all under
    `SELECTION_SECONDS`.
15. Sweep stop halts every later launch after the first wrong answer or SAT core.
16. Assembly reads the inventory population and the retained receipts into one gate input.
17. Evaluation judges the six conditions independently and counts a wrong answer from every sweep run.
18. Replay re-assembles every retained report's inputs and compares the verdicts.

## 4. Invariants

### I-1. Every release member and declared benchmark keeps exactly one inventory row.

A member that drops out of the inventory shrinks the admission denominator. The gate then passes a division whose
unreadable inputs nobody counted.

Guard: test:test_inventory_keeps_every_archive_member_and_fixed_denominator,
test:test_parts_partition_an_archive_without_loss.

### I-2. The four inventory axes are adjudicated independently, and reader disagreement is `unadjudicated`.

A source verdict that borrows the candidate's capability hides malformed inputs behind solver refusals. A forced verdict
on disagreement misreports the population.

Guard: test:test_source_logic_profile_and_capability_are_independent, test:test_independent_readers_must_agree.

### I-3. The command profile accepts exactly the commands and option pairs the official scrambler accepts.

A broader profile admits inputs the competition never sends. A narrower profile leaves admissible rows unadjudicated and
outside the admission evidence.

Guard: test:test_profile_follows_the_official_scrambler, test:test_profile_rules. See: § 5.

### I-4. A changed candidate, inventory code, source pin, or run input stops launches before they run.

Rows from two different candidates or readers in one inventory describe no single configuration. A run on a changed
input or build attributes its answer to the wrong entry. The refused entry stays missing under I-6.

Guard: test:test_changed_candidate_fails_before_launch,
test:test_an_input_changed_after_the_schedule_is_frozen_is_refused. See: § 3 "Pilot sweep".

### I-5. A preparation run never counts as solved admission evidence.

A capture that never solved an input proves only that the reader accepted the input. Counting the capture as admission
passes inputs whose solve path never ran.

Guard: test:test_preparation_emits_no_status_and_never_runs_solver, test:test_admission_counts_only_solved_runs.

### I-6. A missing or refused run stays in its condition's denominator as missing.

A refused pin that silently drops its row raises the observed fraction. The pilot then reports a clean schedule that
never ran in full.

Guard: test:test_missing_row_keeps_denominator_and_gate_incomplete,
test:test_refused_entry_stays_in_the_denominator_as_missing.

### I-7. A receipt whose hash or schema differs fails only the condition that imports the receipt.

An evaluator that trusts a rebound receipt credits evidence nobody produced. An evaluator that aborts on one broken
receipt hides the verdicts of the other conditions.

Guard: test:test_one_broken_receipt_fails_only_its_condition,
test:test_model_validation_reports_are_imported_by_hash_and_schema.

### I-8. Every unsound fuzz classification on an eligible binary fails the fuzzing condition.

A wrong answer counted as noise lets a soundness fault reach the division. The fuzz ledger's classification text names
the fault kind in its first token.

Guard: test:test_unresolved_fuzz_disagreement_blocks_gate, test:test_fuzz_ledger_import_checks_row_hashes.

### I-9. A malformed or unsatisfying model fails cross-mode consistency on every track.

A Single Query division that ignores a broken model credits a SAT answer that the Model Validation track scores as an
error.

Guard: test:test_malformed_and_unsatisfying_models_fail_cross_mode,
test:test_dolmen_models_stand_for_sat_answers_outside_model_validation.

### I-10. The expected-value test judges only a risk declaration hashed before the first observation.

A bound chosen after the runs fits the observed errors. The expected-value verdict then states the data back instead of
a prior commitment.

Guard: test:test_probability_declaration_errors_fail_closed, test:test_report_retains_the_declaration_it_judged.

### I-11. The seeds of one original count as one trial in the risk bound.

Seed variants share one benchmark's difficulty. Counting each seed as a trial shrinks the error bound below the evidence
and admits a division too early.

Guard: test:test_confidence_and_division_risk_are_not_query_rate.

### I-12. Coverage follows every logic the division requires.

A population drawn from one logic of a multi-logic division passes a gate the other logics never faced.

Guard: test:test_qf_uf_subset_cannot_gate_qf_equality_with_qf_ax.

### I-13. Only retained-run evidence passing all six conditions enters a division, and a pilot never enters.

A fixture or a pilot that sets `division_entered` admits a division on evidence sized for a schedule check.

Guard: test:test_clean_fixture_passes_every_condition_but_never_enters,
test:test_pilot_report_never_enters_the_division.

### I-14. Replay re-derives every retained pilot verdict from the retained receipts alone.

A verdict that replay cannot reproduce rests on state outside the receipts. A cold consumer then cannot audit the
report.

Guard: test:test_replay_reproduces_retained_verdicts_and_names_a_tampered_one. See: § 3 "Replay".

### I-16. A wrong answer from any sweep run, original or seeded, fails the sweep, and the first one stops launches.

A sweep that counts only seed runs credits a division whose originals the candidate answers wrongly. Launches after a
wrong answer spend the run budget on a candidate the sweep has already failed.

Guard: test:test_wrong_answer_on_an_original_run_fails_the_sweep,
test:test_missing_input_is_refused_and_the_first_wrong_answer_stops_launches. See: § 3 "Sweep stop".

### Retired

- High-water: I-16.
- I-15 — retired; folded into I-4, which names the same pin rule for every launch.

## 5. Decisions and alternatives

- **The command profile follows the official scrambler's parser, not a reading of the rules text.** The scrambler
  rewrites `declare-const` to `declare-fun` and exits on any `set-option` pair outside `:print-success false` and
  `:produce-unsat-cores true`. A rules-text reading left 74,199 `declare-const` rows unadjudicated and admitted nine
  QF_NIA inputs that open with `(set-option :produce-models true)`. Rejected: a rules-text profile, which disagrees with
  the bytes the competition sends.
- **A certify-build rerun audits UNSAT answers at Lemma level and never reaches full strength.** The certify build
  checks each certificate during the run and turns a rejection into `unknown`. Without SAT LRAT the certificates
  condition stays `incomplete`. Rejected: counting the Lemma audit as full strength, which overstates what the checker
  sees.
- **Outside the Model Validation track, a Dolmen-valid model stands for a SAT answer's cross-mode check.** No
  [Answer Certifier](../../../../docs/GLOSSARY.md#answer-certifier) runs for QF_UF SAT answers. Rejected: accepting only
  Answer Certifier verdicts, which leaves every SAT answer unchecked although Dolmen checks the model.
- **The pilot hands the model-validation path four cores from the pilot's own affinity.** The supervised path pins a
  fixed core set by default, and the shared workstation reserves those cores elsewhere. Rejected: editing the shared
  default, which changes every other campaign's supervision.
- **Fault evidence lives beside the base receipts and overlays them only in a named report.** The base report stays
  reproducible, and each fault report shows one condition failing through one real run. Rejected: mixing planted runs
  into the base receipts, which taints the base verdicts.
- **Originals run in plain competition mode; seed inputs run in their track mode.** The single-query profile refuses an
  original's `set-info` commands and missing `:print-success` prefix with `(error "command failed")`, so a track-mode
  run of an original tests the profile rather than the solver. Rejected: prepending the track prefix to each original,
  which rewrites the bytes the receipt pins.
- **Seed inputs come from SMT-COMP's own scrambler, accepted only after it reproduces every retained seed input.** The
  scrambler's name order and printed bytes follow its lexer's token stream, so a rewritten lexer that tokenizes one
  quoted symbol or comment differently yields other bytes than the competition sends. The sweep protocol pins the
  binary's hash, its validation receipt, and the receipt of the run that wrote the inputs. Rejected: a lexer written
  from the SMT-LIB grammar, whose agreement with the competition's bytes no retained file can prove for constructs the
  retained inputs lack.
