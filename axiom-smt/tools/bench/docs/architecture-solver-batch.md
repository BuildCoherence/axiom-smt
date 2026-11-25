---
type: architecture
component: axiom-solver-batch
lifecycle: implemented
shape: [service, pipeline, store]
summary: "The solver batch caches measured competition runs and compares integration builds against a fixed baseline set."
owns:
  - axiom-smt/tools/bench/bench_cache.py
  - axiom-smt/tools/bench/batch.py
  - axiom-smt/tools/bench/batch_set.py
  - axiom-smt/tools/bench/test_bench_cache.py
  - axiom-smt/tools/bench/test_batch.py
  - axiom-smt/tools/bench/sets/batch-2026-10/**
---

# Solver batch — `axiom-smt/tools/bench/bench_cache.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The solver batch caches measured competition runs and compares integration builds against a fixed baseline set.

```mermaid
flowchart LR
    W["Solver worker"]:::external -->|"bench_cache.py run, bench_cache.py validate, rows.jsonl"| B
    C["Integration controller"]:::external -->|"batch.py, batch_set.py, rows.jsonl, trend.jsonl, sets/batch-2026-10/**"| B
    subgraph this["axiom-smt/tools/bench"]
        B["Solver batch"]:::component
    end
    B -->|"source-keyed binaries"| H["head_binary.py"]:::neighbour
    B -->|"whole-core holds and measurement receipts"| L["core_lease.py"]:::neighbour
    B -->|"official input preparation"| P["Division gate"]:::neighbour
    B -->|"selected archive members"| M["Selection materializer"]:::neighbour
    B -->|"raw inputs and published answers"| D>"Local benchmark datasets"]:::external
    B -->|"track arguments and prepared bytes"| S["axiom-smt binary"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The solver batch connects workers and the integration controller to retained measurements and competition
inputs.

## 1. Boundary

### Owns

| Area            | Files                                  | Responsibility                                                                                                      |
| --------------- | -------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
| Run cache       | `bench_cache.py`                       | The runner prepares inputs, deduplicates measurements, validates answers, and manages complete physical-core holds. |
| Comparison      | `batch.py`                             | The command compares baseline and integration results, attributes changes, and appends trend summaries.             |
| Set preparation | `batch_set.py`                         | The command draws seeded candidates, warms the baseline, and freezes stratified manifests.                          |
| Fixed inputs    | `sets/batch-2026-10/**`                | The manifests identify decided files, undecided files, incremental histories, and a separate fresh pool.            |
| Checks          | `test_bench_cache.py`, `test_batch.py` | The tests exercise identity, concurrent reuse, answer provenance, measurement receipts, sampling, and acceptance.   |

### Does not own

- **Solver answers** — `axiom-smt/src/` implements the solver and its competition routes.
- **Build caching** — `axiom-smt/tools/bench/head_binary.py` pins source inputs and publishes release binaries.
- **Resource allocation** — `axiom-smt/tools/bench/core_lease.py` owns allocator state, scopes, and hardware counters.
- **Official preparation** — `axiom-division-gate` owns the scrambler helper and its incremental preparation option.
- **Archive extraction** — `axiom-selection-materializer` owns the selected-member extraction helper.
- **Operator commands** — callers configure dataset roots and core allocation, then invoke the cache, comparison and
  set-preparation commands described here.

### Dependency direction

The solver batch imports binary caching, allocation, scrambler preparation, archive extraction, and reference-fleet hash
helpers. Workers invoke the cache commands. The integration controller invokes comparison and set preparation.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                      | Consumer                              | Counterpart        | Contract                                                                                                                                                 |
| ------------------------- | ------------------------------------- | ------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `bench_cache.py run`      | Solver worker                         | external           | The command measures uncached keys under owned physical cores and returns retained rows.                                                                 |
| `bench_cache.py validate` | Solver worker                         | external           | The command resolves raw identities and returns positional truth verdicts with protocol and termination diagnostics.                                     |
| `batch.py`                | Integration controller                | external           | The command builds track binaries, compares paired inputs, and appends trend summaries. Reports name acceptance, attribution, and fresh-file identities. |
| `batch_set.py`            | Integration controller                | external           | The command warms baseline candidates and writes seeded, division-weighted manifests with preparation failures listed separately.                        |
| `sets/batch-2026-10/**`   | Integration controller                | external           | The manifests bind `sq:` and `inc:` identities to configured roots; raw bytes determine preparation and validation identities.                           |
| `rows.jsonl`              | Solver worker, Integration controller | external, external | Each append retains the key, raw and prepared identities, answers, resource receipts, return code, and log location.                                     |
| `trend.jsonl`             | Integration controller                | external           | Each append records build identities, unit attribution, per-logic decisions, instruction ratio, and the fresh-draw delta.                                |

## 3. Operational shape

### Service

| Operation       | Outcome classes                                                                     | Terminal states                               |
| --------------- | ----------------------------------------------------------------------------------- | --------------------------------------------- |
| Cache run       | Cache hit, measured attempt, preparation failure, or interruption without a receipt | Retained row, or an exception without a row   |
| Validation      | Correct, contradictory, unverified, or undecided answers                            | Positional verdicts and execution eligibility |
| Set preparation | Filled strata, preparation failures, or an exhausted population                     | Fixed manifests, or an error                  |
| Comparison      | Accepted, rejected, or an input mismatch                                            | JSON report and trend row, or an exception    |

### Pipeline

Figure 2 shows the stage sequence.

1. Input resolution maps named manifest roots through the `AXIOM_BENCH_` environment and rejects escaping paths.
2. Input preparation binds the raw digest, scrambler digest, deterministic seed, and track to prepared bytes.
3. Cache lookup locks the measurement key before checking retained rows.
4. Measurement runs one solver process per complete physical core and retains resource receipts.
5. Receipt interpretation separates interrupted admission from recorded signal termination.
6. Response reading identifies the status prefix before the first protocol error and leaves later incremental answers
   unaligned.
7. Truth validation reads raw statuses, falls back to published majority answers, and marks remaining answers
   unverified.
8. Set preparation allocates per-logic quotas and warms selected track limits.
9. Comparison pairs identical prepared inputs and scores verified incremental positions.
10. Attribution reruns changed files on unit builds. The fresh draw contributes report-only coverage and cost deltas.
11. Acceptance includes every observed contradiction. The comparison writes its report and appends the trend summary.

```mermaid
flowchart LR
    I["Input resolution"] --> P["Input preparation"] --> K["Cache lookup"] --> M["Measurement"] --> R["Receipt interpretation"]
    R --> E["Response reading"] --> V["Truth validation"] --> S["Set preparation"]
    S --> C["Comparison"] --> U["Attribution"] --> A{"Acceptance"}
    A -->|"pass"| Y["Accepted report"]
    A -->|"fail"| N["Rejected report"]
```

**Figure 2** — The pipeline retains measurements before comparing answers and publishing acceptance.

### Store

| Relation                       | Written by                                  | Read by                             | Retention                                                          |
| ------------------------------ | ------------------------------------------- | ----------------------------------- | ------------------------------------------------------------------ |
| `rows.jsonl`                   | Cache runner under append and per-key locks | Cache runner, validator, comparison | Append-only measured results and preparation failures              |
| Prepared inputs and sidecars   | Input preparation                           | Cache runner, validator             | Content-addressed bytes and source, seed, and scrambler identities |
| Run logs                       | Measurement                                 | Validator, comparison reviewer      | Receipts and output referenced by retained rows                    |
| Fixed manifests and fresh pool | Set preparation                             | Comparison                          | Seeded baseline identities and separately seeded fresh draws       |
| Comparison reports             | Comparison                                  | Integration controller              | Results and retained measurement keys                              |
| `trend.jsonl`                  | Comparison under append lock                | Integration controller              | Append-only batch summaries                                        |

## 4. Invariants

### I-1. A completed cache key binds every measurement input and runs at most once.

A key that omits executable bytes, prepared bytes, limits, track, or arguments reuses a different experiment. A cache
lookup outside the key lock duplicates concurrent measurements.

Guard: test:test_key_includes_each_input_and_normalizes_numeric_limit,
test:test_concurrent_dedup_runs_once_and_content_changes_run_again. See: § 3 "Cache lookup".

### I-2. Both arms execute identical prepared bytes while truth validation uses the raw identity.

A comparison that scrambles each build differently changes the experiment between arms. A validator that reads prepared
metadata loses the source declarations that preparation removes.

Guard: test:test_preparation_is_stable_for_both_arms_and_keeps_raw_validation,
test:test_cli_validation_checks_requested_raw_alias_and_refuses_missing_rows. See: § 3 "Input preparation".

### I-3. Every timed solver owns a complete physical core outside the reserved CCD set.

A hold that omits a sibling allows another worker to share the measurement core. A hold inside the reserved CCD set
delays the gate and build consumers.

Guard: test:test_one_held_thread_is_insufficient_when_sibling_is_busy,
test:test_automatic_block_excludes_ccd_zero_and_releases_only_its_cores.

### I-4. Valid answer prefixes survive later failures and preserve query alignment.

A scorer that discards answers after a later failure understates the track totals. A validator that aligns incremental
answers after a protocol error invents query positions.

Guard: test:test_answer_prefix_survives_later_failure_without_inventing_positions,
test:test_later_failure_does_not_erase_valid_sq_or_incremental_answers.

### I-5. Every observed contradiction rejects the batch.

A comparison that ignores fresh or unit contradictions accepts evidence with a known wrong answer.

Guard: test:test_fresh_and_unit_contradictions_fail_global_correctness,
test:test_opposite_unverified_answers_are_a_contradiction_without_double_counting_known_errors.

### I-6. Every measured result requires a receipt.

A runner that counts interrupted admission invents an undecided solver result. A runner that discards a recorded
termination repeats a completed measured attempt.

Guard: test:test_started_scope_signal_receipt_is_retained_and_queued_interruption_is_not.

### I-7. Named input roots preserve content identity across machines.

A manifest that embeds an operator's absolute paths cannot resolve the same inputs on another machine. A root resolver
that admits escaping paths loses the declared dataset boundary.

Guard: test:test_manifest_serializes_configured_roots_and_loads_actual_files,
test:test_manifest_root_relocation_reuses_measurement_and_raw_truth.

## 5. Decisions and alternatives

- **The measurement key uses prepared bytes while truth validation uses raw identity.** Raw-only keys fail to
  distinguish scrambler versions or track preparation. Each preparation pins the scrambler, derives its seed from the
  raw digest, and verifies matching shared copies before reuse.

- **Manifests retain named roots; machine configuration remains outside the repository.** The `AXIOM_BENCH_` environment
  supplies absolute paths, including binary-cache and dataset roots. Embedding absolute paths ties committed sets to one
  operator's layout. Content hashes preserve retained measurements after relocation.
