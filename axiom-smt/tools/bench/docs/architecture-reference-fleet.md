---
type: architecture
component: axiom-reference-fleet
lifecycle: implemented
shape: [service, pipeline]
summary: "The reference fleet records pinned solver outcomes and bounded Single Query comparisons."
owns:
  - axiom-smt/tools/bench/reference_fleet.py
  - axiom-smt/tools/bench/test_reference_fleet.py
  - axiom-smt/tools/bench/fixtures/reference-fleet-2026.json
---

# Reference fleet — `axiom-smt/tools/bench/reference_fleet.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The reference fleet records pinned solver outcomes and bounded Single Query comparisons.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"reference_fleet.py, qualification.json, published-reference.json, x11-calibration.json"| F
    X["x11_campaign.py"]:::neighbour -->|"run_job, canonical, digest_bytes, digest_file, classify_output, SHA256, pinned_file, validate_job, published_evidence, published_leaders, DIVISIONS, DIVISIONS_SHA256, BENCH_EXEC_VERSION, run.metric, run.OUTPUT_SEPARATOR"| F
    Q["qbench.py"]:::neighbour -->|"canonical, classify_output, digest_bytes, digest_file"| F
    B["bench_cache.py"]:::neighbour -->|"canonical, digest_file"| F
    subgraph this["axiom-smt/tools/bench"]
        F["Reference fleet"]:::component
    end
    F -->|"supervised solver requests"| R["Benchmark runner"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the fleet's operator, Python consumers, and benchmark runner edges.

## 1. Boundary

### Owns

| Area          | Files                                | Responsibility                                                                                  |
| ------------- | ------------------------------------ | ----------------------------------------------------------------------------------------------- |
| Qualification | `reference_fleet.py`                 | The command checks pins, executes requests, classifies answers, and compares bounded samples.   |
| Fleet pins    | `fixtures/reference-fleet-2026.json` | The fixture records binary hashes, commands, source identities, and explicit coverage roles.    |
| Checks        | `test_reference_fleet.py`            | The checks exercise answers, source drift, published fallback, paired limits, and measurements. |

### Does not own

- **Process supervision** — `axiom-smt/tools/bench/run.py` owns BenchExec invocation, cgroup cleanup, and resource
  accounting.
- **Input selection** — `axiom-selection-materializer` owns official benchmark selection and exact source bytes.
- **Ranking** — `axiom-division-scorer` owns competition points and standings.
- **Developer flow** — `axiom-smt/docs/user-flows/division-protocol.md` states the campaign operator steps.

### Dependency direction

The fleet calls the benchmark runner after it checks binary and input pins. The operator reads qualification records
without importing the runner. The fleet does not call the division scorer. The benchmark cache imports the fleet's
deterministic serialization and file hashing helpers.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                       | Consumer                                                                                                           | Counterpart                          | Contract                                                                                                                                                      |
| -------------------------- | ------------------------------------------------------------------------------------------------------------------ | ------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `reference_fleet.py`       | Benchmark operator                                                                                                 | external                             | The command accepts a pinned fleet and job, then creates one output directory with classified per-instance records.                                           |
| `qualification.json`       | Benchmark operator                                                                                                 | external                             | Each record carries binary and input pins, command and resource hashes, observed status, logical answer, and measured costs.                                  |
| `published-reference.json` | Benchmark operator                                                                                                 | external                             | The optional evidence separates pinned published outcomes, fleet coverage, and unverified local comparison status.                                            |
| `x11-calibration.json`     | Benchmark operator                                                                                                 | external                             | The optional report joins pinned published and leader rows to paired local limits and marks unsupported division comparisons.                                 |
| `run_job`                  | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The function validates a pinned job, runs compatible requests through the benchmark runner, and retains qualification records with a summary.                 |
| `canonical`                | `axiom-smt/tools/bench/x11_campaign.py`, `axiom-smt/tools/bench/qbench.py`, `axiom-smt/tools/bench/bench_cache.py` | unowned, unowned, axiom-solver-batch | The function returns deterministic JSON bytes with sorted keys and compact separators for evidence serialization and hashing.                                 |
| `digest_bytes`             | `axiom-smt/tools/bench/x11_campaign.py`, `axiom-smt/tools/bench/qbench.py`                                         | unowned, unowned                     | The function returns the hexadecimal SHA256 digest of supplied bytes.                                                                                         |
| `digest_file`              | `axiom-smt/tools/bench/x11_campaign.py`, `axiom-smt/tools/bench/qbench.py`, `axiom-smt/tools/bench/bench_cache.py` | unowned, unowned, axiom-solver-batch | The function returns the hexadecimal SHA256 digest of file contents.                                                                                          |
| `classify_output`          | `axiom-smt/tools/bench/x11_campaign.py`, `axiom-smt/tools/bench/qbench.py`                                         | unowned, unowned                     | The function returns execution status and a logical answer from solver output and runner fields under separate SMT-LIB and DIMACS conventions.                |
| `SHA256`                   | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The pattern recognizes a complete lowercase hexadecimal SHA256 pin.                                                                                           |
| `pinned_file`              | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The function distinguishes a matched file from an unavailable absolute regular file or a changed content pin.                                                 |
| `validate_job`             | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The function rejects invalid fleet entries, bindings, cases, or resource limits before execution.                                                             |
| `published_evidence`       | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The function validates selected input and published archive pins, then returns coverage evidence, selected case identities, and published outcomes.           |
| `published_leaders`        | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The function returns each requested division’s published Single Query leader for parallel and sequential views or rejects incomplete or mismatched standings. |
| `DIVISIONS`                | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The path identifies the official division map for selected logic admission.                                                                                   |
| `DIVISIONS_SHA256`         | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The value pins the contents of the official division map.                                                                                                     |
| `BENCH_EXEC_VERSION`       | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The value identifies the BenchExec version required for qualified runtime evidence.                                                                           |
| `run.metric`               | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The re-exported runner function returns a unit-checked accounting metric and records missing or invalid measurements.                                         |
| `run.OUTPUT_SEPARATOR`     | `axiom-smt/tools/bench/x11_campaign.py`                                                                            | unowned                              | The re-exported runner value separates the retained tool-output command header from solver output.                                                            |

## 3. Operational shape

### Service

| Route/Operation      | Outcome classes                                                 | Terminal states                            |
| -------------------- | --------------------------------------------------------------- | ------------------------------------------ |
| `reference_fleet.py` | Complete measurements, solver failure, missing pin, or drift    | Retained records and summary, or rejection |
| `--x11`              | Bounded paired sample, missing leader, or incomplete execution  | Paired records and calibration report      |
| `run_job`            | Valid bounded request, invalid schedule, or unavailable runtime | Retained records and summary, or exception |

### Pipeline

1. Job admission validates fleet entries, input identities, the compatible schedule, and one shared resource envelope.
2. Optional published-source admission checks the selection manifest, input hashes, division map, and five organizer
   archive hashes before any request launches.
3. Pin admission hashes each solver binary and input immediately before its request.
4. Execution sends each admitted request through `run.py` and retains the runner's raw evidence and cleanup report.
5. Classification parses SMT-LIB and DIMACS answers under separate exit conventions.
6. Publication writes qualification records, a summary, and separate published-reference evidence when requested.
7. X11 sampling selects source-pinned strata from candidate Single Query cases.
8. X11 execution runs the selected cases at both recorded limits through the same runner.
9. X11 publication joins paired qualifications and pinned leader outcomes to published rows and labels division
   uncertainty.

## 4. Invariants

### I-1. A changed or missing binary or input cannot launch as a matched request.

A run launched after pin drift can attribute its answer to a different solver or benchmark. A missing pin remains an
explicit unavailable observation.

Guard: test:test_missing_and_drift_never_launch. See: § 3 "Pin admission".

### I-2. Every compatible case-solver pair has one unambiguous request identity.

A duplicate run identity can overwrite a prior record or make a partial schedule appear complete. An existing output
directory blocks a second campaign under the same identity.

Guard: test:test_duplicate_request_identity_rejected, test:test_smt_run_retains_status_cost_and_pins. See: § 3 "Job
admission", § 3 "Publication".

### I-3. A qualification answer requires valid runner accounting and completed cleanup.

An invalid cgroup envelope, missing measurement, or uncleared process tree invalidates the local comparison, even when
the solver prints a logical answer.

Guard: test:test_invalid_runner_envelope_stops_following_launches. See: § 3 "Execution", `axiom-smt/tools/bench/run.py`.

### I-4. SMT-LIB and DIMACS answers obey their own output and exit conventions.

A DIMACS solver's SAT exit code differs from a clean SMT-LIB exit. One parser for both formats can discard valid CNF
results or credit a malformed SMT result.

Guard: test:test_cnf_exit_convention_is_separate, test:test_malformed_crash_and_timeout_never_supply_answer. See: § 3
"Classification".

### I-5. A solver fault never carries a logical answer into a matched record.

Missing binaries, drift, crashes, timeouts, and malformed output remain distinct statuses with no answer. A campaign
that treats one as a solved result inflates local coverage.

Guard: test:test_malformed_crash_and_timeout_never_supply_answer, test:test_missing_and_drift_never_launch. See: § 3
"Classification".

### I-6. Published outcomes require their original archive and selected-input identities.

A changed source archive or a different selected input can associate a competition result with the wrong local case. The
published path rejects either before a solver launches and retains source and row hashes for rechecking.

Guard: test:test_published_source_or_case_drift_rejects_before_launch. See: § 3 "Optional published-source admission".

### I-7. Published fallback leaves a missing local ranking unverified.

A missing or drifted reference remains absent from local qualification. Its published row stays separate, and the
affected division ranking stays unverified until a matched campaign runs.

Guard: test:test_published_fallback_keeps_source_and_unverified_local_ranking. See: § 3 "Publication".

### I-8. A paired X11 observation keeps the solver and input identity across both limits.

A pair with different pins or fixed resource settings cannot support a limit comparison. The report marks that pair
unmatched and leaves its division comparison unverified.

Guard: test:test_x11_paired_run_retains_identity_cost_and_missing_leader. See: § 3 "X11 execution".

### I-9. A missing published leader leaves the sampled division unverified.

A local ranking without a published top-scoring entrant can reverse when that entrant runs. The report retains the
entrant's published sample outcomes and keeps the division unverified.

Guard: test:test_x11_paired_run_retains_identity_cost_and_missing_leader,
test:test_x11_published_leaders_use_official_division_identity. See: § 3 "X11 publication".

## 5. Decisions and alternatives

- **The fleet calls the existing benchmark runner for every solver format.** Its cgroup supervision and cleanup already
  handle process trees. The fleet parses DIMACS results after the runner retains raw output and accounting. Rejected: a
  second direct `runexec` supervisor, which would duplicate cleanup and weaken the shared measurement path.
