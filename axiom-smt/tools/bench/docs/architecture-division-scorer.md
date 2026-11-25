---
type: architecture
component: axiom-division-scorer
lifecycle: implemented
shape: [service, pipeline]
summary: "The division scorer computes SMT-COMP standings from selected outcomes and verifies them against published results."
owns:
  - axiom-smt/tools/bench/best_overall_score.py
  - axiom-smt/tools/bench/verify_best_overall_2026.py
  - axiom-smt/tools/bench/test_best_overall_score.py
  - axiom-smt/tools/bench/fixtures/best-overall-2026-published.json
---

# Division scorer — `axiom-smt/tools/bench/best_overall_score.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The division scorer computes SMT-COMP standings from selected outcomes and verifies them against published results.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"best_overall_score.py, verify_best_overall_2026.py"| C
    P["Python caller"]:::external -->|"score, selection_cap"| C
    X["x11_campaign.py"]:::neighbour -->|"score, SCHEMA, validate_input, status_resolution, view_contribution, diagnostic_points"| C
    subgraph this["axiom-smt/tools/bench"]
        C["Division scorer"]:::component
    end
    C -->|"published result fixture"| F[("SMT-COMP results")]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the scoring interfaces and the published-result dependency of verification.

## 1. Boundary

### Owns

| Area              | Files                                                       | Responsibility                                                                        |
| ----------------- | ----------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| Scoring           | `best_overall_score.py`                                     | The scorer validates selected outcomes and computes division and track standings.     |
| Verification      | `verify_best_overall_2026.py`, `test_best_overall_score.py` | The checks compare published rows and exercise adversarial scoring cases.             |
| Published fixture | `fixtures/best-overall-2026-published.json`                 | The fixture pins published divisions, rankings, totals, and source hashes for replay. |

### Does not own

- **Solver execution** — `axiom-smt/tools/bench/run.py` owns solver requests. No architecture doc covers that file.
- **Selection materialization** — Selected instance bytes stay outside the scorer. The scorer consumes selected
  identities and outcomes and owns the per-logic cap policy.
- **User journey** — `axiom-smt/docs/user-flows/division-protocol.md` owns the developer's observable scoring path.

### Dependency direction

The [Best Overall Scorer](../../../../docs/GLOSSARY.md#best-overall-scorer) consumes selected identities and outcomes
without invoking solver execution. Verification reads pinned SMT-COMP result archives.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                          | Consumer                                               | Counterpart       | Contract                                                                                                                                                             |
| ----------------------------- | ------------------------------------------------------ | ----------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `best_overall_score.py`       | Benchmark operator                                     | external          | The command accepts selected outcomes and optional splices; it prints JSON standings or rejects invalid input.                                                       |
| `verify_best_overall_2026.py` | Benchmark operator                                     | external          | The command checks pinned official archives against published rows, totals, and winners or reports a mismatch.                                                       |
| `score`                       | Python caller, `axiom-smt/tools/bench/x11_campaign.py` | external, unowned | The function returns division contributions, rankings, winners, and optional risk estimates from one input record.                                                   |
| `selection_cap`               | Python caller                                          | external          | The function returns the official maximum selected count for one eligible logic population.                                                                          |
| `SCHEMA`                      | `axiom-smt/tools/bench/x11_campaign.py`                | unowned           | The value identifies the input-record schema accepted by `score` and `validate_input`.                                                                               |
| `validate_input`              | `axiom-smt/tools/bench/x11_campaign.py`                | unowned           | The function validates one input record and returns benchmark, entrant, and outcome indexes, including single-solver populations.                                    |
| `status_resolution`           | `axiom-smt/tools/bench/x11_campaign.py`                | unowned           | The function returns removed disagreement identities and retained scoring truth from validated indexes.                                                              |
| `view_contribution`           | `axiom-smt/tools/bench/x11_campaign.py`                | unowned           | The function returns one validated instance's counts, times, solved state, and risk probability for a view, without entrant eligibility filtering.                   |
| `diagnostic_points`           | `axiom-smt/tools/bench/x11_campaign.py`                | unowned           | The function computes points from correct counts, errors, and the full retained denominator without entrant eligibility filtering. An empty denominator yields zero. |

## 3. Operational shape

### Service

| Route/Operation               | Outcome classes                                                          | Terminal states                 |
| ----------------------------- | ------------------------------------------------------------------------ | ------------------------------- |
| `best_overall_score.py`       | Valid scoring input, or invalid identity, count, time, or artifact class | JSON standings or rejection     |
| `verify_best_overall_2026.py` | Pinned official archives, or source and published-result mismatch        | Verified row count or rejection |
| `score`                       | Valid scoring input, or invalid identity, count, time, or artifact class | Standings value or exception    |
| `selection_cap`               | Nonnegative integral population, or invalid population                   | Selected count or exception     |

### Pipeline

1. Input admission validates benchmark, entrant, outcome, limit, and artifact classes.
2. Status resolution removes unknown-status disagreements among sound solvers and assigns scoring truth.
3. Track scoring applies answer, validation, time, and partial-credit rules to each retained instance.
4. Division contribution normalizes correct counts and errors against the retained division population.
5. Ranking sums division points, applies eligibility, and resolves time ties.
6. Output assembly keeps nominal points separate from estimated risk-adjusted points.

## 4. Invariants

### I-1. Status resolution removes an unknown-status disagreement before division normalization.

A disagreement retained in the denominator changes every contribution in its division. A solver wrong on known-status
inputs cannot establish the truth of an unknown-status instance.

Guard: test:test_unknown_status_disagreement_excludes_instance. See: § 3 "Status resolution".

### I-2. Artifact validation distinguishes absent evidence from an invalid model or core.

A malformed or unvalidated splice credited as valid inflates the ranking. An invalid artifact treated as missing
conceals an error and removes the division penalty. The published core invalidation label and a splice validation class
carry different outcomes.

Guard: test:test_model_and_core_validation_classes. See: § 3 "Track scoring".

### I-3. Division points use the full retained denominator and penalize any error.

A subranking denominator based only on matching statuses inflates its contribution. An error treated as a missed answer
lets an unsound solver retain positive points.

Guard: test:test_square_penalty_and_tie_break, test:test_sequential_cpu_and_24_seconds. See: § 3 "Division
contribution".

### I-4. A derived entrant wins only after its parallel PAR-2 improves on its base by the required margin.

A derived entrant with a fast isolated answer but insufficient division improvement can take a winner position from an
eligible entrant.

Guard: test:test_parallel_and_derived_eligibility. See: § 3 "Ranking".

### I-5. A solved splice without error probability leaves risk estimates unset and nominal points unchanged.

An invented probability for a solved result makes an illustrative estimate look measured. Folding that estimate into
nominal points changes the official ordering.

Guard: test:test_splice_risk_requires_explicit_probability. See: § 3 "Output assembly".

## 5. Decisions and alternatives

- **The scorer consumes selected outcomes without launching solvers.** One input can replay pinned official records or
  replace selected results with Axiom outcomes, so the same rules score both cases. Rejected: integrating solver
  execution with scoring, which would make official-result replay depend on local binaries and campaign timing.
