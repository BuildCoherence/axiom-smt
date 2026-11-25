---
type: architecture
component: axiom-verit-certificate
lifecycle: implemented
shape: [service, pipeline]
summary: "The veriT certificate driver checks retained proofs against pinned originals through supervised checker attempts."
owns:
  - axiom-smt/tools/bench/checkpoint/certificate_execution.py
excludes:
  - path: axiom-smt/tools/bench/checkpoint/alethe_gate.py
    owner: axiom-alethe-gate
  - path: axiom-smt/tools/bench/checkpoint/proof_supervision.py
    owner: axiom-proof-supervision
  - path: axiom-smt/tools/bench/checkpoint/proof_scratch_limit.py
    owner: axiom-proof-supervision
  - path: axiom-smt/tools/bench/checkpoint/verit_execution.py
    owner: unowned
---

# veriT certificate — `axiom-smt/tools/bench/checkpoint/certificate_execution.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The veriT certificate driver checks retained proofs against pinned originals through supervised checker attempts.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"preflight-synthetic-producer, execute-synthetic-producer, audit-synthetic-producer"| C
    O -->|"preflight-synthetic-certificate, execute-synthetic-certificate, audit-synthetic-certificate"| C
    O -->|"preflight-selected-certificate, execute-selected-certificate, audit-selected-certificate"| C
    subgraph this["axiom-smt/tools/bench/checkpoint"]
        C["veriT certificate"]:::component
    end
    C --> A["alethe_gate.py"]:::neighbour
    C --> S["proof_supervision.py / proof_scratch_limit.py"]:::neighbour
    C --> V["verit_execution.py"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the certificate commands and their proof-validation dependencies.

## 1. Boundary

### Owns

| Area                 | Files                      | Responsibility                                                                               |
| -------------------- | -------------------------- | -------------------------------------------------------------------------------------------- |
| Certificate attempts | `certificate_execution.py` | The driver pins packets, qualifies a synthetic proof, and adjudicates checker-only attempts. |

### Does not own

- **Structural proof admission** — `axiom-smt/tools/bench/checkpoint/alethe_gate.py` owns the Alethe gate.
- **Process confinement** — `axiom-smt/tools/bench/checkpoint/proof_supervision.py` and
  `axiom-smt/tools/bench/checkpoint/proof_scratch_limit.py` own reservations, owned scopes, and read-only binds.
- **Producer method policy** — `axiom-smt/tools/bench/checkpoint/verit_execution.py` owns the earlier veriT method. No
  architecture doc covers that driver.

### Dependency direction

The certificate driver calls the gate and proof supervisor. The driver reuses pinned veriT toolchain and stage
conventions.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                              | Consumer           | Counterpart | Contract                                                                                               |
| --------------------------------- | ------------------ | ----------- | ------------------------------------------------------------------------------------------------------ |
| `preflight-synthetic-producer`    | Benchmark operator | external    | Checks a fresh synthetic producer packet without spending its identity.                                |
| `execute-synthetic-producer`      | Benchmark operator | external    | Produces and structurally validates one pinned synthetic proof in an owned scope.                      |
| `audit-synthetic-producer`        | Benchmark operator | external    | Rechecks the retained producer evidence and source-bound proof.                                        |
| `preflight-synthetic-certificate` | Benchmark operator | external    | Checks a fresh checker-only synthetic packet without spending its identity.                            |
| `execute-synthetic-certificate`   | Benchmark operator | external    | Checks the retained synthetic proof through a supervised strict checker stage.                         |
| `audit-synthetic-certificate`     | Benchmark operator | external    | Rechecks the retained checker verdict, stage accounting, and structural proof.                         |
| `preflight-selected-certificate`  | Benchmark operator | external    | Checks selected original pins, immutable history, and reviewed synthetic evidence without reservation. |
| `execute-selected-certificate`    | Benchmark operator | external    | Checks the retained selected proof under one fresh source-bound certificate identity.                  |
| `audit-selected-certificate`      | Benchmark operator | external    | Rechecks the selected checker verdict, stage accounting, and structural proof.                         |

## 3. Operational shape

### Service

| Route/Operation | Outcome classes                         | Terminal states                      |
| --------------- | --------------------------------------- | ------------------------------------ |
| `preflight-*`   | Pins, packet, host, and identity checks | No-launch pass or rejection          |
| `execute-*`     | Supervised producer or checker stage    | Positive or negative retained report |
| `audit-*`       | Retained report and stage verification  | Positive or negative audit           |

### Pipeline

1. Packet admission compares source closure, packet bytes, toolchain pins, and input identities.
2. Synthetic qualification produces a complete tiny proof and checks that proof through a separate strict checker stage.
3. Selected preflight links the retained source and proof to immutable negative history and synthetic qualification.
4. Certificate reservation spends a distinct identity before source staging or checker launch.
5. Checker supervision binds read-only inputs, enforces whole-tree limits, and retains the exact verdict and cleanup
   record.
6. Certificate audit rechecks the structural gate, source and proof identities, strict verdict, and owned-stage
   evidence.

## 4. Invariants

### I-1. The selected certificate attempt never reuses the retained producer identity or changes its negative report.

A checker that reuses a spent identity erases the distinction between new certificate evidence and a failed historical
attempt.

Guard: none. See: § 3 "Selected preflight", § 3 "Certificate reservation".

### I-2. Selected execution requires positive synthetic producer and checker evidence under the same pinned source closure.

A changed gate or checker path without renewed synthetic qualification carries an untested trust path into original
adjudication.

Guard: none. See: § 3 "Synthetic qualification", § 3 "Selected preflight".

### I-3. Certificate checking binds exact source and proof bytes through read-only inputs and a fresh owned scope.

A mutable input or escaped process can make the recorded verdict describe different bytes or unaccounted work.

Guard: none. See: § 3 "Checker supervision", § 3 "Certificate audit".

### I-4. A positive certificate requires a complete structural contradiction and exact strict checker success.

A bare solver status, partial proof, mixed verdict, or failed cleanup supplies no independently checked original result.

Guard: none. See: § 3 "Checker supervision", § 3 "Certificate audit".

## 5. Decisions and alternatives

- **The selected check uses a separate certificate identity over the retained proof.** The producer already emitted
  exact proof bytes, but its earlier structural gate rejected them before independent checking. A fresh source-bound
  check can establish proof validity without changing that failed report. Rejected: promoting the earlier report — its
  checker stage never ran. Rejected: rerunning the producer — it would create different proof provenance.
