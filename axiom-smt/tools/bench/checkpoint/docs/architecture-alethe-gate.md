---
type: architecture
component: axiom-alethe-gate
lifecycle: implemented
shape: [pipeline]
summary: "The Alethe gate binds bounded proof structure to a pinned SMT-LIB source before certificate checking."
owns:
  - axiom-smt/tools/bench/checkpoint/alethe_gate.py
excludes:
  - path: axiom-smt/tools/bench/checkpoint/alethe_execution.py
    owner: unowned
  - path: axiom-smt/tools/bench/checkpoint/verit_execution.py
    owner: unowned
  - path: axiom-smt/tools/bench/checkpoint/certificate_execution.py
    owner: axiom-verit-certificate
  - path: axiom-smt/tools/bench/checkpoint/proof_adjudication.py
    owner: unowned
---

# Alethe gate — `axiom-smt/tools/bench/checkpoint/alethe_gate.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The Alethe gate binds bounded proof structure to a pinned SMT-LIB source before certificate checking.

```mermaid
flowchart LR
    A["alethe_execution.py"]:::neighbour -->|"gate, verify_evidence, GateEvidence, SourcePin, GateLimits, ORIGINAL_SHA256, _source_premises"| C
    V["verit_execution.py"]:::neighbour -->|"gate_file, verify_file_evidence, FlatGateEvidence, SourcePin, GateLimits, ORIGINAL_SHA256, _source_premises"| C
    N["certificate_execution.py"]:::neighbour -->|"gate_file, SourcePin, GateLimits, ORIGINAL_SHA256, _source_premises"| C
    subgraph this["alethe_gate.py"]
        C["Alethe gate"]:::component
    end
    C -->|"SExpressions, MAX_DEPTH"| P["proof_adjudication.py"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the gate, its proof drivers, and its parser dependency.

## 1. Boundary

### Owns

| Area            | Files            | Responsibility                                                                                     |
| --------------- | ---------------- | -------------------------------------------------------------------------------------------------- |
| Proof admission | `alethe_gate.py` | The gate normalizes source assertions, checks Alethe structure, and binds evidence to exact files. |

### Does not own

- **Proof execution** — `axiom-smt/tools/bench/checkpoint/alethe_execution.py` and
  `axiom-smt/tools/bench/checkpoint/verit_execution.py` own their tool launch and certificate adjudication. No
  architecture doc covers those drivers. `axiom-smt/tools/bench/checkpoint/certificate_execution.py` owns
  certificate-only attempts under `axiom-verit-certificate`.
- **S-expression parsing** — `axiom-smt/tools/bench/checkpoint/proof_adjudication.py` owns the bounded parser. No
  architecture doc covers that file.

### Dependency direction

The proof drivers call the gate. The gate imports `proof_adjudication.py` for bounded S-expression parsing.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                   | Consumer                                                                                                                                                                   | Counterpart                               | Contract                                                                                        |
| ---------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------- | ----------------------------------------------------------------------------------------------- |
| `gate`                 | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`                                                                                                                     | unowned                                   | Extracts a bounded outer Alethe proof and returns evidence after structural validation.         |
| `verify_evidence`      | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`                                                                                                                     | unowned                                   | Rechecks the raw output, source, and extracted proof before evidence reuse.                     |
| `gate_file`            | `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                         | unowned, axiom-verit-certificate          | Validates a bounded flat veriT proof against the pinned source and returns file evidence.       |
| `verify_file_evidence` | `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                      | unowned                                   | Reparses and rehashes the flat proof before evidence reuse.                                     |
| `GateEvidence`         | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`                                                                                                                     | unowned                                   | Carries the exact extraction offset, file hashes, and structural counts.                        |
| `FlatGateEvidence`     | `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                      | unowned                                   | Carries the exact source and proof hashes and structural counts.                                |
| `SourcePin`            | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py` | unowned, unowned, axiom-verit-certificate | Names the source bytes and digest required for admission.                                       |
| `GateLimits`           | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py` | unowned, unowned, axiom-verit-certificate | Bounds source parsing and proof admission with separate node, depth, and normalization budgets. |
| `ORIGINAL_SHA256`      | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py` | unowned, unowned, axiom-verit-certificate | Supplies the original source digest to both proof drivers.                                      |
| `_source_premises`     | `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py` | unowned, unowned, axiom-verit-certificate | Rejects a preflight source whose named and unnamed assertions do not match the exact pin.       |

## 3. Operational shape

### Pipeline

1. Source admission iteratively parses the pinned SMT-LIB source and normalizes assertions with scoped parallel `let`
   bindings.
2. Source admission registers closed top-level `:named` assertions after normalizing their terms and rejects name
   collisions.
3. Proof framing extracts an outer Alethe proof or reads bounded flat veriT command lines.
4. Structural validation checks term sharing, scoped references, approved rules, and the terminal empty clause.
5. Evidence binding rehashes source and proof at admission and revalidates inputs when a verifier runs.

## 4. Invariants

### I-1. The gate matches top-level assumptions to pinned names and terms under binary equality symmetry only.

A gate that ignores source names or reorders conjunctions accepts assumptions the source never asserted.

Guard: none. See: § 3 "Source admission", § 3 "Structural validation".

### I-2. The gate accepts only approved rules and scoped references and requires a final empty-clause step.

A gate that admits an unknown rule, an escaped reference, or no terminal contradiction treats unsupported bytes as
checked evidence.

Guard: none. See: § 3 "Structural validation".

### I-3. The gate separately bounds source and proof bytes, nodes, term work, and depth before evidence returns.

A gate that shares source and proof budgets can exhaust proof allowance before certificate checking.

Guard: none. See: § 3 "Proof framing", § 3 "Structural validation".

### I-4. The gate rehashes source and proof at admission and its verifiers reject changed inputs.

A gate that omits either check can attach previously validated evidence to different bytes at certificate checking.

Guard: none. See: § 3 "Evidence binding".

## 5. Decisions and alternatives

- **The flat veriT gate requires one complete command per line.** The retained proof has 6,596,858 such lines, with a
  151,470-byte maximum. Buffered framing completed full structural admission in 289 seconds under the method cap.
  Rejected: bytewise command extraction — it reached only 92.4% within 570 seconds. The outer Alethe path keeps its
  expression reader.
