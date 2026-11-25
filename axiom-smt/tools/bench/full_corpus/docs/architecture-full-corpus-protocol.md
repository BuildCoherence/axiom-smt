---
type: architecture
component: axiom-full-corpus-protocol
lifecycle: implemented
shape: [service, pipeline]
summary: "The full-corpus protocol freezes exact `QF_UF` originals, a seeded repeat panel, and bounded five-solver requests."
owns:
  - axiom-smt/tools/bench/full_corpus/full_protocol.py
  - axiom-smt/tools/bench/full_corpus/full-protocol-template.json
excludes:
  - path: axiom-smt/tools/bench/checkpoint/selection.py
    owner: unowned
  - path: axiom-smt/tools/bench/checkpoint/comparator_qualification.py
    owner: unowned
  - path: axiom-smt/tools/bench/evidence/m08_manifest.json
    owner: unowned
  - path: axiom-smt/tools/bench/run.py
    owner: unowned
  - path: axiom-smt/tools/bench/exec_solver.py
    owner: unowned
---

# Full-corpus protocol — `axiom-smt/tools/bench/full_corpus/full_protocol.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The full-corpus protocol freezes exact `QF_UF` originals, a seeded repeat panel, and bounded five-solver requests.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"freeze, verify"| C
    subgraph this["axiom-smt/tools/bench/full_corpus"]
        C["Full-corpus protocol"]:::component
    end
    C --> S["checkpoint/selection.py"]:::neighbour
    C --> Q["checkpoint/comparator_qualification.py"]:::neighbour
    C --> M["evidence/m08_manifest.json"]:::neighbour
    C --> Z["zstd"]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the protocol commands and their source-evidence dependencies.

## 1. Boundary

### Owns

| Area                | Files                         | Responsibility                                                                               |
| ------------------- | ----------------------------- | -------------------------------------------------------------------------------------------- |
| Protocol generation | `full_protocol.py`            | The generator verifies exact originals and builds a deterministic campaign template.         |
| Frozen template     | `full-protocol-template.json` | The packet records identities, pins, schedules, limits, classifications, and scoring policy. |

### Does not own

- **Original selection and archive pins** — `axiom-smt/tools/bench/checkpoint/selection.py` owns source metadata and
  archive admission. No architecture doc covers that file.
- **Comparator qualification** — `axiom-smt/tools/bench/checkpoint/comparator_qualification.py` owns comparator
  qualification. No architecture doc covers that file.
- **Reference evidence** — `axiom-smt/tools/bench/evidence/m08_manifest.json` holds pinned comparison requests. No
  architecture doc covers that file.
- **Measurement execution** — `axiom-smt/tools/bench/run.py` and `axiom-smt/tools/bench/exec_solver.py` own bounded
  solver launch and accounting. No architecture doc covers those files.

### Dependency direction

The generator reads pinned selection, comparator, and reference evidence. The component does not launch solver requests.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam     | Consumer           | Counterpart | Contract                                                                                                   |
| -------- | ------------------ | ----------- | ---------------------------------------------------------------------------------------------------------- |
| `freeze` | Benchmark operator | external    | Writes the template once from exact source and comparator evidence; an existing packet blocks replacement. |
| `verify` | Benchmark operator | external    | Reconstructs the template and rejects any difference from retained bytes or source evidence.               |

## 3. Operational shape

### Service

| Route/Operation | Outcome classes                                    | Terminal states                   |
| --------------- | -------------------------------------------------- | --------------------------------- |
| `freeze`        | Valid population and policy, or source/pin failure | New immutable packet or rejection |
| `verify`        | Reconstructed match, or packet/source mismatch     | Verified packet or rejection      |

### Pipeline

1. Source admission checks archive and metadata pins, safe unique members, original bytes, and status labels.
2. Panel selection assigns seeded family quotas and covers source-status and byte-size strata.
3. Request scheduling orders each solver over each original and places repeats in pass-homogeneous shards.
4. Template construction records source and comparator pins, resource envelopes, conditional validation, and scoring.
5. Packet verification compares the generated structure with the frozen template before any campaign consumer uses it.

## 4. Invariants

### I-1. The population contains each exact original once.

A duplicate, unsafe archive member, or metadata mismatch changes the population.

Guard: none. See: § 3 "Source admission".

### I-2. The protocol treats source status as metadata rather than proof.

A source label used as proof conceals solver disagreement.

Guard: none. See: § 3 "Source admission", § 3 "Template construction".

### I-3. The repeat panel is selected from source strata before any solver result can influence it.

A panel chosen after outcomes can inflate apparent coverage or speed and loses its predetermined comparison meaning.

Guard: none. See: § 3 "Panel selection".

### I-4. The schedule assigns a stable unique request to each original-solver-pass tuple.

A missing solver, duplicate identity, or shard crossing a pass breaks paired timing and only-unstarted continuation.

Guard: none. See: § 3 "Request scheduling".

### I-5. The template names final candidate and validator pins as uninstantiated.

A template that silently fills those pins from the running host permits candidate timing against unreviewed binaries or
validators.

Guard: none. See: § 3 "Template construction".

### I-6. The verifier accepts only the original packet reconstructed from pinned inputs.

An overwritten packet or comparison against an unpinned source changes the request contract after its identities are
published.

Guard: none. See: § 3 "Packet verification".

## 5. Decisions and alternatives

- **The repeat panel uses seeded family quotas with source-status and size coverage.** The quotas retain every family
  while allocating remaining seats proportionally. The coverage step fills source strata before seeded completion.
  Rejected: choosing cases after solver outcomes — that permits favorable-case selection and invalidates the repeat
  comparison.
