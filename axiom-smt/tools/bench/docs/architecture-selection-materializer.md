---
type: architecture
component: axiom-selection-materializer
lifecycle: implemented
shape: [service, pipeline]
summary: "The selection materializer pins official SMT-COMP sources and copies exact selected benchmark bytes from verified SMT-LIB archives."
owns:
  - axiom-smt/tools/bench/materialize_2026_selection.py
  - axiom-smt/tools/bench/smtcomp_2026_selection_sources.py
  - axiom-smt/tools/bench/smtcomp_2026_divisions.json
  - axiom-smt/tools/bench/smtcomp_2026_page_counts.json
  - axiom-smt/tools/bench/test_materialize_2026_selection.py
---

# Selection materializer — `axiom-smt/tools/bench/materialize_2026_selection.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The selection materializer pins official SMT-COMP sources and copies exact selected benchmark bytes from verified
SMT-LIB archives.

```mermaid
flowchart LR
    O["Benchmark operator"]:::external -->|"materialize_2026_selection.py"| M
    C["Division campaign"]:::external -->|"selection-manifest.json, inputs/"| M
    B["batch_set.py"]:::neighbour -->|"extract_archive"| M
    subgraph this["axiom-smt/tools/bench"]
        M["Selection materializer"]:::component
    end
    M --> S[("SMT-COMP metadata and results")]:::external
    M --> A[("SMT-LIB 2025 archives")]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the source and campaign edges of selection materialization.

## 1. Boundary

### Owns

| Area            | Files                                                                                               | Responsibility                                                                                                                   |
| --------------- | --------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
| Materialization | `materialize_2026_selection.py`                                                                     | The command optionally fetches pinned sources, validates selection identity, and copies selected bytes into an output directory. |
| Source pins     | `smtcomp_2026_selection_sources.py`, `smtcomp_2026_divisions.json`, `smtcomp_2026_page_counts.json` | The pins identify official source bytes, division assignments, and published counts.                                             |
| Checks          | `test_materialize_2026_selection.py`                                                                | The checks exercise rejected source changes, identity errors, and unknown-status disagreements.                                  |

### Does not own

- **Division scoring** — `axiom-division-scorer` owns points, rankings, and scoring caps. This component supplies
  selected identities and bytes.
- **Solver execution** — `axiom-smt/tools/bench/run.py` executes solver requests. No architecture doc covers that file.
- **Developer flow** — `axiom-smt/docs/user-flows/division-protocol.md` states the campaign operator steps.

### Dependency direction

The materializer reads organizer files and the local release archives. Campaign consumers read its output without
importing its source parser. The batch set builder calls the byte extractor with selected identities and checks the
returned hashes against the read-only universe database.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                            | Consumer                             | Counterpart        | Contract                                                                                                                                                                    |
| ------------------------------- | ------------------------------------ | ------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `materialize_2026_selection.py` | Benchmark operator                   | external           | The command optionally fetches hash-checked organizer files into the source directory, then creates one complete output directory or rejects the input.                     |
| `selection-manifest.json`       | Division campaign                    | external           | The file carries source hashes, selection hashes, track membership, cohort, status, and each exact input hash.                                                              |
| `inputs/`                       | Division campaign                    | external           | Each canonical path contains the unmodified archive member bytes named by its manifest record.                                                                              |
| `extract_archive`               | `axiom-smt/tools/bench/batch_set.py` | axiom-solver-batch | The function copies selected canonical members into `staging/inputs/` and returns their hashes and lengths through the supplied key map. Missing or duplicate members fail. |

## 3. Operational shape

### Service

| Route/Operation                 | Outcome classes                                                               | Terminal states                                                   |
| ------------------------------- | ----------------------------------------------------------------------------- | ----------------------------------------------------------------- |
| `materialize_2026_selection.py` | Valid pinned sources and archives, or missing, duplicate, or changed evidence | Verified source files and complete output directory, or rejection |

### Pipeline

1. Source admission optionally fetches organizer files and checks each file and local mapping against a pinned SHA256
   value.
2. Selection reconciliation joins result identities to metadata and matches every published division count.
3. Release admission checks the 2025 manifest, verification record, and each selected archive checksum.
4. Byte materialization streams selected archive members and hashes the copied bytes.
5. Publication writes the manifest and exposes the output directory after all checks pass.

## 4. Invariants

### I-1. Source admission checks pinned organizer bytes before interpreting selection records.

A changed metadata or results file can silently alter the selected population and invalidate every later campaign
comparison.

Guard: test:test_missing_duplicate_and_changed_selection_record. See: § 3 "Source admission".

### I-2. Reconciliation retains unknown-status inputs and excludes only disputed SQ inputs from scored counts.

Dropping every unknown-status input loses official selections. Counting disputed SQ inputs as scored conflicts with
published division populations.

Guard: test:test_unknown_status_dispute_retains_selection. See: § 3 "Selection reconciliation".

### I-3. Every selected identity resolves to one exact member in a verified 2025 archive.

A missing, duplicate, or changed member makes its selected identity unrepeatable. The command rejects the whole output
in that case.

Guard: test:test_missing_and_duplicate_archive_member. See: § 3 "Release admission", § 3 "Byte materialization".

### I-4. Cohorts derive from canonical paths, and all campaign seeds are fixed in the manifest.

A mutable or track-dependent split leaks benchmark identity across development and holdout. Unpinned seeds prevent
replay of campaign results.

Guard: test:test_safe_identity_and_path_split, test:test_pinned_fixture_provenance. See: § 3 "Selection reconciliation".

### I-5. Publication exposes an output directory only after complete validation.

A partially written directory can enter a campaign as though every selected input passed the source and archive checks.

Guard: none. See: § 3 "Publication".

## 5. Decisions and alternatives

- **The materializer preserves raw selection membership separately from scoring eligibility.** Official run archives
  retain unknown-status disagreements that published score tables exclude. The manifest records their exact bytes and
  marks them unscored so campaign inputs and scoring populations both remain reproducible. Rejected: deleting disputed
  inputs before byte materialization, which would discard official selection provenance.
