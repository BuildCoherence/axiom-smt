---
type: architecture
component: axiom-proof-supervision
lifecycle: implemented
shape: [pipeline]
summary: "Proof supervision reserves bounded attempts, confines proof tools, and audits their retained evidence."
owns:
  - axiom-smt/tools/bench/checkpoint/proof_supervision.py
  - axiom-smt/tools/bench/checkpoint/proof_scratch_limit.py
---

# Proof supervision — `axiom-smt/tools/bench/checkpoint/proof_supervision.py`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

Proof supervision reserves bounded attempts, confines proof tools, and audits their retained evidence.

```mermaid
flowchart LR
    subgraph this["axiom-smt/tools/bench/checkpoint"]
        C["Proof supervision"]:::component
    end
    D["Proof execution drivers"]:::neighbour -->|"ReadOnlyInput, argv_for_stage, max_scratch_bytes, parse_stage_argv, verify_pinned_input, LEDGER_ROOT, Limits, METADATA_CEILING_BYTES, METADATA_FILE_BYTES, audit, declare_proof, execute_tool, existing_owned_directory, fingerprint, preflight, predeclare_writable_proof, PRODUCER_RAW_PROOF_BYTES, CHECKER_OUTPUT_BYTES, PROOF_MOUNT_BYTES, PROOF_DESTINATION, proof_output_limit, proof_room, reserve, run, stage_original, sync_dir, proof_supervision.__file__, proof_scratch_limit.__file__"| C
    C -->|"counted stream capture"| O["proof_output_limit.py"]:::neighbour
    C -->|"physical cgroup operations"| R["run.py"]:::neighbour
    C -->|"owned scope execution"| B["BenchExec"]:::external
    C -->|"mount namespaces and access controls"| K["Bubblewrap and Linux"]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows proof supervision and its one-hop dependencies.

## 1. Boundary

### Owns

| Area                | Files                    | Responsibility                                                                                      |
| ------------------- | ------------------------ | --------------------------------------------------------------------------------------------------- |
| Attempt supervision | `proof_supervision.py`   | The supervisor reserves identities, bounds owned processes and files, and audits retained evidence. |
| Scratch confinement | `proof_scratch_limit.py` | The launcher constructs a private mount namespace and attests the confined tool's access controls.  |

### Does not own

- **Proof formats and method flags** — `axiom-smt/tools/bench/checkpoint/proof_execution.py`,
  `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`,
  `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, and `axiom-smt/tools/bench/checkpoint/verit_execution.py` own
  their method packets. No architecture doc covers them.
- **Certificate method policy** — `axiom-smt/tools/bench/checkpoint/certificate_execution.py` owns its packets and
  verdict policy under `axiom-verit-certificate`.
- **Axiom certificate method policy** — `axiom-smt/tools/bench/checkpoint/axiom_certificate_execution.py` owns its
  source binding, gate, and strict checker verdict. No architecture doc covers that driver.
- **Counted stream framing** — `axiom-smt/tools/bench/checkpoint/proof_output_limit.py` owns stdout and stderr capture.
  No architecture doc covers that file.
- **Physical scope operations** — `axiom-smt/tools/bench/run.py` owns physical cgroup inspection and cleanup. No
  architecture doc covers that file.

### Dependency direction

The method drivers depend on proof supervision. Proof supervision depends on counted stream capture and physical scope
operations.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                           | Consumer                                                                                                                                                                                                                                                                                                                                                             | Counterpart                                                          | Contract                                                                                                                                                                           |
| ------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `ReadOnlyInput`                | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                                 | unowned, unowned, unowned, unowned                                   | The binding carries an exact source, destination, size, and digest.                                                                                                                |
| `argv_for_stage`               | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The launcher accepts one validated stage request and emits the confined command.                                                                                                   |
| `max_scratch_bytes`            | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                                                                                                 | unowned, unowned, unowned                                            | The ceiling leaves reserved space for proof, checker output, and metadata.                                                                                                         |
| `parse_stage_argv`             | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The parser rejects a launcher command outside the exact stage grammar.                                                                                                             |
| `verify_pinned_input`          | `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                                                                                        | unowned, unowned, unowned                                            | The verifier checks source identity and content against the declared binding.                                                                                                      |
| `LEDGER_ROOT`                  | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The path resolves durable attempt reservations under `AXIOM_SMT_STATE/jobs/.proof-supervision-attempts`; an unset variable fails explicitly.                                       |
| `Limits`                       | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The limits object rejects resource requests above the approved envelope.                                                                                                           |
| `METADATA_CEILING_BYTES`       | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The constant defines the retained metadata allowance.                                                                                                                              |
| `METADATA_FILE_BYTES`          | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The constant bounds each durable metadata file.                                                                                                                                    |
| `audit`                        | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`                                                                                                                                                                                        | unowned, unowned, unowned                                            | The audit independently rejects changed, incomplete, or failed stage evidence. A bounded negative marker never passes.                                                             |
| `declare_proof`                | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`                                                                                                                                                                                        | unowned, unowned, unowned                                            | The declaration admits one extracted proof within the remaining producer allowance.                                                                                                |
| `execute_tool`                 | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`, `axiom-smt/tools/bench/checkpoint/axiom_certificate_execution.py` | unowned, unowned, unowned, unowned, axiom-verit-certificate, unowned | The supervisor runs one stage in an owned scope and emits a closed record. The gate may use a stricter stage resource envelope. Oversized records become bounded negative markers. |
| `existing_owned_directory`     | `axiom-smt/tools/bench/checkpoint/proof_execution.py`                                                                                                                                                                                                                                                                                                                | unowned                                                              | The check rejects linked, missing, or unowned job directories.                                                                                                                     |
| `fingerprint`                  | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`                                                                                                                                                                                                                                                | unowned, unowned                                                     | The digest includes file bytes and inode identity.                                                                                                                                 |
| `preflight`                    | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The check verifies dependencies, host resources, and cleanup capability before reservation.                                                                                        |
| `proof_output_limit`           | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The exported module identifies the counted stream capture source for packet closure.                                                                                               |
| `predeclare_writable_proof`    | `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                                                                                                                                   | unowned, axiom-verit-certificate                                     | The reservation creates one producer proof inode and returns its exact writable binding.                                                                                           |
| `PRODUCER_RAW_PROOF_BYTES`     | `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                                                                                                                                   | unowned, axiom-verit-certificate                                     | The constant fixes the combined raw and proof allowance.                                                                                                                           |
| `CHECKER_OUTPUT_BYTES`         | `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                                                                                                                                   | unowned, axiom-verit-certificate                                     | The constant fixes the checker output allowance.                                                                                                                                   |
| `PROOF_MOUNT_BYTES`            | `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                                                                                                                                                                                                                | unowned                                                              | The constant reserves the private mount for the producer proof binding.                                                                                                            |
| `PROOF_DESTINATION`            | `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                                                                                                                                   | unowned, axiom-verit-certificate                                     | The path names the only writable proof destination in the producer sandbox.                                                                                                        |
| `proof_room`                   | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`                                                                                                                                 | unowned, unowned, unowned, unowned                                   | The check reports proof space left after a completed producer's counted raw output.                                                                                                |
| `reserve`                      | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The reservation spends one attempt identity and one job root.                                                                                                                      |
| `run`                          | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The exported module identifies the physical cgroup helper source for packet closure.                                                                                               |
| `stage_original`               | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The stage copies an exact original into the owned job tree.                                                                                                                        |
| `sync_dir`                     | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/proof_selected_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                    | unowned, unowned, unowned, unowned, axiom-verit-certificate          | The call makes owned directory entries durable.                                                                                                                                    |
| `proof_supervision.__file__`   | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The source path enters each method packet's dependency closure.                                                                                                                    |
| `proof_scratch_limit.__file__` | `axiom-smt/tools/bench/checkpoint/proof_execution.py`, `axiom-smt/tools/bench/checkpoint/alethe_execution.py`, `axiom-smt/tools/bench/checkpoint/verit_execution.py`, `axiom-smt/tools/bench/checkpoint/certificate_execution.py`                                                                                                                                    | unowned, unowned, unowned, axiom-verit-certificate                   | The launcher source path enters each method packet's dependency closure.                                                                                                           |

## 3. Operational shape

### Pipeline

1. Reservation preflight checks host capability and spends the attempt identity.
2. Original staging copies an exact source into the owned job tree.
3. Stage dispatch reserves the scope, scratch mountpoint, and optional producer proof inode.
4. A source-bound method may dispatch a gate stage after producer cleanup and before checker launch.
5. Sandbox startup pins inputs, mounts private storage, installs access controls, and attests the tool boundary.
6. Stage supervision counts output and proof growth, observes the owned scope, and records cleanup.
7. Independent audit rechecks source closure, retained files, budgets, and the stage outcome.

Live observation treats only the reserved scratch mountpoint as opaque after checking its host identity or exact
quota-backed tmpfs mount. Live observation counts a bounded atomic output marker and tolerates its disappearance during
publication. Live observation rereads a marker until its writer finishes it. It treats a tool `/proc` entry or child
cgroup that vanishes as an exit. When the scope empties, it waits `EXIT_GRACE_SECONDS` for the worker's exit.
Independent audit scans the retained tree after launcher cleanup.

## 4. Invariants

### I-1. The supervisor accepts each stage kind once per spent identity and requires a closed retained record.

A reused identity or unregistered file lets a later attempt impersonate an earlier result. A missing negative record
prevents independent audit from accepting a failed tool or cleanup path.

Guard: none. See: § 3 "Reservation preflight", § 3 "Stage supervision".

### I-2. The launcher exposes no writable host inode except the declared proof file after sandbox attestation.

A proof bind under the scratch rule cannot establish a file-specific Landlock guarantee. An unverified bind or inherited
descriptor lets a tool write outside the approved inode without changing its reported output.

Guard: none. See: § 3 "Sandbox startup".

### I-3. The supervisor accounts raw output, proof, checker output, metadata, and private mounts within one tree cap.

A monitor-only limit can miss a short write or rapid exit. An uncounted proof or mount can exceed the reserved footprint
while a stage reports success. An unverified live scratch path can hide unbounded files; the reserved tmpfs quota and
strict post-exit inventory close that gap. An unbounded temporary output marker can escape observation; the live scan
counts bounded marker bytes and rejects unrelated paths.

Guard: none. See: § 3 "Stage supervision".

### I-4. A gate stage runs in its own owned scope with stage-specific wall and CPU caps.

A gate that shares the producer or checker process scope can leave work alive when the next stage starts.

Guard: none. See: § 3 "Stage dispatch", § 3 "Stage supervision".

## 5. Decisions and alternatives

- **The producer proof bind sits on a private mount bounded by `PROOF_MOUNT_BYTES` with a file-specific Landlock rule.**
  The read-only root rejects direct file-bind destination creation. The scratch mount grants writes to its descendants,
  so a proof bind there inherits broader permission. A separate private mount preserves scratch writes while Landlock
  grants external write and truncate rights only to the exact proof file. Rejected: bind under the read-only root —
  destination creation fails. Rejected: bind under scratch — the scratch path rule covers the proof alias.
- **The producer reserves separate raw and proof ceilings before launch.** `RLIMIT_FSIZE` bounds each proof inode but
  cannot bound stdout and proof together. The supervisor rejects a sum above the combined allowance and counts both
  streams during execution and audit. A proof reaching its file limit fails even when a short write lets the tool exit
  cleanly. Rejected: live observation alone — a short write can finish between samples.
