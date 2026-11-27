---
type: architecture
component: axiom-ci
lifecycle: implemented
shape: [service]
summary: "The CI command helper builds native test archives, executes logical shards, and verifies complete feature-matrix results."
owns:
  - tools/publish/ci_checks.py
  - tools/publish/test_ci_checks.py
  - tools/publish/ci_test_source.py
  - tools/publish/test_ci_test_source.py
---

# CI commands — `tools/publish/ci_checks.py`

> Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
> against the matching cites key.

The CI command helper builds native test archives, executes logical shards, and verifies complete feature-matrix results.

```mermaid
flowchart LR
    CI[".github/workflows/ci.yml"]:::neighbour -->|"archive, shard, account-all, clippy, fetch, aggregate, toolchain"| C["CI commands"]:::component
    PUB[".github/workflows/publication.yml"]:::neighbour -->|"fetch, scan, aggregate"| C
    OP["Local operator"]:::external -->|"account"| C
    C -->|"native archive and execution commands"| NEXT["Cargo and nextest"]:::external
    C -->|"case interpretation"| GATE["tools/bench/nextest_gate.py"]:::neighbour
    C -->|"publication scan invocation"| SCAN["tools/publish/scan.py"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — CI commands connect workflow jobs to native test tools and existing accounting.

## 1. Boundary

### Owns

| Area               | Files                                                                     | Responsibility                                                                          |
| ------------------ | ------------------------------------------------------------------------- | --------------------------------------------------------------------------------------- |
| CI commands        | `tools/publish/ci_checks.py`                                              | Produces feature artifacts, executes their parts, and accounts for the complete matrix. |
| Source preparation | `tools/publish/ci_test_source.py`                                         | Produces exclusive copied workspace inputs and adapters for library roles.              |
| Behavioral checks  | `tools/publish/test_ci_checks.py`, `tools/publish/test_ci_test_source.py` | Exercises compiler inputs, native archives, command boundaries, and failure plants.     |

### Does not own

- **Case semantics** — `tools/bench/nextest_gate.py` defines listing and JUnit interpretation. No architecture document covers that file.
- **Job graphs** — No architecture document covers `.github/workflows/ci.yml` or `.github/workflows/publication.yml`. The workflows select runners, including Namespace, and define jobs, timeouts, artifact transfers, and archive profile overrides.
- **Resource observation** — [Resource observation](architecture-resources.md) owns command memory evidence, descendant completion, and finalization.
- **Solver semantics** — The Rust components define solver behavior and original test bodies under `crates/axiom-smt/src/`.
- **Publication scanning** — `tools/publish/scan.py` defines scan policy. No architecture document covers that file.

### Dependency direction

The helper imports source preparation and existing nextest accounting. Neither dependency imports CI commands.

Source preparation copies the root manifests, lock, Cargo configuration, both crates, and benchmark tool inputs. Mutable targets and checkout metadata remain outside those copies.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam           | Consumer                                                        | Counterpart      | Contract                                                                                                                                                                                                                   |
| -------------- | --------------------------------------------------------------- | ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `archive`      | `.github/workflows/ci.yml`                                      | unowned          | Writes one complete feature directory after native builds, archive listings, doctests, and inventory validation succeed (I-1). Binary, integration, and doctest builds use the original source.                            |
| `shard`        | `.github/workflows/ci.yml`                                      | unowned          | Verifies feature artifacts and runs each `PARTS` entry's requested slice within the shared `SHARD_SECONDS` budget, using the producer's original checkout path (I-3, I-7). Separate stores retain each part's raw results. |
| `account-all`  | `.github/workflows/ci.yml`                                      | unowned          | Requires inventory artifacts for every `MATRIX_FEATURES` entry and complete result artifacts for every `MATRIX_FEATURES`/`SHARDS` pair. Names match exactly (I-4).                                                         |
| `account`      | Local operator                                                  | external         | Checks one feature inventory against its ordered `SHARDS` result directories; every part uses its own inventory for interpretation.                                                                                        |
| `clippy`       | `.github/workflows/ci.yml`                                      | unowned          | Checks every solver target for the selected feature configuration with warnings denied.                                                                                                                                    |
| `fetch`        | `.github/workflows/ci.yml`, `.github/workflows/publication.yml` | unowned, unowned | Fetches the workspace's shared locked dependency graph before tool tests consume it.                                                                                                                                       |
| `aggregate`    | `.github/workflows/ci.yml`, `.github/workflows/publication.yml` | unowned, unowned | Succeeds only when every required job reports success.                                                                                                                                                                     |
| `toolchain`    | `.github/workflows/ci.yml`                                      | unowned          | Requires the running compiler version to equal the pinned toolchain.                                                                                                                                                       |
| `scan`         | `.github/workflows/publication.yml`                             | unowned          | Invokes the existing scanner and selects generic checks for fork pull requests.                                                                                                                                            |
| CI environment | deployer                                                        | external         | Supplies Cargo target storage, build settings, and aggregate job outcomes independently of the runner provider. Nonempty inherited settings named by `AMBIENT_COMPILER` reject archive production.                         |

## 3. Operational shape

### Service

| Route/Operation                        | Outcome classes                            | Terminal states                                                                                                                                                      |
| -------------------------------------- | ------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `archive`                              | complete, rejected, child failure          | A validated manifest appears last, or partial evidence remains without a manifest. Inventory inputs retain its manifest and listings, excluding executable archives. |
| `shard`                                | complete, rejected, child failure, timeout | Completion binds the feature inventory, logical index, and every raw result digest; incomplete runs retain available raw results without completion.                 |
| `account`, `account-all`               | complete, rejected                         | Every active case passes once, or the command fails.                                                                                                                 |
| `clippy`, `fetch`, `toolchain`, `scan` | success, failure                           | Child commands and validation retain failure status.                                                                                                                 |
| `aggregate`                            | success, rejected                          | Every required job succeeds, or the command fails.                                                                                                                   |

## 4. Invariants

### I-1. Archive completeness binds every fixed native part, its raw listing, and one feature identity.

If incomplete artifacts appear complete, consumers can execute stale binaries and report results against unrelated listings.

Guard: test:test_archive_build_list_doc_failures_never_publish_manifest, test:test_archive_validation_plants_reach_real_shard_cli.

### I-2. Library parts preserve original case identities, remain disjoint, and exclude once-only binary and integration suites.

If a library item appears in multiple parts, a case can execute repeatedly. If an empty suite disappears, binary coverage silently shrinks.

Guard: test:test_archive_validation_plants_reach_real_shard_cli, test:test_accounting_plants_reject_missing_duplicate_unexpected_ignored_and_partial_results.

### I-3. A logical shard completes only after every part succeeds within the shared `SHARD_SECONDS` budget.

If a failed process leaves valid XML, a shard can falsely report success. If preflight or parts receive independent budgets, total execution can exceed `SHARD_SECONDS`.

Guard: test:test_nonzero_and_missing_junit_never_complete_even_with_other_valid_results, test:test_complete_cli_shards_and_account_use_every_part.

### I-4. Matrix accounting requires exact artifact names and every active case exactly once across complete logical shards.

If artifact names overlap, accounting can mix feature configurations. If missing, unexpected, duplicate, skipped, failed, or pending cases escape validation, an incomplete matrix can appear successful.

Guard: test:test_exact_matrix_names_include_proofs_and_proofs_certify, test:test_accounting_plants_reject_missing_duplicate_unexpected_ignored_and_partial_results.

### I-5. Cargo receives copied role sources and exclusive targets bound to input, renderer, and runtime-tool identity.

If Cargo cannot distinguish role inputs or their selected runtime tool, an archive can reuse incompatible binaries.

Guard: test:test_source_and_renderer_changes_change_compiler_input_identity, test:test_runtime_digest_tool_path_changes_identity_and_preserves_multicall_name.

### I-6. Source preparation preserves originals and supplies copied test inputs with original fixture paths and an available digest tool.

If preparation mutates original source, ordinary builds change. If manifest paths name discarded copies or digest commands name an unavailable store, tests lose their runtime inputs. The two quantified test readers use the selected shell digest executable; unavailable tools or changed command mappings reject preparation.

Guard: test:test_runtime_digest_archives_keep_actual_fixture_checks_after_source_cleanup, test:test_missing_digest_tool_and_unsupported_reader_mapping_leave_no_output.

### I-7. Other-target builds and extraction share an exclusively owned checkout-relative path without overwrite.

If extraction moves embedded binary paths, integration tests cannot execute the CLI. If ownership overlaps, a shard can clobber another shard's executables.

Guard: test:test_real_archives_restore_embedded_binary_paths_without_producer_targets, test:test_other_target_ownership_refuses_stale_concurrent_and_symlink_outputs.

## 5. Decisions and alternatives

- **Native archives remain separate through execution.** Each archive carries its own nextest executable metadata. Overlaying archive payloads lets repeated library identities overwrite each other. Rejected: combined tarballs or invented merged native metadata, because neither preserves the native archive contract.
- **The artifact schema fixes the native archive roles declared by `PARTS`.** The producer and consumers share one bounded role set; new unassigned library tests fail duplicate accounting. Rejected: runtime-extensible partitions, because role negotiation introduces another coverage boundary.
- **Coverage accounting uses compiled listings from each native archive.** A separate committed inventory snapshot requires a refresh procedure and can drift from executable inputs. Rejected: a permanent expected-test snapshot, because the compiled listing already supplies the consumer's case identity.

- **Library selection belongs to copied build inputs.** The renderer excludes unselected executable test attributes while retaining helpers and original names. Original Rust, Cargo configuration and the production wrapper remain unchanged. Rejected: production annotations or hidden wrapper-only selection, because those alter production bytes or obscure Cargo's inputs.
- **Completed role targets have bounded lifetimes.** Native archives retain their own executable metadata after source and target cleanup. Rejected: retaining every role target, because file-cache charges accumulate across sequential compilation.
- **Other-target archives restore the embedded binary path.** Integration tests embed Cargo binary paths at compilation. Their original-source build and extraction share `other_directory`; consumers reject existing output rather than overwriting it. Rejected: default temporary extraction, because runtime metadata relocation does not rewrite embedded strings.

- **Copied quantified test readers use the current shell digest tool.** Source preparation binds its executable path into input identity and preserves the executable basename for multicall tools. Hash, status, and line-count checks remain intact. Rejected: installing an obsolete workstation store closure, because tests need the declared shell tool rather than an unrelated historical closure.
