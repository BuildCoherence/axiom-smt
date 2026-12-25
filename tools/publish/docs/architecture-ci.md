---
type: architecture
component: axiom-ci
lifecycle: implemented
shape: [service]
summary: "CI commands select full verification or validated reuse, isolate Python tool tests, and account for native feature-matrix execution."
owns:
  - tools/publish/ci_checks.py
  - tools/publish/test_ci_checks.py
  - tools/publish/ci_test_source.py
  - tools/publish/test_ci_test_source.py
  - tools/publish/verification.py
  - tools/publish/test_verification.py
  - tools/publish/tool_tests.py
  - tools/publish/test_tool_tests.py
  - tools/publish/python-tiers.json
  - tools/publish/python-skips.json
---

# CI commands — `tools/publish/ci_checks.py`

> Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
> against the matching cites key.

CI commands select full verification or validated reuse, isolate Python tool tests, and account for native feature-matrix execution.

```mermaid
flowchart LR
    CI[".github/workflows/ci.yml"]:::neighbour -->|"archive, shard, account-all, clippy, faults, weekly, fetch, aggregate, toolchain, smoke, decision, tool_tests.py --tier"| C["CI commands"]:::component
    PUB[".github/workflows/publication.yml"]:::neighbour -->|"fetch, scan, aggregate"| C
    OP["Local operator"]:::external -->|"account"| C
    RELAY["tools/publish/relay.py"]:::neighbour -->|"proof_inputs, parse_json, collect, validate_snapshot, decide, validate_decision, require_ci_run, require_full, VerificationError"| C
    GATEPY["tools/gate/gate.py"]:::neighbour -->|"faults"| C
    LOCAL["tools/gate/landing/runtime.py"]:::neighbour -->|"proof_inputs, proof_inputs_from_directory"| C
    C -->|"native archive and execution commands"| NEXT["Cargo and nextest"]:::external
    C -->|"run and job metadata GET requests"| GH["GitHub Actions"]:::external
    C -->|"solver identity and Git tree access"| SOURCE["source_tree.py"]:::neighbour
    C -->|"case interpretation"| GATE["tools/bench/nextest_gate.py"]:::neighbour
    C -->|"publication scan invocation"| SCAN["tools/publish/scan.py"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — CI commands connect workflows and local consumers to verification policy, native execution, and metadata readers.

## 1. Boundary

### Owns

| Area                     | Files                                                                                                                                               | Responsibility                                                                                                                                  |
| ------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------- |
| CI commands              | `tools/publish/ci_checks.py`                                                                                                                        | Produces feature artifacts, executes their parts, checks smoke answers, accounts for the matrix, and runs the fault-injection and weekly lanes. |
| Source preparation       | `tools/publish/ci_test_source.py`                                                                                                                   | Produces exclusive copied workspace inputs and adapters for library roles.                                                                      |
| Full verification policy | `tools/publish/verification.py`                                                                                                                     | Binds input identities and complete hosted evidence to full or reused decisions.                                                                |
| Python tool execution    | `tools/publish/tool_tests.py`                                                                                                                       | Discovers classified modules, runs one selected tier, and records timed results with bounded skips.                                             |
| Python configuration     | `tools/publish/python-tiers.json`, `tools/publish/python-skips.json`                                                                                | Declares complete module tiers, full input dependencies, and skip ceilings.                                                                     |
| Behavioral checks        | `tools/publish/test_ci_checks.py`, `tools/publish/test_ci_test_source.py`, `tools/publish/test_verification.py`, `tools/publish/test_tool_tests.py` | Exercises native artifacts, source isolation, proof provenance, and module execution boundaries.                                                |

### Does not own

- **Case semantics** — `tools/bench/nextest_gate.py` defines listing and JUnit interpretation. No architecture document covers that file.
- **Job graphs** — `.github/workflows/ci.yml` and `.github/workflows/publication.yml` select GitHub-hosted runners and define jobs, schedules, permissions, and artifact transfers. No architecture document covers those files.
- **Resource observation** — [Resource observation](architecture-resources.md) owns command memory evidence, descendant completion, and finalization.
- **Solver semantics** — The Rust components define solver behavior and original test bodies under `crates/axiom-smt/src/`.
- **Publication scanning** — `tools/publish/scan.py` defines scan policy. No architecture document covers that file.
- **Source identity** — `tools/publish/source_tree.py` delegates historical solver identity and Git access to `tools/gate/landing/source_tree.py`. No architecture document covers those files.
- **Landing and transport** — `tools/gate/landing/runtime.py` binds local gate inputs. `tools/publish/relay.py` validates bundles, transports status snapshots, and advances remote references. No architecture document covers those files.

### Dependency direction

CI commands depend on source preparation, verification policy, and nextest accounting. Verification policy depends on source identity and metadata readers, without importing relay transport. Source preparation excludes mutable targets and checkout metadata from copied build inputs.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                          | Consumer                                                        | Counterpart      | Contract                                                                                                                                                                                                                   |
| ----------------------------- | --------------------------------------------------------------- | ---------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `archive`                     | `.github/workflows/ci.yml`                                      | unowned          | Writes one complete feature directory after native builds, archive listings, doctests, and inventory validation succeed (I-1). Binary, integration, and doctest builds use the original source.                            |
| `shard`                       | `.github/workflows/ci.yml`                                      | unowned          | Verifies feature artifacts and runs each `PARTS` entry's requested slice within the shared `SHARD_SECONDS` budget, using the producer's original checkout path (I-3, I-7). Separate stores retain each part's raw results. |
| `account-all`                 | `.github/workflows/ci.yml`                                      | unowned          | Requires inventory artifacts for every `MATRIX_FEATURES` entry and complete result artifacts for every `MATRIX_FEATURES`/`SHARDS` pair. Names match exactly (I-4).                                                         |
| `account`                     | Local operator                                                  | external         | Checks one feature inventory against its ordered `SHARDS` result directories; every part uses its own inventory for interpretation.                                                                                        |
| `clippy`                      | `.github/workflows/ci.yml`                                      | unowned          | Checks every solver target for the selected feature configuration with warnings denied.                                                                                                                                    |
| `faults`                      | `.github/workflows/ci.yml`, `tools/gate/gate.py`                | unowned, unowned | Runs every integration test of the solver and the native consumer with `test-panic-injection` compiled in, including the native consumer's ignored fault tests (I-13).                                                     |
| `weekly`                      | `.github/workflows/ci.yml`                                      | unowned          | Runs `WEEKLY_GROUPS` library tests, built in the archive roles to fit hosted memory, and `WEEKLY_MODULES` real-binary checks. The workflow calls it for the weekly schedule and on-demand dispatch only (I-13).            |
| `fetch`                       | `.github/workflows/ci.yml`, `.github/workflows/publication.yml` | unowned, unowned | Fetches the workspace's shared locked dependency graph.                                                                                                                                                                    |
| `aggregate`                   | `.github/workflows/ci.yml`, `.github/workflows/publication.yml` | unowned, unowned | Generic aggregation requires every job's success. Tiered aggregation permits only the validated decision's heavy skips (I-10).                                                                                             |
| `toolchain`                   | `.github/workflows/ci.yml`                                      | unowned          | Requires the running compiler version to equal the pinned toolchain.                                                                                                                                                       |
| `scan`                        | `.github/workflows/publication.yml`                             | unowned          | Invokes the existing scanner and selects generic checks for fork pull requests.                                                                                                                                            |
| `smoke`                       | `.github/workflows/ci.yml`                                      | unowned          | Builds the debug solver and requires exact SAT and UNSAT answers before publishing its receipt.                                                                                                                            |
| `decision`                    | `.github/workflows/ci.yml`                                      | unowned          | Emits full or reuse mode with exact input identities and original full-proof provenance. Schedules, dispatches, and repair references force full work.                                                                     |
| `tool_tests.py --tier`        | `.github/workflows/ci.yml`                                      | unowned          | Runs each selected module once, including both tiers in full mode. Receipts separate explicit exclusions and fast-mode full-tier reuse from counted skips (I-11).                                                          |
| `proof_inputs`                | `tools/publish/relay.py`, `tools/gate/landing/runtime.py`       | unowned, unowned | Computes committed proof identity independently of the historical solver identity format.                                                                                                                                  |
| `proof_inputs_from_directory` | `tools/gate/landing/runtime.py`                                 | unowned          | Computes matching proof identity from actual working files and rejects unsafe input paths.                                                                                                                                 |
| `parse_json`                  | `tools/publish/relay.py`                                        | unowned          | Rejects duplicate or malformed status JSON fields.                                                                                                                                                                         |
| `collect`                     | `tools/publish/relay.py`                                        | unowned          | Reads bounded run and attempt-specific job metadata through the supplied `api` reader. The reader preserves complete pagination and failed prior attempts.                                                                 |
| `validate_snapshot`           | `tools/publish/relay.py`                                        | unowned          | Requires coherent repository, main, clocks, attempts, and metadata within `MAX_SNAPSHOT_AGE`.                                                                                                                              |
| `decide`                      | `tools/publish/relay.py`                                        | unowned          | Selects full work or an eligible identical-input proof. Ordinary preparation rejects expired or contradicted scheduled or forced-full evidence (I-8, I-9).                                                                 |
| `validate_decision`           | `tools/publish/relay.py`                                        | unowned          | Recomputes candidate and ancestor proof identities before accepting provenance. Repair decisions require full mode.                                                                                                        |
| `require_ci_run`              | `tools/publish/relay.py`                                        | unowned          | Validates the selected successful relay push's exact branch, attempt, and full or explicitly reused job graph.                                                                                                             |
| `require_full`                | `tools/publish/relay.py`                                        | unowned          | Requires complete fresh full evidence for the exact requested commit and supplied run constraints (I-12).                                                                                                                  |
| `VerificationError`           | `tools/publish/relay.py`                                        | unowned          | Reports invalid identity, metadata, provenance, or completion as a rejected verification request.                                                                                                                          |
| CI environment                | deployer                                                        | external         | Supplies compiler storage/settings, aggregate outcomes, and repository-scoped metadata credentials. `AMBIENT_COMPILER` settings reject archive production.                                                                 |
| Python tier configuration     | deployer                                                        | external         | Classifies every discovered module and supplies full-input dependencies with separate fast and full skip ceilings. Unknown or stale classifications reject execution.                                                      |

## 3. Operational shape

### Service

| Route/Operation                                       | Outcome classes                            | Terminal states                                                                                                                                                      |
| ----------------------------------------------------- | ------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `archive`                                             | complete, rejected, child failure          | A validated manifest appears last, or partial evidence remains without a manifest. Inventory inputs retain its manifest and listings, excluding executable archives. |
| `shard`                                               | complete, rejected, child failure, timeout | Completion binds the feature inventory, logical index, and every raw result digest; incomplete runs retain available raw results without completion.                 |
| `account`, `account-all`                              | complete, rejected                         | Every active case passes once, or accounting fails.                                                                                                                  |
| `faults`, `weekly`                                    | success, failure                           | Every selection runs at least one test and passes, or the first failing or empty selection fails the command.                                                        |
| `clippy`, `fetch`, `toolchain`, `scan`, `smoke`       | success, failure                           | Child failures and contradicted smoke answers fail the command.                                                                                                      |
| `decision`, `decide`                                  | full, reuse, rejected                      | A decision binds candidate inputs and original full provenance, or policy rejects the request.                                                                       |
| `collect`, `validate_snapshot`                        | complete, rejected                         | Complete bounded metadata passes identity and freshness checks, or policy rejects the snapshot.                                                                      |
| `tool_tests.py --tier`                                | complete, test failure, rejected           | Timed receipts retain tests and counted skips. Fast receipts also name omitted modules and the reused commit.                                                        |
| `proof_inputs`, `proof_inputs_from_directory`         | complete, rejected                         | Regular selected inputs produce a proof digest, or unsafe inputs reject identity computation.                                                                        |
| `require_ci_run`, `require_full`, `validate_decision` | complete, rejected                         | Exact evidence satisfies provenance constraints, or policy rejects the proof.                                                                                        |
| `aggregate`                                           | success, rejected                          | Every fast job succeeds and heavy results satisfy the decision, or aggregation fails. Generic aggregation requires all jobs to succeed.                              |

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

### I-8. Reused results bind identical inputs to a complete trusted ancestor's full run and attempt.

If metadata substitutes aggregate success for complete job evidence, skipped correctness work appears verified. If input identities differ, consumers reuse unrelated results.

Guard: test:test_solver_or_verification_input_change_forces_full, test:test_missing_or_skipped_full_job_and_wrong_marker_never_create_proof.

### I-9. Reuse retains original full completion age and cannot hide a newer failed scheduled or forced-full verification.

If reuse or a partial rerun refreshes completion age, unverified inputs retain a fresh proof indefinitely. If newer failed evidence disappears, ordinary preparation accepts contradicted results.

Guard: test:test_partial_rerun_cannot_renew_old_full_age, test:test_failed_forced_full_push_requires_repair_until_newer_complete_full_pass.

### I-10. Tiered aggregation accepts heavy skips only with validated reuse and successful fast jobs.

If aggregation accepts arbitrary skipped jobs, an incomplete full run appears successful. If the decision changes between jobs, unrelated proof provenance authorizes skipped work.

Guard: test:test_ci_aggregate_requires_exact_expected_statuses_and_decision, test:test_reused_decision_must_bind_current_and_original_git_identity.

### I-11. Python execution accounts every classified module once and records reused omissions separately from counted skips.

If discovery admits unclassified modules, a Rust builder executes on the fast path. If omissions count as skips, skip ceilings obscure missing module execution.

Guard: test:test_full_and_fast_tiers_cover_modules_once_and_name_reused_omissions, test:test_registry_refuses_unknown_stale_duplicate_and_invalid_entries_before_importing.

### I-12. Exact full verification binds the requested commit despite equal ancestor input identities.

If an equal-input ancestor substitutes for the requested commit, the public flip lacks full evidence for its published bytes.

Guard: test:test_exact_full_requires_selected_sha_run_attempt_branch_and_fresh_session.

### I-13. The fault-injection and weekly lanes fail when any of their selections matches no test.

If a renamed test or feature empties a selection, planted faults or slow checks stop running while CI stays green.

Guard: test:test_fault_lane_refuses_empty_selections_and_stops_at_each_failure, test:test_weekly_lane_refuses_any_group_without_a_matching_test.

## 5. Decisions and alternatives

- **Native archives remain separate through execution.** Each archive carries its own nextest executable metadata. Overlaying archive payloads lets repeated library identities overwrite each other. Rejected: combined tarballs or invented merged native metadata, because neither preserves the native archive contract.
- **The artifact schema fixes the native archive roles declared by `PARTS`.** The producer and consumers share one bounded role set; new unassigned library tests fail duplicate accounting. Rejected: runtime-extensible partitions, because role negotiation introduces another coverage boundary.
- **Coverage accounting uses compiled listings from each native archive.** A separate committed inventory snapshot requires a refresh procedure and can drift from executable inputs. Rejected: a permanent expected-test snapshot, because the compiled listing already supplies the consumer's case identity.

- **Library selection belongs to copied build inputs.** The renderer excludes unselected executable test attributes while retaining helpers and original names. Original Rust, Cargo configuration and the production wrapper remain unchanged. Rejected: production annotations or hidden wrapper-only selection, because those alter production bytes or obscure Cargo's inputs.
- **Completed role targets have bounded lifetimes.** Native archives retain their own executable metadata after source and target cleanup. Rejected: retaining every role target, because file-cache charges accumulate across sequential compilation.
- **Other-target archives restore the embedded binary path.** Integration tests embed Cargo binary paths at compilation. Their original-source build and extraction share `other_directory`; consumers reject existing output rather than overwriting it. Rejected: default temporary extraction, because runtime metadata relocation does not rewrite embedded strings.

- **Copied quantified test readers use the current shell digest tool.** Source preparation binds its executable path into input identity and preserves the executable basename for multicall tools. Hash, status, and line-count checks remain intact. Rejected: installing an obsolete workstation store closure, because tests need the declared shell tool rather than an unrelated historical closure.

- **Reuse refers to complete evidence, without restoring compiled outputs.** Git identities and original run/attempt metadata determine eligibility. Rejected: trusting compiled cache entries, because stale or poisoned output can give a wrong pass.
- **Proof inputs extend the historical solver identity independently.** Full Python dependencies and verification recipes invalidate correctness evidence without rewriting benchmark history. Rejected: hashing every repository file, because unrelated scanner, documentation, and inventory-only changes would force expensive execution.
- **The Python registry names both execution tiers explicitly.** Discovery rejects unclassified modules rather than inferring purity from filenames. Rejected: counted skips for omitted modules, because omissions would consume the ceiling that detects lost test capability.
- **The fault lane is a step of an existing job, outside `MATRIX_FEATURES`.** Integration tests reach the injection hooks through a process or public API boundary, so the lane runs those tests once. Rejected: a fifth sharded feature row, because it would repeat the whole library suite, and new job names would invalidate recorded full evidence.
- **The local gate covers a subset of the hosted feature rows.** `tools/gate/gate.py` tests `certify` and `proofs,certify`, and hosted CI tests all four rows before a landing. `--full-matrix` restores every row while hosted CI is unavailable. Rejected: repeating all rows in both places, because hosted CI already runs them for the same inputs.
