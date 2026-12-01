---
type: architecture
component: axiom-resources
lifecycle: implemented
shape: [service]
summary: "The resource observer runs CI commands, bounds local workloads, and retains kernel memory evidence across completion and workflow finalization."
owns:
  - tools/publish/measure.py
  - tools/publish/test_measure.py
---

# Resource observation — `tools/publish/measure.py`

> `architecture` — component structure of record. Conventions: `docs/architecture-spec.md`. Rationale settled before
> implementation is cited, not restated; a `<key> § N` reference resolves against the matching `cites` key.

The resource observer runs CI commands, bounds local workloads, and retains kernel memory evidence across completion and workflow finalization.

```mermaid
flowchart LR
    CI[".github/workflows/ci.yml"]:::neighbour -->|"--system-scope, --finish, resource record"| C["Resource observation"]:::component
    PUB[".github/workflows/publication.yml"]:::neighbour -->|"--system-scope, --finish, resource record"| C
    OP["Local operator"]:::external -->|"user scope, --system-scope, --job-cgroup, --memory-max"| C
    GATE["tools/gate/landing/runtime.py"]:::neighbour -->|"--memory-max, memory_bounded"| C
    C -->|"memory counters and hierarchy identity"| CG[("Linux cgroup v2")]:::external
    C -->|"scope lifecycle and retained unit references"| SD["systemd"]:::external
    C -->|"descendant adoption and PID references"| PROC["Linux process supervision"]:::external
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — Resource observation connects workflow commands to kernel memory counters and owned process lifecycles.

## 1. Boundary

### Owns

| Area                 | Files                           | Responsibility                                                                                              |
| -------------------- | ------------------------------- | ----------------------------------------------------------------------------------------------------------- |
| Resource observation | `tools/publish/measure.py`      | Runs commands, retains memory evidence, finalizes records, and cleans up owned workloads.                   |
| Behavioral checks    | `tools/publish/test_measure.py` | Exercises hierarchy resolution, accounting, descendant completion, retained counters, and failure evidence. |

### Does not own

- **Workflow policy** — No architecture document covers `.github/workflows/ci.yml` or `.github/workflows/publication.yml`. The workflows define runner selection, job dependencies, timeouts, and artifact uploads.
- **CI execution** — [CI commands](architecture-ci.md) owns native archive production, shard execution, and complete test accounting.
- **Kernel accounting** — Linux owns cgroup counters, process adoption, and PID references. The systemd manager owns scope execution and unit lifecycle.

### Dependency direction

The observer imports no CI command helper. Workflows invoke both components and retain their distinct evidence.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam               | Consumer                                                                        | Counterpart                | Contract                                                                                                                                                                                                                                                                  |
| ------------------ | ------------------------------------------------------------------------------- | -------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `--job-cgroup`     | Local operator                                                                  | external                   | Runs commands with inclusive runner-cgroup accounting and owned descendant cleanup. Reaps adopted exits while the launcher runs. The launcher determines command success; adopted descendant exit codes remain diagnostic.                                                |
| `--finish`         | `.github/workflows/ci.yml`, `.github/workflows/publication.yml`                 | unowned, unowned           | Refreshes final counters in the existing `--out` record without promoting incomplete or failed measurements.                                                                                                                                                              |
| resource record    | `.github/workflows/ci.yml`, `.github/workflows/publication.yml`                 | unowned, unowned           | Writes atomic JSON at `--out` with coverage, completion, exit status, memory counters, RAM, and diagnostics. The CLI prints the same record.                                                                                                                              |
| user scope         | Local operator                                                                  | external                   | The default backend runs commands in an owned user systemd scope and records a disjoint setup-plus-workload upper bound.                                                                                                                                                  |
| `--system-scope`   | `.github/workflows/ci.yml`, `.github/workflows/publication.yml`, Local operator | unowned, unowned, external | Selects an owned systemd system scope through noninteractive privilege. Preserves compiler settings, verification context, Python tier selection, and workflow output paths.                                                                                              |
| `--memory-max`     | Local operator, `tools/gate/landing/runtime.py`                                 | external, unowned          | Requires a positive byte ceiling on an owned scope, disables swap, and verifies the effective kernel limits before starting the command. Job-cgroup observation and finalization reject this option. The resource record retains requested and verified effective limits. |
| `memory_bounded`   | `tools/gate/landing/runtime.py`                                                 | unowned                    | Reads current or named cgroup limits through every visible ancestor. A required bound or OOM check rejects missing enforcement or OOM events; a boolean check reports whether the requested ceiling and disabled swap apply.                                              |
| Runner environment | deployer                                                                        | external                   | Supplies readable Linux cgroup v2 counters and process supervision capabilities. Scope backends also require the selected systemd manager and its access prerequisites.                                                                                                   |

## 3. Operational shape

### Service

| Route/Operation              | Outcome classes                                        | Terminal states                                                                                                                                          |
| ---------------------------- | ------------------------------------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `--job-cgroup`               | success, child failure, signaled, incomplete           | Final counters bind the original mount and observer identity after launched descendants exit. Cleanup or observation failure leaves incomplete evidence. |
| user scope, `--system-scope` | success, child failure, signaled, oom-kill, incomplete | The owned parent slice retains workload counters through scope teardown. Slice removal follows the final read.                                           |
| bounded owned scope          | success, child failure, OOM, unenforced, incomplete    | The observer and child verify the actual workload cgroup before command launch. OOM evidence fails even when the launcher exits zero.                    |
| `--finish`                   | success, rejected, incomplete                          | The existing record receives final counters and a setup finish time. Failure and interruption remain fatal.                                              |

## 4. Invariants

### I-1. Coverage accounting distinguishes inclusive job peaks from disjoint setup and workload peaks.

If inclusive peaks join setup peaks by addition, evidence double-counts memory. If inclusive memory appears as workload-only memory, consumers infer unsupported isolation.

Guard: test:test_success_inherits_environment_and_finish_extends_inclusive_peak_without_summing, test:test_disjoint_peaks_have_a_conservative_combined_bound.

### I-2. Job completion binds final counters to the original mount identity and observer membership.

If membership or mount identity changes, a completed record can mix unrelated workloads. Missing, decreasing, or malformed final counters leave the bound unaccepted.

Guard: test:test_finish_rejects_oom_bad_peak_missing_events_and_changed_membership, test:test_mount_root_measurement_is_required_before_workload_launch.

### I-3. Job accounting limits RAM to physical memory and every finite visible ancestor limit.

If an ancestor limit disappears from accounting, the observer accepts peaks above the workload's accessible memory. An unreadable limit prevents acceptance.

Guard: test:test_effective_ram_requires_every_visible_limit_except_true_hierarchy_root, test:test_finish_rejects_oom_bad_peak_missing_events_and_changed_membership.

### I-4. Job measurements reject new OOM counters even when the launcher exits successfully.

If an allocation fails while the launcher exits successfully, exit status alone falsely accepts the job. Nonhierarchical event counters cannot establish descendant OOM coverage.

Guard: test:test_zero_exit_with_oom_increment_is_fatal, test:test_nonhierarchical_oom_events_are_rejected.

### I-5. Job observation reaps adopted descendants during execution and confines cleanup to owned processes.

If an adopted exit remains unreaped, workloads that wait for process disappearance stall. If a live descendant survives completion, final accounting omits active workload. If cleanup signals unrelated processes, another job terminates.

Guard: test:test_orphans_are_reaped_while_launcher_is_alive, test:test_double_forked_detached_descendant_is_reaped_and_unrelated_child_survives_cleanup.

### I-6. Scope observation retains parent-slice counters until final sampling and stops only its owned slice.

If teardown removes child counters before the final read, the last sample understates the kernel peak. If cleanup removes an unrelated slice, other jobs terminate.

Guard: test:test_hosted_teardown_uses_exact_parent_peak_and_ignores_unset_scope_peak, test:test_owned_slice_cleanup_failure_and_wrong_scope_are_fatal.

### I-7. Observation publishes an incomplete checkpoint before launching work and never promotes interrupted or failed records.

If finalization converts a partial record into success, artifact consumers accept memory evidence that lacks a completed workload.

Guard: test:test_incomplete_or_failed_records_never_pass_and_are_atomically_replaced, test:test_interrupt_retains_late_cleanup_counters_without_accepting_incomplete_bound.

### I-8. Resource diagnostics omit commands and environment values and preserve known failing paths.

If failure evidence reproduces commands or environment values, logs and uploaded artifacts disclose workload secrets.

Guard: test:test_launch_failure_keeps_incomplete_evidence_without_command_or_environment, test:test_resource_parser_diagnostics_name_the_failing_file.

### I-9. Scope memory ceilings bind the actual workload and disable swap before it starts.

If a lease marker substitutes for kernel limits, an observer can move the command to an unbounded sibling scope. Missing limits, nonhierarchical event mounts, or OOM events prevent acceptance. A stricter visible ancestor remains effective.

Guard: test:test_real_bounded_scope_normal_oom_descendants_and_sibling_movement, test:test_bounded_scope_rejects_nonhierarchical_events_before_workload_launch.

## 5. Decisions and alternatives

- **The two backends expose different coverage contracts.** Job observation reads the existing mount-root cgroup without creating child groups. Its inclusive peak covers setup, command descendants, and same-container daemon work. A true hierarchy root without memory counters is unsupported. Rejected: process RSS aggregation, because it omits kernel charges and descendant lifetime; writable delegation, because read-only accounting needs no delegated subtree.
- **Systemd observation retains an owned parent slice outside the observer's cgroup.** The parent preserves descendant counters after child-scope teardown. Scope records combine that workload peak with the observer cgroup's setup peak and report physical RAM. Rejected: final child-scope reads, because disappearing groups destroy their counters.
- **Job supervision follows adopted descendants.** Detached sessions can leave the original process group. PID references protect cleanup from identifier reuse, and the original launcher retains responsibility for command success. Rejected: process-group cleanup, because detached descendants survive it; treating every orphan exit as command failure, because launchers decide which child failures affect their result.
- **Hierarchy resolution verifies process membership before selecting a visible mount.** Cgroup namespace membership and overmounts can make direct path concatenation name a different group. Rejected: arbitrary subtree selection, because an available counter alone does not prove workload coverage.
- **Local ceilings use the existing owned scope backend.** Kernel limits are checked at the command boundary, independently of CPU-lease markers. Rejected: inheriting an assumed cap, because a new scope can be a sibling of the leased process.
