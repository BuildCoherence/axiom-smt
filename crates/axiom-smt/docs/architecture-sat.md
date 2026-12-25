---
type: architecture
component: axiom-smt-sat
lifecycle: implemented
shape: [pipeline]
summary: "The SAT core solves Boolean clauses and assumptions with owned CDCL search and fixed-point theory callbacks."
owns:
  - crates/axiom-smt/src/engine/sat/**
  - crates/axiom-smt/src/engine/lit.rs
excludes:
  - path: crates/axiom-smt/src/engine/theory.rs
    owner: axiom-smt-theory
  - path: crates/axiom-smt/src/engine/theory/**
    owner: axiom-smt-theory
  - path: crates/axiom-smt/src/engine/artifact.rs
    owner: axiom-smt-engine-core
  - path: crates/axiom-smt/src/engine/encode.rs
    owner: axiom-smt-engine-core
---

# SAT core — `crates/axiom-smt/src/engine/sat`

> Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
> against the matching cites key.

The SAT core solves Boolean clauses and assumptions with owned CDCL search and fixed-point theory callbacks.

```mermaid
flowchart LR
    E["src/engine"]:::neighbour -->|"sat::Solver, sat::Solver::new_with_certificate, sat::Solver::certificate, sat::Solver::into_checked_artifacts, sat::Solver::park_check_remains, sat::Solver::take_checked_artifacts, sat::Solver::into_certificate_and_disposal, sat::certificate::ConsumptionSink, sat::SolveResult, sat::SolveUnknown, sat::SolverStats, lit::Lit, lit::Var, sat::certificate::ProofPolicy, sat::certificate::ProofPolicy::ProofClauses, sat::certificate::ProofPolicy::ENABLED, sat::certificate::NoLrat, sat::certificate::ProofIds, sat::Solver::latch_encoding_error, sat::certificate::RebuildCertificate, sat::certificate::RebuildCertificate::into_consumer, sat::certificate::DeferredJoinSink, sat::Solver::add_clause_with_artifact, sat::Solver::admit_artifact, sat::Solver::artifact_discipline, sat::Solver::artifact_metadata, sat::Solver::assumption_artifact, sat::Solver::freeze_var, sat::Solver::is_frozen, sat::Solver::keep_assumption_levels, sat::Solver::reserve_artifacts, sat::Solver::set_artifact_context, sat::Solver::unknown_reason, sat::Solver::validate_artifact_admission, sat::certificate::RootNormalization, sat::bve::Plan, sat::bve::Elimination, sat::bve::plan_owned, sat::bve::Plan::live_clauses, sat::bve::Plan::reconstruct, sat::bve::Plan::original_satisfied, sat::bve::MAX_RESOLVENT_WIDTH, sat::Solver::exclude_eliminated_variables, sat::Solver::focus_reduced_search"| C
    TH["src/engine/theory"]:::neighbour -->|"lit::LBool, lit::Lit, lit::Var, sat::extension::ExtensionCtx, sat::extension::ExtensionVar, sat::extension::AssignmentId, sat::extension::AssignmentReason, sat::extension::ExtensionEntry"| C
    B["src/bin/axiom-sat.rs"]:::neighbour -->|"sat::Solver, sat::SolveResult, sat::SolverStats, lit::LBool, lit::Lit, lit::Var"| C
    S["src/session.rs"]:::neighbour -->|"sat::SolverStats"| C
    W["src/engine/worker"]:::neighbour -->|"lit::Lit, lit::Var, sat::Solver, sat::SolveResult, sat::Solver::add_clause_with_artifact, sat::Solver::admit_artifact, sat::Solver::freeze_var, sat::Solver::set_artifact_context, sat::Solver::validate_artifacts"| C
    F["src/script_route/ufla/finite_domain.rs"]:::neighbour -->|"lit::LBool, lit::Var"| C
    subgraph this["src/engine/sat"]
        C["SAT core"]:::component
    end
    C -->|"artifact ledgers, provenance sets, shared hash collections, parked remains slot"| E
    C -->|"theory callbacks, typed theory values, theory::Theory::preferred_phase"| TH
    C -->|"captured query validity"| Q["src/query.rs"]:::neighbour
    C -->|"stop control"| K["src/check_control.rs"]:::neighbour
    C -->|"sorts"| U["src/term.rs"]:::neighbour
    C -->|"exact rational values"| X["src/exact.rs"]:::neighbour
    C -->|"certificate sink and transient evidence, deferred artifact joins"| A["src/certify"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the SAT core and its one-hop neighbours.

## 1. Boundary

### Owns

| Area               | Files        | Responsibility                                                                                                                       |
| ------------------ | ------------ | ------------------------------------------------------------------------------------------------------------------------------------ |
| Boolean search     | `sat/**`     | The CDCL core owns Boolean search, [Proof Clause ID](GLOSSARY.md#proof-clause-id)s, callback application, and certificate admission. |
| Clause elimination | `sat/bve.rs` | The planner derives reduced clauses and solve-scoped model extensions from unfrozen pivot occurrences.                               |
| Boolean identity   | `lit.rs`     | Dense signed literals identify variables and assignment values.                                                                      |

### Does not own

- **Theory interface** — `crates/axiom-smt/src/engine/theory.rs` belongs to `axiom-smt-theory`. That component owns callback
  request validity, the [Validity Guard](GLOSSARY.md#validity-guard), and the theory contract.
- **Theory coordination** — `crates/axiom-smt/src/engine/theory/**` belongs to `axiom-smt-theory`. The
  [Theory Hub](GLOSSARY.md#theory-hub) coordinates equality and plugins.
- **Artifact validity** — `crates/axiom-smt/src/engine/artifact.rs` belongs to `axiom-smt-engine-core`. That component defines
  pass validity and source support composition.
- **Query lowering** — `crates/axiom-smt/src/engine/encode.rs` belongs to `axiom-smt-engine-core`. That component submits
  clauses and reconstructs checked answers.
- **Engine ownership** — `crates/axiom-smt/src/engine/owned.rs` belongs to `axiom-smt-engine-core`. That component is the
  engine owner, holding SAT, the [Theory Hub](GLOSSARY.md#theory-hub), projections, and gate recipes for one check.

- **Public answers** — `crates/axiom-smt/src/session.rs` validates and publishes results. No architecture doc covers that file.

### Dependency direction

The encoder and theory modules use SAT literals. SAT uses the theory interface and artifact ledger without importing
session publication state. SAT imports the certificate sink without exposing SAT or theory semantics to the certifier.
SAT reports decisions, learned clauses, theory lemmas, and restarts to the engine core's search trace, which only
observes them.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                                        | Consumer    | Counterpart           | Contract                                                                                                                                                                                                                                                                                                               |
| ------------------------------------------- | ----------- | --------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `sat::bve::MAX_RESOLVENT_WIDTH`             | Engine core | axiom-smt-engine-core | Bounds generated resolvent width for planning and independent prefix validation.                                                                                                                                                                                                                                       |
| `sat::bve::Plan`                            | Engine core | axiom-smt-engine-core | Retains canonical original clauses, reduced clauses, original numbering, and solve-scoped elimination witnesses.                                                                                                                                                                                                       |
| `sat::bve::Elimination`                     | Engine core | axiom-smt-engine-core | Binds an unfrozen pivot and removed parent clauses to proposed resolvents and a reverse model step.                                                                                                                                                                                                                    |
| `sat::bve::plan_owned`                      | Engine core | axiom-smt-engine-core | Plans bounded elimination from owned exact clauses, which become the plan's canonical originals, and frozen identities under bound control without mutating solver state.                                                                                                                                              |
| `sat::bve::Plan::live_clauses`              | Engine core | axiom-smt-engine-core | Supplies reduced clauses in the original literal numbering for independent prefix checking and search.                                                                                                                                                                                                                 |
| `sat::bve::Plan::reconstruct`               | Engine core | axiom-smt-engine-core | Restores eliminated variable values in reverse step order within the original literal numbering.                                                                                                                                                                                                                       |
| `sat::bve::Plan::original_satisfied`        | Engine core | axiom-smt-engine-core | Checks reconstructed Boolean values against every canonical original clause.                                                                                                                                                                                                                                           |
| `sat::Solver::exclude_eliminated_variables` | Engine core | axiom-smt-engine-core | Excludes selected unfrozen pivots from fresh `NoTheory` decision queues after validating absence from active clauses and assumptions. Retains numbering and model slots; veto returns false, while stops and failed reservations retain `StopReason`. The caller forbids later clauses, assumptions, and solver reuse. |
| `sat::Solver::focus_reduced_search`         | Engine core | axiom-smt-engine-core | Starts focused/VMTF after successful pivot exclusion on a fresh `NoTheory` solver. Checked reduced terminals opt in; model proposals retain defaults.                                                                                                                                                                  |

| Seam                                                  | Consumer                                                                                                                            | Counterpart                                                                 | Contract                                                                                                                                                                                                                                                                                                                                   |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `sat::Solver`                                         | Engine core, `crates/axiom-smt/src/bin/axiom-sat.rs`, Worker                                                                        | axiom-smt-engine-core, unowned, axiom-smt-worker                            | `sat::Solver` solves clauses and assumptions with owned theory and specialized certificate storage selected before query-local artifact admission under § 3. `sat::Solver` preserves typed [Exact Choice](GLOSSARY.md#exact-choice)s outside Boolean learning under the admission and conflict contracts in I-7 and I-8.                   |
| `sat::certificate::ConsumptionSink`                   | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Selects error transport, validation, proof storage, and `begin_theory_event`/`end_theory_event` conflict hooks independently of failure type in `certify`, `proofs`, and test builds. In other builds it reads only the proof policy's clause identities and witness record check, which refuses every record unless the sink checks them. |
| `sat::certificate::ProofPolicy`                       | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Selects proof identity storage independently of certificate failure transport.                                                                                                                                                                                                                                                             |
| `sat::certificate::ProofPolicy::ProofClauses`         | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Names the selected clause identity storage.                                                                                                                                                                                                                                                                                                |
| `sat::certificate::ProofPolicy::ENABLED`              | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Reports whether the selected policy retains proof identities.                                                                                                                                                                                                                                                                              |
| `sat::certificate::NoLrat`                            | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Provides zero-sized proof identity storage for disabled, `Trusted`, and `Lemma` consumers.                                                                                                                                                                                                                                                 |
| `sat::certificate::ProofIds`                          | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Retains proof identities for `Full` consumers and ordered RUP production.                                                                                                                                                                                                                                                                  |
| `sat::certificate::RootNormalization`                 | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Carries one root-clause normalization event with its source artifact, source clause, output clause, outcome, and reason artifacts. Exact equality and hashing preserve every field and ordered literal and reason slice.                                                                                                                   |
| `sat::certificate::DeferredJoinSink`                  | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Selects [Antecedent List](GLOSSARY.md#antecedent-list) artifact joins and unplaced propagation for private solves in every build. A solver bound to this sink returns `Sat` or `Unsat` only after the ledger conclusion check accepts.                                                                                                     |
| `sat::Solver::new_with_certificate`                   | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Binds a fresh certificate sink, or reattaches a returned consumer with its proof identity storage, before encoding or search consumes clauses.                                                                                                                                                                                             |
| `sat::Solver::certificate`                            | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Shares the owning certificate sink between encoding and transient SAT consumers. The checking sink validates signed aliases and symmetry literal bindings.                                                                                                                                                                                 |
| `sat::Solver::into_checked_artifacts`                 | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the certificate sink with the checked ledger or its validation error.                                                                                                                                                                                                                                                              |
| `sat::Solver::park_check_remains`                     | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Moves an answered check's artifact registry, retained context, watch lists, binary lists, theory requests, and walk workspace into the IR arena's slot. A bit-vector capture has no IR arena; the solver keeps them until it is dropped.                                                                                                   |
| `sat::Solver::into_certificate_and_disposal`          | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Consumes the solver, retires live proof clauses, and returns its certificate sink with detached owned search storage for disposal. The `Full` policy returns its proof identity storage with the consumer for reattachment.                                                                                                                |
| `sat::certificate::RebuildCertificate`                | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Owns the certificate sink from `sat::Solver::into_certificate_and_disposal` with its proof identity storage.                                                                                                                                                                                                                               |
| `sat::certificate::RebuildCertificate::into_consumer` | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the certificate sink and discards the proof identity storage.                                                                                                                                                                                                                                                                      |
| `sat::SolveResult`                                    | Engine core, `crates/axiom-smt/src/bin/axiom-sat.rs`, Worker                                                                        | axiom-smt-engine-core, unowned, axiom-smt-worker                            | Distinguishes SAT, UNSAT, and search without a conclusive answer.                                                                                                                                                                                                                                                                          |
| `sat::SolveUnknown`                                   | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Distinguishes stopped search, incomplete theory checking, absent progress, artifact failure, and certificate failure. Certificate failure preserves rejection versus missing evidence without artifact quarantine; a rejected Exact Choice request counts as absent progress without artifact quarantine.                                  |
| `sat::SolverStats`                                    | Engine core, `crates/axiom-smt/src/session.rs`, `crates/axiom-smt/src/bin/axiom-sat.rs`                                             | axiom-smt-engine-core, unowned, unowned                                     | Reports SAT and theory search counters.                                                                                                                                                                                                                                                                                                    |
| `lit::LBool`                                          | Theory Hub, `crates/axiom-smt/src/bin/axiom-sat.rs`, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs`                      | axiom-smt-theory, unowned, unowned                                          | Represents a literal's true, false, or undefined value.                                                                                                                                                                                                                                                                                    |
| `lit::Lit`                                            | Engine core, Theory Hub, `crates/axiom-smt/src/bin/axiom-sat.rs`, Worker                                                            | axiom-smt-engine-core, axiom-smt-theory, unowned, axiom-smt-worker          | Names a signed Boolean variable in a clause.                                                                                                                                                                                                                                                                                               |
| `lit::Var`                                            | Engine core, Theory Hub, `crates/axiom-smt/src/bin/axiom-sat.rs`, Worker, `crates/axiom-smt/src/script_route/ufla/finite_domain.rs` | axiom-smt-engine-core, axiom-smt-theory, unowned, axiom-smt-worker, unowned | Names a dense Boolean variable.                                                                                                                                                                                                                                                                                                            |
| `sat::extension::ExtensionCtx`                        | Theory Hub                                                                                                                          | axiom-smt-theory                                                            | Exposes one callback’s Exact Choice queue, live choice stack, and checked choice-conflict channel without mutating the SAT trail.                                                                                                                                                                                                          |
| `sat::extension::ExtensionVar`                        | Theory Hub                                                                                                                          | axiom-smt-theory                                                            | Names one opted-in Real variable owned by one solver.                                                                                                                                                                                                                                                                                      |
| `sat::extension::AssignmentId`                        | Theory Hub                                                                                                                          | axiom-smt-theory                                                            | Names one Exact Choice; a handle from another solver, solve, or retracted slot fails validation.                                                                                                                                                                                                                                           |
| `sat::extension::AssignmentReason`                    | Theory Hub                                                                                                                          | axiom-smt-theory                                                            | Binds one Exact Choice to a registered reason key and its non-`Local` artifact metadata.                                                                                                                                                                                                                                                   |
| `sat::extension::ExtensionEntry`                      | Theory Hub                                                                                                                          | axiom-smt-theory                                                            | Carries one admitted Exact Choice’s variable, typed value, SAT level, and reason.                                                                                                                                                                                                                                                          |
| `sat::Solver::take_checked_artifacts`                 | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Moves fresh capture-bound metadata into its checked ledger and paired issuer-branded identity map.                                                                                                                                                                                                                                         |
| `sat::Solver::add_clause_with_artifact`               | Engine core, Worker                                                                                                                 | axiom-smt-engine-core, axiom-smt-worker                                     | Admits a clause under an admitted artifact, binding its proof clause identity and normalizing the root; reports whether the formula stays satisfiable.                                                                                                                                                                                     |
| `sat::Solver::admit_artifact`                         | Engine core, Worker                                                                                                                 | axiom-smt-engine-core, axiom-smt-worker                                     | Admits artifact metadata, checking guarded metadata under a retained context and quarantining the ledger on failure.                                                                                                                                                                                                                       |
| `sat::Solver::artifact_discipline`                    | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the pass discipline stored for an admitted artifact.                                                                                                                                                                                                                                                                               |
| `sat::Solver::artifact_metadata`                      | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the stored metadata for an admitted artifact.                                                                                                                                                                                                                                                                                      |
| `sat::Solver::assumption_artifact`                    | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the artifact of the clauses valid for the current check alone.                                                                                                                                                                                                                                                                     |
| `sat::Solver::freeze_var`                             | Engine core, Worker                                                                                                                 | axiom-smt-engine-core, axiom-smt-worker                                     | Protects a variable from elimination.                                                                                                                                                                                                                                                                                                      |
| `sat::Solver::keep_assumption_levels`                 | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Keeps the assumption levels across stable-mode restarts and mode switches; off unless set. Only the bit-vector core hint sets it.                                                                                                                                                                                                          |
| `sat::Solver::is_frozen`                              | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Reports whether a variable is protected from elimination.                                                                                                                                                                                                                                                                                  |
| `sat::Solver::reserve_artifacts`                      | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Reserves leaf capacity in the artifact registry.                                                                                                                                                                                                                                                                                           |
| `sat::Solver::set_artifact_context`                   | Engine core, Worker                                                                                                                 | axiom-smt-engine-core, axiom-smt-worker                                     | Binds the local and assumption artifact contexts the search uses.                                                                                                                                                                                                                                                                          |
| `sat::Solver::unknown_reason`                         | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Returns the latched reason behind a non-terminal solve.                                                                                                                                                                                                                                                                                    |
| `sat::Solver::validate_artifact_admission`            | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Validates artifact admission against the snapshot, quarantining the ledger on failure.                                                                                                                                                                                                                                                     |
| `sat::Solver::validate_artifacts`                     | Worker                                                                                                                              | axiom-smt-worker                                                            | Validates retained guards and registry support against the snapshot, and requires every unit artifact; failure quarantines the ledger.                                                                                                                                                                                                     |
| `sat::Solver::latch_encoding_error`                   | Engine core                                                                                                                         | axiom-smt-engine-core                                                       | Retains the first typed producer or root-consumption failure independently of proof-history policy. Certificate failures remain pending before assignment or later search.                                                                                                                                                                 |

## 3. Operational shape

### Pipeline

1. Exact Choice preparation registers opted-in Real variables and reason keys for non-`Local` artifacts, clears prior
   choices, and advances the solve epoch before search.
2. Bit-vector elimination planning produces bounded unfrozen-pivot proposals and solve-scoped model steps for fresh
   `QF_BV` terminal checks under bound control. Fresh terminal preparation removes checked eliminated pivots from
   decision queues while preserving their identities and model slots. Mode changes preserve exclusion; ordinary solver
   preparation retains its existing decision eligibility. Planning charges gate scans, pair visits and resolvent
   literals to input literals times maximum resolvent width. Local work exhaustion returns a complete pivot prefix
   without stopping the caller.
3. Fresh checked reduced Boolean search starts focused with VMTF; stable phases use EVSIDS. Other searches retain their
   existing mode policy. CDCL search authenticates projected issuers before ordered witness acceptance, preserving
   artifact identities while bracketing theory conflicts through terminal consumption.
4. Boolean propagation fixpoint permits callbacks to reserve frozen atoms, submit
   [Guarded Clause](GLOSSARY.md#guarded-clause)s and Exact Choices, and offer bounded branch hints before another
   decision.
5. Exact Choice admission validates pending choices above the assumption prefix with current levels, epochs, owners,
   generations, and live reasons before Boolean requests.
6. Exact Choice conflict consumption checks the transient certificate and live choice dependencies before backtracking
   below the choice without Boolean learning.
7. Exact Choice retraction removes choices above each backtrack target before theory level restoration, and every
   restart backtracks below the lowest live choice.
8. Final-check request application applies queued requests, with Exact Choice conflicts first, before interpreting the
   callback result.
9. Post-check stop poll selects stopped `Unknown` before Applied progress continuation or terminal callback acceptance,
   except when the certificate rejects the outcome.
10. Root conflict concludes UNSAT and marks permanent inconsistency only after the terminal certificate hook accepts the
    consumed clause.
11. [Candidate](GLOSSARY.md#candidate) acceptance accepts `Done` only at a request fixpoint, otherwise returns
    `Unknown`, and exports checked metadata through issuer-branded identities.
12. Exact Choice cleanup keeps choices after SAT and retracts them after every other search exit, including a panic.
13. Certificate abort clears analysis marks, restores root queues, and preserves typed certificate failures before
    cancellation or disposal independently of proof-history policy.

After assumptions and variable selection, phase selection tries an explicit queued hint and a forced phase. A nonzero
stable target retains precedence over model preferences. Otherwise, an enabled theory model preference precedes the
saved phase. Every chosen polarity enters through an ordinary decision.

## 4. Invariants

### I-1. The SAT core delivers theory assignments after Boolean propagation reaches a fixed point.

A theory callback before the Boolean queue settles can miss a consequence needed by the same search state.

Guard: test:theory_callback_runs_after_propagation_reaches_a_fixpoint. See: § 3 "CDCL search".

### I-2. Theory callbacks reserve frozen atoms and submit Guarded Clauses only at a Boolean propagation fixpoint under a live Validity Guard.

A clause that holds only under a current assumption is admitted for a later assumption set when its Validity Guard is
missing or stale.

Guard: test:theory_callback_runs_after_propagation_reaches_a_fixpoint,
test:root_callback_inserts_frozen_atom_and_clause. See: § 3 "Boolean propagation fixpoint".

### I-3. Theory, reconstruction, and assumption variables remain frozen during clause simplification.

If simplification deletes a required variable identity, theory delivery, reconstruction, or assumptions address retired
storage. The `NoTheory` bit-vector terminal is the one exception, under `Elimination::Run` or `Bounded` with
`edge_pivots`. There elimination may pivot on manifest projections other than root and atom literals. Refining callers
keep `edge_pivots` off. Every caller's read-back runs `Plan::reconstruct` with `Plan::original_satisfied`, the
terminal's original-clause check, model decoding and `timed_validate` in that order. Its route's own model certifier
then runs. A projection value that bypasses that chain decodes an unconstrained bit. Restored projections with changed
recipes, invalid literal ranges, lost freezing, or missing solve-scoped elimination steps change term meaning. Excluding a live variable permits an incomplete Boolean assignment.

Guard: test:frozen_variables_survive_root_satisfied_clause_removal,
test:theory_variable_remains_frozen_through_clause_simplification.
See: § 3 "Boolean propagation fixpoint".

### I-4. The SAT core applies theory hints after assumptions and through ordinary decisions.

A hint that bypasses an assumption changes the problem. A hint outside the decision path loses ordinary reason and
conflict handling.

Guard: test:guarded_rejection_honors_hints_then_publishes_a_later_model. See: § 3 "Boolean propagation fixpoint".

### I-5. The SAT core applies final-check requests and polls stop before accepting a terminal callback outcome.

A SAT core that accepts before applying queued work validates a stale candidate. A SAT core that misses the stop poll
publishes a logical status after cancellation.

Guard: test:stop_during_final_check_wins_without_candidate_and_recovers,
test:applied_request_takes_precedence_over_incomplete_candidate. See: § 3 "Final-check request application", § 3
"Post-check stop poll".

### I-6. The SAT core retracts Exact Choices on backjump, restart, solve entry, and every search exit except SAT.

An Exact Choice that survives its SAT level can turn a satisfiable branch into a false conflict. A scope replacement
that retains a prior choice changes a later answer. A restart that keeps a live choice blocks the theory from revising
that variable after the restart.

Guard: test:extension_backjump_add_clause_restart_and_solve_entry_retract,
test:extension_cleanup_retracts_on_stop_incomplete_unsat_and_internal_failure. See: § 3 "Exact Choice retraction", § 3
"Exact Choice cleanup".

### I-7. The SAT core admits Exact Choices only with live owned reasons outside Boolean learning.

A reused handle or incompatible scope binds a choice to another solve. A SAT core that learns a chosen value as a fact
produces false UNSAT.

Guard: test:extension_reason_rejects_malformed_stale_and_alien_before_learning,
test:extension_push_retains_exact_value_and_scope. See: § 3 "Exact Choice admission", § 3 "Exact Choice conflict
consumption".

### I-8. The SAT core consumes Exact Choice conflicts through one checked path outside Boolean clause learning.

A consumer that skips certificate, owner, epoch, generation, scope, or antecedent validation backtracks from unsupported
evidence. Boolean learning from an Exact Choice can reject a satisfiable later check. A rejected callback request that
reports artifact quarantine misclassifies incomplete search.

Guard: test:bounded_real_choice_conflict_backjumps_and_retracts,
test:rejected_choice_conflict_precedes_choice_backtracking. See: § 3 "Exact Choice conflict consumption", § 3 "Exact
Choice admission".

### I-9. The SAT core accepts transient certificates before consuming theory or SAT evidence.

Root assignment before acceptance consumes rejected evidence without proof history. A learned clause admitted before
acceptance stays in clause storage after its rejection.

Guard: test:rejected_learned_clause_never_enters_learning,
test:rejected_root_explanation_precedes_assignment_and_artifact_accumulation. See: § 3 "CDCL search".

### I-10. Proof Clause IDs never repeat while their certificate consumer survives storage replacement or compaction.

Reused identities bind proof hints to different clauses. A consumer that survives storage replacement or compaction then
accepts a hint that names another clause.

Guard: test:proof_ids_are_not_reused_when_rebuilding_with_same_certificate,
test:proof_ids_survive_reduction_locked_deletion_and_compaction. See: § 3 "CDCL search".

### I-11. The disabled proof policy adds neither storage nor instructions to Boolean search.

A default-path allocation or runtime dispatch imposes proof costs on unchecked search. A rebuild transport that enlarges
the disabled policy also charges unchecked search for dormant proof tracking.

Guard: test:disabled_lrat_policy_is_zero_cost, test:disabled_sinks_map_to_the_nolrat_policy. See: § 3 "CDCL search".

### I-12. The `Full` proof policy checks complete ordered RUP before normalized-clause replacement, elimination, learned-clause admission, root-unit derivation, and terminal UNSAT acceptance.

A normalized replacement, learned clause, or root-derived unit without complete ordered RUP hints admits unsupported
evidence. An elimination prefix that retires parent identities before RUP acceptance authenticates unsupported
resolvents. A terminal empty clause without exact ordered assumption occurrences can certify the wrong query.

Guard: test:first_uip_minimization_binary_long_and_theory_reasons_replay,
test:full_trace_faults_reject_before_learning_or_unsat. See: § 3 "CDCL search", § 3 "Root conflict".

### I-13. The `Lemma` policy checks theory evidence without retaining Proof Clause IDs or accepted SAT clause history.

A fallible `Lemma` consumer that retains proof identities pays for unused RUP tracing and clause history. A storage
policy selected from certificate failure transport imposes that cost even when the consumer trusts CDCL.

Guard: test:lemma_solver_retains_no_proof_clause_storage, test:lemma_evidence_uses_zero_cost_proof_policy. See: § 3
"CDCL search".

### I-16. The SAT core exports transient evidence with an authenticated issuer, accepted atom bindings, complete ordered witnesses, and no administrative premises.

Unauthenticated export, unaccepted atom bindings, missing witnesses, changed semantic order, or administrative premises
admit unsupported reasoning.

Guard: test:checked_euf_assumption_analysis_checks_original_witness,
test:checking_sink_missing_transient_payload_aborts_before_final_conflict. See: § 3 "CDCL search".

### I-17. The SAT core preserves a certificate failure's typed cause through cancellation and disposal without quarantining artifacts.

A cause that a stop or disposal erases reports a rejected certificate as missing evidence or as cancellation. A
certificate failure that quarantines the artifact ledger reports a checker veto as an artifact fault.

Guard: test:rejected_final_check_certificate_precedes_simultaneous_stop. See: § 3 "Certificate abort", § 3 "Post-check
stop poll".

### I-18. Every deletion of a proof-tracked clause retires its Proof Clause ID for the certificate consumer.

A deletion that the proof policy never records retains a retired premise in the checker. Later proof hints can then cite
a clause whose scope or source has expired.

Guard: test:proof_explanation_deletion_tracks_uncached_clause_lifetime,
test:proof_ids_survive_reduction_locked_deletion_and_compaction. See: § 3 "CDCL search".

### I-19. Root units and their explanation clauses hold live Proof Clause IDs from derivation until solver retirement.

A root explanation without a live identity cannot justify the unit that it derives. A root unit whose identity dies with
its source clause loses its proof lifetime while the unit stays assigned.

Guard: test:proof_root_explanation_clause_has_a_live_id_before_derived_unit,
test:proof_normalization_replaces_ids_and_root_units_outlive_sources. See: § 3 "CDCL search".

### I-24. Each binary places exactly one `Solver::propagate` instantiation at the fixed offset of `.text.hot.propagate`.

A second sink that selects the placed entry adds an instantiation outside the fixed offset. A primary sink that does not
select the entry leaves the primary search unplaced. Either change moves the loop's page and cache-line offset, which
changes its speed but no answer.

Guard: test:propagation_sits_alone_at_a_fixed_page_offset_in_every_binary. See: § 3 "CDCL search", § 2.

### Retired

- High-water: I-24.
- I-14 — retired; the component has no retained preparation.
- I-15 — retired; the component has no retained transactions.
- I-20 — retired; the component has no retained detachment or attachment.
- I-21 — retired; the component has no retained storage.
- I-22 — retired; the component has no retained transport.
- I-23 — retired; the component has no retained transport.

## 5. Decisions and alternatives

- **The SAT core owns one statically dispatched theory.** A shared decision trail lets theory propagation, conflicts,
  and backtracking participate in CDCL search. The `QF_UF` route uses a monomorphized `UfOnly` mode without a plugin
  collection or event loop. Rejected: trait objects, which add hot-path dispatch; duplicate plugin-local identity, which
  permits ownership drift; routing default checks through the separate proof search path, whose ownership and
  explanation costs follow a different contract. One owner for each identity on one trail keeps a single-theory query
  free of plugin-collection and event-loop costs on its hot path, and dispatch is specialized further if measured Hub
  dispatch cost crosses its bound.
- **The core applies callback requests after the callback returns.** This preserves Boolean propagation and first-UIP
  while permitting fresh atoms, Guarded Clauses, and bounded branch hints. Assumptions precede theory decisions. A phase
  hint applies only to the hinted variable's next SAT-selected branch. Candidate rejection requires a Guarded Clause
  that is false in the candidate. Rejected: direct callback mutation, persistent hint overrides, and rejection without a
  blocking clause. Deferring requests until the callback returns keeps the trail stable during Boolean propagation and
  first-UIP analysis: direct mutation could invalidate the active traversal, a persistent override would replace SAT
  branch policy, and a rejection without a blocking clause gives search no justified way to exclude the candidate.
- **`FinalCheck<R>` carries `Done`, `Progress`, or `Incomplete(R)`, while the session keeps one coarse incomplete
  reason.** Applied work resumes search before the callback result becomes terminal. The generic reason preserves
  theory-local detail inside composed theories without expanding the session API. Rejected: request emptiness or Boolean
  acceptance — neither represents reasoned incompleteness. Rejected: public plugin-reason variants — they couple the
  session API to engine internals.
- **SAT clauses and reasons carry artifact identities and complete physical selector guards; suspect ledgers quarantine
  the solver.** Metadata-bearing binary edges distinguish duplicate clauses without a literal-pair map. Immutable
  dependency records, pairs or Antecedent Lists, retain ancestry; exact support and deferred contexts materialize and
  memoize at answer validation or reconstruction. Guard or restoration failure requires replacement from live originals.
  Rejected: eager transitive source-support union during conflict analysis, which scales with accumulated assertions;
  blanket cache flush, which loses descendant identity; epoch-only scope validity, which discards live ancestor
  composition; weaker metadata without physical guards, which activates stale descendants. Physical selector guards
  deactivate every dependent clause before an incompatible check, and materializing exact support only at answer
  validation or reconstruction keeps conflict-analysis cost independent of accumulated assertions.
- **SAT owns Exact Choices in a typed side stack outside Boolean reasons.** Ordinary SAT levels govern retraction, and
  owned artifact metadata governs reason validity. Choice conflicts pass through one checked consumption entry before
  backtracking below the choice, without Boolean analysis or clause insertion. A default-off theory constant removes
  stack hooks from every production theory. Rejected: packing assignment handles into Boolean reasons, which exposes
  model choices to clause learning; independent model-only levels, which change assumption and first-UIP semantics;
  unconditional choice-derived clauses, which contaminate later checks. Model assignments thereby share the Boolean
  search lifetime without becoming Boolean reasons or learned clauses.
- **Transient theory consumers share one closed-payload gate with checker-owned event witnesses.** `check_theory`
  obtains current `Theory::certificate_payload` evidence before Boolean analysis, artifact accumulation, reason storage,
  callback application, or terminal conflict consumption. Original callback lemmas pass this gate before Boolean root
  normalization; reduced clauses follow checked original lemmas and admitted root facts. Their `CallbackLemma` hooks use
  `Lemma`-level `TrustedLearnedClause` contracts; stored admitted clauses retain the same trust path. Original theory
  reasons in assumption analysis require theory evidence; Boolean reasons retain their existing contract.
  `C::CHECK_TRANSIENT` removes payload requests and temporary clause allocations from disabled sinks. Disabled sinks
  exclude certificate failures and use inert lifetime hooks. The checker can hold the first accepted ordered witness
  within one `Lemma` theory event; no shipped check opens such an event. Later submissions reuse validation only with equal scope, canonical signed
  literal-node pairs, and every ordered step; mismatches run closure. Introductions, map changes, non-theory
  submissions, errors, stops, disposal, and event completion end reuse. Reuse ends before Boolean analysis; root
  terminal checking remains within the event. Test builds replay every reused submission through fresh closure and
  compare acceptance before admission. Default builds compile conflict consumption without event wrappers. Rejected:
  substituting prior evidence, which hides producer failures; position or hash reuse, which accepts unmatched evidence.
  Rejected: search-wide reuse, which extends authority beyond one event; per-site witness builders, which disagree on
  literal order or polarity. Rejected: checking after insertion, which admits rejected evidence; unconditional SAT facts
  as EUF premises, which discard Boolean dependencies. Argument:
  [Z3 combines theory justification, root normalization, and RUP](https://github.com/Z3Prover/z3/blob/master/src/sat/smt/euf_solver.cpp#L291),
  using
  [separate EUF and redundant-clause proof records](https://github.com/Z3Prover/z3/blob/master/src/sat/smt/euf_proof.cpp#L81).
- **A repeated theory clause takes one acceptance at the closed-payload gate.** A theory conflict is submitted once by
  its `RequestConflict` or `FalsePropagation` producer; `theory_conflict` submits it again only after selector guards
  are appended or deduplication removes a literal, each length compared on its own. An explanation's reordered second
  submission runs only after guards are appended. A skipped submission has the same literals, sorted with duplicates
  kept, at the same search point, and the same checker has just accepted them with a payload the producer built fresh.
  Skipping it is not substituting prior evidence: substitution accepts a new submission on an older one's strength and
  so hides a failing producer, while here no new submission exists, the consumed clause is the accepted one, the checker
  validates every submission it receives and reads no emission record, and a first rejection still precedes
  consumption (I-9). Test builds assert the literal equality at every skip. Rejected: widening the event gate, which still builds every payload and skips only closure,
  leaves analysis explanations outside events, and widens the one-event scope; checker-side index, memo, or
  search-wide reuse; one `apply_checked` for every build, which gains no CPU and adds event wrappers to default builds
  (I-11).
- **Proof identity storage uses the certificate sink's associated policy.** `certify`, `proofs`, and test builds select
  proof storage from evidence strength independently of failure transport. Feature-off builds use `NoLrat` for both
  disabled and checked `Lemma` consumers. `NoLrat` supplies zero-sized storage for disabled, `Trusted`, and `Lemma`
  consumers; `ProofIds` serves `Full` consumers. Side storage preserves default clause layouts. Rejected: failure-type
  selection, which charges `Lemma` for unused RUP history; runtime optional tracing, which changes default layout and
  dispatch.

- **Proof Clause IDs never repeat across storage changes or consumer reattachment.** `ProofClauseId` values remain
  monotonic across consumer reattachment, independently of storage, artifact, and stream identities. Mirrored binary
  edges share identities while edge positions distinguish occurrences. The `Full` policy assigns fresh identities before
  normalized replacement or derived root-unit admission. Root units retain identities after source deletion; accepted
  root explanations register before derived units and retain premise identities until retirement. Deletion retires
  identities; compaction changes storage associations; solver retirement records remaining deletions before consumer
  reattachment. Rejected: arena offsets, which compaction reuses; literal-pair identities, which collapse occurrences.
