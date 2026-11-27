---
type: architecture
component: axiom-smt-checked-recipes
lifecycle: implemented
shape: [pipeline]
summary: "The checked structural recipes capture owned `QF_UF` introduction, metadata, clause, and normalization evidence for retained checking and rebuild it into certificate steps and read-only plans."
owns:
  - crates/axiom-smt/src/engine/encode/structural_*.rs
  - crates/axiom-smt/src/engine/encode/replay*.rs
---

# Checked structural recipes — `crates/axiom-smt/src/engine/encode/structural_*.rs`

Architecture document: rationale settled before implementation is cited, not restated; a "<key> § N" reference resolves
against the matching cites key.

The checked structural recipes capture owned `QF_UF` introduction, metadata, clause, and normalization evidence for
retained checking and rebuild it into certificate steps and read-only plans.

```mermaid
flowchart LR
    CORE["src/engine"]:::neighbour -->|"CapturePolicy, CapturePolicy::RETAIN, CapturePolicy::Storage, CapturePolicy::Source, CapturePolicy::source, CapturePolicy::prepare, CaptureStorage, CaptureStorage::record, SubmissionDisposition, CaptureStorage::reject, CaptureStorage::failure, CaptureStorage::record_metadata, CaptureStorage::record_clause, CaptureStorage::clear_transient_pending, CaptureStorage::transient_clause_deleted, CaptureStorage::root_source_recorded, CaptureStorage::root_source_retired, CaptureStorage::promote_transient, CaptureStorage::store_transient_link, CaptureStorage::capture_artifact, CaptureStorage::record_normalization, CaptureStorage::record_local_context, CaptureStorage::seal, CaptureStorage::audit_structure, CaptureStorage::SHARES_LEMMAS, CaptureStorage::registered_atom, CaptureStorage::offer_theory_lemma, CaptureStorage::accept_theory_lemma, CaptureStorage::search, TransientLinkError, CaptureCarrier, CaptureCarrier::seal, CaptureCarrier::validate, replay_approval::ReplayApproval, replay_approval::ReplayReceipt, StructuralCapture, CaptureStorage::graph, StructuralCapture::capture_binding, ReplayPlan, ReplayPlan::from_survivors, replay_approval::recapture_records, replay_approval::recapture_approvals, CaptureCarrier::graph, ReplayPlan::build, replay_approval::restore_search_terms, replay_approval::current_literal, replay_approval::introduce_current_atom, replay_approval::take_direction_delta, replay_approval::capture_current_normalizations, CaptureStorage::mutation_epoch, CaptureStorage::record_storage_mutation, StructuralCapture::term, CaptureStorage::has_transient_store, CaptureStorage::record_search_terminal, CaptureStorage::search_terminal, StructuralCapture::arm_search_terminal, StructuralCapture::clear_search_terminal, StructuralCapture::accepted_steps_by_record, StructuralCapture::input_revision, CaptureRevision, CaptureRevision::same_state, replay_approval::ReplayApproval::record_encoding, replay_approval::ReplayApproval::pending_native_clause, replay_approval::ReplayApproval::finish_native_clause, replay_approval::ReplayApproval::formula_supported, replay_approval::ReplayApproval::proxy_supported, replay_approval::ReplayApproval::term_ite_supported"| C
    SAT["src/engine/sat"]:::neighbour -->|"CaptureCarrier, replay_approval::ReplayReceipt, StructuralCapture, ReplayPlan::obsolete_occurrences"| C
    subgraph this["src/engine/encode (structural and replay)"]
        C["Checked structural recipes"]:::component
    end
    C -->|"root normalization events, literals and variables, transient store forms, retained check identity, frozen census planning views, controlled ancestry membership, inspected selector projection, inspected raw evidence, frozen census capture callbacks"| SAT
    C -->|"artifact identities and metadata, controlled ancestry reading, clause sources, term identities, hash collections, retained tables, retained replay incompatibility reasons, artifact membership and locality, inspected local context, composed metadata, stored context guards"| CORE
    C -->|"certificate builder, theory payload, ordered contradiction witnesses, check binding"| A["src/certify"]:::neighbour
    C -->|"query snapshot, capture identity comparison, captured-original term lookup"| Q["src/query.rs"]:::neighbour
    classDef component fill:#cfe2f3,stroke:#2b6cb0,stroke-width:2px,color:#000;
    classDef neighbour fill:#eeeeee,stroke:#999999,color:#000;
    classDef external fill:#fff2cc,stroke:#d6b656,color:#000;
```

**Figure 1** — The figure shows the capture's one-hop neighbours: the engine core, the SAT core, and the certifier.

## 1. Boundary

### Owns

| Area                       | Files                                               | Responsibility                                                                                                                                                                                         |
| -------------------------- | --------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Checked structural recipes | `structural_capture.rs`                             | The capture stores owned `QF_UF` introduction, metadata, clause, [Transient Link](GLOSSARY.md#transient-link)s, and normalization evidence for retained checking.                                      |
| Capture transfer           | `structural_transfer.rs`                            | The [Capture Carrier](GLOSSARY.md#capture-carrier) carries the sealed capture between checks.                                                                                                          |
| Structural audit           | `structural_audit.rs`                               | The [Structural Audit](GLOSSARY.md#structural-audit) reads the capture's records and links in one ascending pass and rejects a forward, out-of-range, wrong-kind, unowned, foreign, or pending defect. |
| Owned replay construction  | `replay.rs`, `replay_plan.rs`, `replay_approval.rs` | The replay modules rebuild captured introductions into fresh certificate steps, plan their read-only reconstruction, and approve frozen occurrences through current-stream receipts.                   |

### Does not own

- **Encoder** — the encoder binds the checking sink and the capture policy. It belongs to `axiom-smt-engine-core`.
- **SAT core** — the SAT core supplies the `RootNormalization` and `TransientStore` types the capture records and links.
  The SAT core owns the store sites that invoke the link hook and issues the `RetainedCheckId`. It belongs to
  `axiom-smt-sat`.
- **Artifact registry** — the artifact registry supplies the controlled ancestry reader the capture uses. It belongs to
  `axiom-smt-engine-core`.
- **Certificate rules** — `crates/axiom-smt/src/certify/` defines the rule, payload, and binding types the capture copies. No
  architecture document covers the certifier; the reader looks in that directory.

### Dependency direction

The [Checked Structural Recipe](GLOSSARY.md#checked-structural-recipe) types live here because the engine core selects
capture storage by type. The capture's engine-core calls read artifact metadata and capture controlled ancestry through
a shared store bound to one registry identity. Every other engine-core dependency of the capture and the carrier is a
type.

## 2. Seams

Every symbol not listed is internal to this component.

| Seam                                                     | Consumer              | Counterpart                          | Contract                                                                                                                                                                                                                                                                           |
| -------------------------------------------------------- | --------------------- | ------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `CapturePolicy`                                          | Engine core           | axiom-smt-engine-core                | Binds the owner's capture source and storage at monomorphization.                                                                                                                                                                                                                  |
| `CapturePolicy::RETAIN`                                  | Engine core           | axiom-smt-engine-core                | True only for retained checking owners; every capture call gates on it.                                                                                                                                                                                                            |
| `CapturePolicy::Storage`                                 | Engine core           | axiom-smt-engine-core                | Names the owner's capture storage type.                                                                                                                                                                                                                                            |
| `CapturePolicy::Source`                                  | Engine core           | axiom-smt-engine-core                | Names the query view the owner's capture reads.                                                                                                                                                                                                                                    |
| `CapturePolicy::source`                                  | Engine core           | axiom-smt-engine-core                | Returns the owner's capture source from a live snapshot.                                                                                                                                                                                                                           |
| `CapturePolicy::prepare`                                 | Engine core           | axiom-smt-engine-core                | Builds the owned introduction recipe for a submitted rule before the checker's verdict, or `None` for `DefinitionalCnf`, `QfUfImpliedEquality`, and `Rup` rules. The step-deletion rule fails with `UnsupportedPolicy`.                                                            |
| `CaptureStorage`                                         | Engine core           | axiom-smt-engine-core                | Records owned introductions, metadata, clauses, artifacts, transient submissions and links, and normalization events; `()` stores nothing.                                                                                                                                         |
| `CaptureStorage::record`                                 | Engine core           | axiom-smt-engine-core                | Files accepted recipes as pending search evidence or indexed committed evidence under their step handles. Records the check binding once.                                                                                                                                          |
| `SubmissionDisposition`                                  | Engine core           | axiom-smt-engine-core                | Distinguishes committed introductions from search submissions carrying raw clause literals.                                                                                                                                                                                        |
| `CaptureStorage::reject`                                 | Engine core           | axiom-smt-engine-core                | Latches the first replay incompatibility reason.                                                                                                                                                                                                                                   |
| `CaptureStorage::failure`                                | Engine core           | axiom-smt-engine-core                | Reports the latched replay incompatibility reason.                                                                                                                                                                                                                                 |
| `CaptureStorage::record_metadata`                        | Engine core           | axiom-smt-engine-core                | Stores one accepted step's artifact metadata; a duplicate for one step fails.                                                                                                                                                                                                      |
| `CaptureStorage::record_clause`                          | Engine core           | axiom-smt-engine-core                | Stores one accepted clause's record link, ordinal, source, and artifact.                                                                                                                                                                                                           |
| `CaptureStorage::clear_transient_pending`                | Engine core           | axiom-smt-engine-core                | Releases unconsumed pending search evidence and preserves evidence held by live consumers.                                                                                                                                                                                         |
| `CaptureStorage::transient_clause_deleted`               | Engine core           | axiom-smt-engine-core                | Retires one matching physical store. Final consumer release drops unpromoted evidence and discovery links while indexed records remain stable.                                                                                                                                     |
| `CaptureStorage::root_source_recorded`                   | Engine core           | axiom-smt-engine-core                | Pins accepted producers for the original root source after native recording. Replacement preserves evidence while the root remains live.                                                                                                                                           |
| `CaptureStorage::root_source_retired`                    | Engine core           | axiom-smt-engine-core                | Releases the retired root's producer ownership after native removal.                                                                                                                                                                                                               |
| `CaptureStorage::promote_transient`                      | Engine core           | axiom-smt-engine-core                | Appends surviving search recipes in submission order before structural audit or sealing. Existing indexed records retain their positions.                                                                                                                                          |
| `CaptureStorage::store_transient_link`                   | Engine core           | axiom-smt-engine-core                | Links every raw-body match, preserving literal multiplicity, or fails when no submission matches. Preserves evidence for independent physical occurrences; binary mirrors share ownership.                                                                                         |
| `CaptureStorage::capture_artifact`                       | Engine core           | axiom-smt-engine-core                | Stores one registry artifact's owned metadata and ancestry once and stores nothing for the intrinsic local id; a stop during the read fails the capture.                                                                                                                           |
| `CaptureStorage::record_normalization`                   | Engine core           | axiom-smt-engine-core                | Stores one root-normalization event with its source, output, outcome, and reasons.                                                                                                                                                                                                 |
| `CaptureStorage::record_local_context`                   | Engine core           | axiom-smt-engine-core                | Records the check's local context id, the context under which the check's clauses are inserted.                                                                                                                                                                                    |
| `CaptureStorage::seal`                                   | Engine core           | axiom-smt-engine-core                | Moves the owned capture graph out of the storage; the empty storage moves nothing.                                                                                                                                                                                                 |
| `CaptureStorage::audit_structure`                        | Engine core           | axiom-smt-engine-core                | Reuses a successful audit while capture revisions, snapshot owner, and IR arena epoch remain unchanged; otherwise audits the graph. Defects retain their replay reasons. Stopped controls report the abort.                                                                        |
| `CaptureStorage::SHARES_LEMMAS`                          | Engine core           | axiom-smt-engine-core                | True only for a storage that shares theory lemmas; atom reports, lemma calls, and the search gate on it.                                                                                                                                                                           |
| `CaptureStorage::registered_atom`                        | Engine core           | axiom-smt-engine-core                | Receives each atom the encoder registers on a literal; the default storage ignores it.                                                                                                                                                                                             |
| `CaptureStorage::offer_theory_lemma`                     | Engine core           | axiom-smt-engine-core                | Receives a theory-lemma rule and its raw clause before submission; the default storage ignores them.                                                                                                                                                                               |
| `CaptureStorage::accept_theory_lemma`                    | Engine core           | axiom-smt-engine-core                | Signals checker acceptance of the offered rule; the default storage ignores it.                                                                                                                                                                                                    |
| `CaptureStorage::search`                                 | Engine core           | axiom-smt-engine-core                | Searches a check whose sink owns the storage, taking the peer's lemmas between two slices of the search; the default storage only searches.                                                                                                                                        |
| `TransientLinkError`                                     | Engine core           | axiom-smt-engine-core                | Distinguishes a stopped link read, an unreadable artifact ledger, and a stored body with no matching pending submission.                                                                                                                                                           |
| `CaptureCarrier`                                         | Engine core, SAT core | axiom-smt-engine-core, axiom-smt-sat | Carries the sealed capture graph, its check transaction stamp, and its sealed record counts between checks. The attachment sink's sealing method returns the carrier sealed for the detached owner.                                                                                |
| `CaptureCarrier::seal`                                   | Engine core           | axiom-smt-engine-core                | Seals the moved graph under the transaction the carrier is stored for, recording its counts.                                                                                                                                                                                       |
| `CaptureCarrier::validate`                               | Engine core           | axiom-smt-engine-core                | Rejects a latched failure, a foreign owner or incarnation, a stale ordinal or changed capture identity, or a graph that mismatches its sealed counts.                                                                                                                              |
| `replay_approval::ReplayReceipt`                         | Engine core, SAT core | axiom-smt-engine-core, axiom-smt-sat | Opaque authority for one clause newly accepted by the current checking stream. A token approves against it on exact projected signed-set equality while it is open.                                                                                                                |
| `replay_approval::ReplayApproval`                        | Engine core           | axiom-smt-engine-core                | Holds the checking certificate's current receipts, term bindings, and encoding effects; the replay stamp requires settlement. Every encoding clause requires native admission, frozen occurrence approval, or a revalidated normalization discharge for current physical coverage. |
| `replay_approval::ReplayApproval::record_encoding`       | Engine core           | axiom-smt-engine-core                | Records each accepted term effect and its exact clause handles in the current stream.                                                                                                                                                                                              |
| `replay_approval::ReplayApproval::pending_native_clause` | Engine core           | axiom-smt-engine-core                | Associates the next native admission with its accepted clause handle.                                                                                                                                                                                                              |
| `replay_approval::ReplayApproval::finish_native_clause`  | Engine core           | axiom-smt-engine-core                | Records successful native admission without treating acceptance alone as physical coverage.                                                                                                                                                                                        |
| `replay_approval::ReplayApproval::formula_supported`     | Engine core           | axiom-smt-engine-core                | Checks current coverage for the literal's required formula directions, including a covered proxy's defined source.                                                                                                                                                                 |
| `replay_approval::ReplayApproval::proxy_supported`       | Engine core           | axiom-smt-engine-core                | Requires current coverage of the exact source equivalence, or the same literal.                                                                                                                                                                                                    |
| `replay_approval::ReplayApproval::term_ite_supported`    | Engine core           | axiom-smt-engine-core                | Requires current coverage of every clause in the accepted branch definition.                                                                                                                                                                                                       |
| `StructuralCapture`                                      | Engine core, SAT core | axiom-smt-engine-core, axiom-smt-sat | Owns recipe evidence independently of sealing or retained authority.                                                                                                                                                                                                               |
| `CaptureStorage::graph`                                  | Engine core           | axiom-smt-engine-core                | Borrows the owned recipe graph without mutation; empty storage returns none.                                                                                                                                                                                                       |
| `StructuralCapture::capture_binding`                     | Engine core           | axiom-smt-engine-core                | Returns capture binding without authenticating prospective authority.                                                                                                                                                                                                              |
| `StructuralCapture::input_revision`                      | Engine core           | axiom-smt-engine-core                | Returns capture identity, mutable input revisions, and local context; exhaustion returns no stamp.                                                                                                                                                                                 |
| `CaptureRevision`                                        | Engine core           | axiom-smt-engine-core                | Records graph input identity and revisions without granting checking authority.                                                                                                                                                                                                    |
| `CaptureRevision::same_state`                            | Engine core           | axiom-smt-engine-core                | Compares capture identity, every input revision, and local context exactly.                                                                                                                                                                                                        |
| `ReplayPlan`                                             | Engine core           | axiom-smt-engine-core                | Owns needed-record selection and discovery without bindings, approvals, or completion authority.                                                                                                                                                                                   |
| `ReplayPlan::from_survivors`                             | Engine core           | axiom-smt-engine-core                | Computes needed records through shared resolution and dependency closure, rejecting named artifacts outside the supplied readable set.                                                                                                                                             |
| `replay_approval::recapture_records`                     | Engine core           | axiom-smt-engine-core                | Prepares and submits the dependency-complete needed records to the current checker, committing accepted bindings. Writes authenticated current capture records and returns the receipts without SAT insertion.                                                                     |
| `replay_approval::recapture_approvals`                   | Engine core           | axiom-smt-engine-core                | Approves frozen tokens on exact current signed-set equality, recaptures authenticated re-approved associations, and finishes every accepted receipt, including zero-approval receipts, without SAT insertion.                                                                      |
| `CaptureCarrier::graph`                                  | Engine core           | axiom-smt-engine-core                | Borrows the sealed first graph as reconstruction input; its labels grant no current checking authority.                                                                                                                                                                            |
| `ReplayPlan::obsolete_occurrences`                       | SAT core              | axiom-smt-sat                        | Selects exact physical occurrences whose committed semantic support has left the current snapshot; current bindings, retained reasons, ambiguous origins and unavailable prerequisites refuse without mutation.                                                                    |
| `ReplayPlan::build`                                      | Engine core           | axiom-smt-engine-core                | Builds the needed-record plan from the sealed carrier and frozen census under bound control, consuming no occurrence tokens.                                                                                                                                                       |
| `replay_approval::restore_search_terms`                  | Engine core           | axiom-smt-engine-core                | Restores physical SAT semantic slots from accepted replay bindings under the current checking stream.                                                                                                                                                                              |
| `replay_approval::current_literal`                       | Engine core           | axiom-smt-engine-core                | Resolves a physical literal from current accepted replay bindings under the checking stream.                                                                                                                                                                                       |
| `replay_approval::introduce_current_atom`                | Engine core           | axiom-smt-engine-core                | Introduces an atom through `SatAtom` acceptance and current-variable validation. Publishes its accepted term-to-literal binding for retained append lowering.                                                                                                                      |
| `replay_approval::take_direction_delta`                  | Engine core           | axiom-smt-engine-core                | Transfers newly accepted direction clauses with their authentic artifacts, once, to native append admission after retained replay settles.                                                                                                                                         |
| `replay_approval::capture_current_normalizations`        | Engine core           | axiom-smt-engine-core                | Rechecks native Boolean normalization outputs under current stored artifacts and signed bodies without SAT insertion.                                                                                                                                                              |
| `CaptureStorage::has_transient_store`                    | Engine core           | axiom-smt-engine-core                | Matches counted physical stores by their sorted body and artifact; reason aliases and root links do not create stores.                                                                                                                                                             |
| `CaptureStorage::record_search_terminal`                 | Engine core           | axiom-smt-engine-core                | Retains native search evidence only when its issuer and ordered assumptions equal the armed current check.                                                                                                                                                                         |
| `CaptureStorage::search_terminal`                        | Engine core           | axiom-smt-engine-core                | Exposes the authenticated native terminal until controlled export finishes.                                                                                                                                                                                                        |
| `StructuralCapture::arm_search_terminal`                 | Engine core           | axiom-smt-engine-core                | Arms one current issuer and ordered assumption list before search, clearing any previous terminal.                                                                                                                                                                                 |
| `StructuralCapture::clear_search_terminal`               | Engine core           | axiom-smt-engine-core                | Clears native search authority after export; readiness and completion remain separate.                                                                                                                                                                                             |
| `CaptureStorage::mutation_epoch`                         | Engine core           | axiom-smt-engine-core                | Reads the retained physical storage mutation epoch for the fenced current-readiness barrier.                                                                                                                                                                                       |
| `CaptureStorage::record_storage_mutation`                | Engine core           | axiom-smt-engine-core                | Advances the retained mutation epoch, rejects exhaustion without wrapping, and performs no work for fresh storage.                                                                                                                                                                 |
| `StructuralCapture::term`                                | Engine core           | axiom-smt-engine-core                | Resolves an original or committed fresh term into the owned capture reference for current producer validation.                                                                                                                                                                     |
| `StructuralCapture::accepted_steps_by_record`            | Engine core           | axiom-smt-engine-core                | Builds a transient inverse of accepted handles for one frozen replay or normalization pass.                                                                                                                                                                                        |

## 3. Operational shape

### Pipeline

1. Type-gated capture skips fresh owners and drives the structural capture for retained checking owners.
2. Introduction capture maps submitted rules to owned introductions before dense translation and files accepted recipes
   according to `SubmissionDisposition`.
3. Clause capture clears unconsumed pending evidence, then records the accepted raw clause's artifact and owned ancestry
   through the registry reader.
4. Transient submission pendency holds accepted search recipes for physical stores, original root sources, and retained
   record references until pending cleanup.
5. Transient store linking ties matching pending submissions to the stored artifact while preserving multiplicity and
   ignoring literal order; an unmatched store fails.
6. Normalization capture records the root normalization's source artifact, source clause, output clause, outcome, and
   reason artifacts.
7. Failure revocation publishes no recipe or pending record for a stopped, rejected, or foreign-source submission and
   revokes the retained owner.
8. Structural audit follows survivor promotion and validates the graph before the seal, reusing successful results while
   all audit inputs remain unchanged.
9. Capture Carrier sealing moves the captured graph under the detached check's transaction stamp when the retained owner
   detaches for the next check, dropping pending records.
10. Capture Carrier validation rejects the stored carrier when that check attaches its certificate and the carrier
    mismatches the attaching transaction.
11. Owned replay construction rebuilds captured introductions into fresh certificate steps from committed record
    bindings and current captured originals.
12. Read-only replay planning selects equivalent producers, preserves first `Root` ordinals, prefers the lowest
    Transient `Theory` record, and closes dependencies under bound control.
13. Fenced replay captures normalized outputs before compatibility planning or UNSAT publication, rechecks
    introductions, restores bindings, approves receipts, publishes accepted atom bindings, and expands append
    directions.
14. Compatibility planning shares replay resolution and dependency closure, then rejects needed named artifacts absent
    from the predicted post-purge readable set.
15. Fenced replay recapture binds the empty capture to the current builder before acceptance, then records the needed
    accepted evidence under the current builder's identifiers.

## 4. Invariants

### I-1. The retention type gates capture to retained checking owners; fresh owners store no source, storage, or recipe work.

A flag or field that reaches default builds adds capture cost to every fresh check. A field stored in the fresh owner's
certificate enlarges it, so every fresh check allocates capture state it never reads.

Guard: test:retained_capture_fresh_owner_ignores_real_retained_projection,
test:retained_capture_fresh_checked_owner_keeps_capture_empty. See: § 3 "Type-gated capture".

### I-2. Captured introductions copy owned physical evidence before dense translation and commit only after checker acceptance.

An introduction captured by reference to the mutable mirrors loses its owned terms on disposal. An ordered sign or
multiplicity folded during translation changes the recipe.

Guard: test:retained_capture_alias_and_shared_arguments_keep_order_sign_and_multiplicity,
test:retained_capture_rejected_atom_commits_no_structure. See: § 3 "Introduction capture".

### I-3. Owned capture records survive destruction of the construction indexes and the live encoder.

Records stored inside the construction indexes are lost when those indexes are destroyed. Replay that rereads destroyed
indexes rebuilds nothing for a check it must certify.

Guard: test:retained_capture_deleted_off_dag_prerequisites_remain_owned,
test:retained_capture_owned_introductions_rederive_after_index_and_mirrors_destroyed. See: § 3 "Introduction capture".

### I-4. A stopped, rejected, or foreign-source submission publishes no recipe; its recorded fault revokes the retained owner.

Structure committed for a stopped or rejected submission replays a certificate the checker never accepted. A sink that
omits the stop or rejection record lets a failed owner finish a check as success.

Guard: test:retained_capture_direct_stop_commits_no_structure_and_revokes_owner,
test:retained_capture_foreign_source_revokes_real_sink_without_committing. See: § 3 "Failure revocation".

### I-5. Normalization records own their source, reason, and simplified-result artifacts; each parent is owned once.

A normalization record that borrows its parent artifacts loses them when the source registry is pruned. A parent reached
twice that is owned twice corrupts the artifact count.

Guard: test:retained_capture_normalization_owns_actual_source_parents_and_result,
test:retained_capture_normalization_parent_reached_twice_is_owned_once. See: § 3 "Normalization capture".

### I-6. The sealed Capture Carrier validates against the attaching transaction; mismatched, truncated, or foreign carriers reject the attach.

A Capture Carrier attached for another owner, incarnation, or ordinal replays a capture sealed for a different check. A
graph truncated or tampered after sealing mismatches its sealed record counts. A latched failure sealed in the Capture
Carrier replays a rejected submission.

Guard: test:retained_transfer_rejects_foreign_carrier, test:retained_transfer_rejects_partial_carrier. See: § 3 "Capture
Carrier validation".

### I-7. Every non-RUP stored transient clause links to the accepted submission that introduced it, or the capture rejects.

A stored clause linked to a submission with a different body replays a certificate the checker never accepted. A stored
clause with no pending record replays a clause no accepted submission introduced. A pending record that survives its
check links a later check's store to foreign evidence.

Guard: test:store_with_no_matching_pending_record_is_a_missing_recipe_rejection, test:structural_link_lemma_long. See: §
3 "Transient submission pendency", § 3 "Transient store linking".

### I-8. The structural audit rejects a capture graph with a forward, out-of-range, wrong-kind, unowned, foreign, or pending defect.

A forward or wrong-kind reference replays a record the checker never admitted. An unowned artifact or another session's
graph replays a capture the checking session never built. The check certifies a capture no checker accepted.

Guard: test:damage_scope_pointed_at_non_scope_record_is_invalid, test:damage_binding_foreign_session_is_alien. See: § 3
"Structural audit".

### I-9. Replay construction and planning resolve every captured dependency only from committed records and current captured originals; missing dependencies refuse.

A replay that substitutes a record, reads a stale original, or omits a provider, truth definition, or orbit prerequisite
replays an unaccepted certificate. A forward or self dependency imports unaccepted evidence. A needed record naming an
absent registry artifact replays evidence the registry does not hold. A plan that approves before the seal admits
unapproved census evidence.

Guard: test:replay_missing_bindings_never_substitute_another_committed_record,
test:replay_plan_missing_named_registry_entry_is_a_read_only_refusal. See: § 3 "Owned replay construction", § 3
"Read-only replay planning".

### I-10. Read-only replay planning selects the lowest equivalent Theory origin in mixed Transient sets and refuses other ambiguous origins.

Equating unequal scopes, artifacts, target kinds, full canonical targets, projected bodies, or inconsistent repeated
links imports incompatible evidence. Equivalent `Theory` and `TrustedLearned` origins select the lowest `Theory` record;
trusted duplicates lend no authority. Trusted-only ambiguity, other origin kinds, and another tier's ambiguity refuse.
Link-order dependence or skipping the lowest `Theory` record substitutes producers.

Guard: test:replay_plan_equivalent_transient_link_origins_choose_lowest_record,
test:replay_plan_transient_mixed_origins_select_theory_in_every_order. See: § 3 "Read-only replay planning".

### I-11. A replay receipt approves a token only on exactly equal projected signed sets; current acceptance alone issues receipts.

A receipt issued from capture or a prior stream grants no authority. Subset, superset, or sign differences admit
unsupported evidence. Ordinary insertion keeps ordered exact equality.

Guard: test:replay_receipt_refuses_subset_superset_and_sign_difference,
test:replay_receipt_requires_current_stream_revision_and_unique_token. See: § 3 "Fenced replay approval".

### I-12. A finished replay receipt approves nothing more; the seal requires terminal disposition of every accepted replay clause.

A finished receipt that re-approves a token grants a second use to an exhausted receipt. A seal that omits a terminal
disposition admits unfinished accepted clauses.

Guard: test:replay_receipt_discharge_is_terminal_and_counted_once,
test:replay_receipt_seal_requires_exact_coverage_and_explicit_disposition. See: § 3 "Fenced replay approval".

### I-13. Compatibility planning preserves every surviving consumer and provider needed by the post-purge replay plan.

A planner that drops a survivor or provider predicts incomplete replay evidence. A planner that accepts a pruned named
artifact predicts unavailable support.

Guard: test:compatibility_preview_combined_seed_equals_real_purge,
test:compatibility_preview_needed_named_artifact_pruned_by_real_purge_is_missing. See: § 3 "Compatibility planning".

### I-14. Explicit replay recapture records only needed accepted evidence under the current builder's identifiers and

binding.

A prior handle, scope or binding imports authority from another checking stream. An unauthenticated normalization,
Transient Link or local context records unsupported evidence. A recapture that invents a `Local` target replaces the
physical artifact named by the frozen occurrence.

Guard: test:recapture_current_scope_and_receipt_handles_match_committed_records,
test:recapture_needed_tables_audit_current_labels_and_zero_sat_mutations. See: § 3 "Fenced replay recapture".

### I-15. Live physical stores, original root sources, and retained record references preserve their accepted producers and discovery links.

If capture releases a producer before its last consumer, later replay refuses surviving evidence. Conflated duplicate
stores release producers while a physical occurrence survives. An indexed transient recipe without its required
discovery link cannot serve the later census.

Guard: test:duplicate_long_recapture_delete_then_plan,
test:composed_root_source_link_survives_native_deletion_after_recapture. See: § 3 "Transient store linking", § 3 "Fenced
replay recapture".

## 5. Decisions and alternatives

- **The capture is type-selected, not a runtime flag.** The capture is selected by the `RETAIN` constant at
  monomorphization, so fresh and disabled owners carry no capture source, storage, or work. Rejected: a runtime capture
  flag, which reaches default builds, changes the checking certificate's type signature, and charges fresh owners
  capture cost.
- **The capture stores owned evidence, not permanent authority.** The capture stores the binding, metadata, clause, and
  ancestry as owned evidence for replay, not as permanent authority. Rejected: treating the owned metadata and ancestry
  as authority, which skips the scope-expiry, query-binding, and registry-namespace validation that checking still
  requires.
- **The replay constructor lives in the recipes component, not the engine core.** Replay construction resolves the
  capture's record references against committed bindings and current captured originals, so its rules bind the capture's
  evidence to the current stream; the engine core keeps the encoder's certificate transactions. Rejected: keeping replay
  in the engine core, whose invariant section sits at its cap and would have carried the replay rules inside the
  typed-atom invariant.
- **Lemma replay matches exact projected signed sets.** One newly accepted clause may approve multiple independently
  authenticated occurrences with exactly that semantic set. Raw order and multiplicity remain authoritative for ordinary
  insertion and ordered witnesses. Subset, superset, and sign differences refuse. Rejected: consuming acceptance per
  watch mirror; accepting subsets without checked root facts; silently dropping accepted emissions.

- **Consumer ownership controls search-recipe retention; indexed rows remain stable.** Live physical stores, original
  root sources, and explicit retained premises keep evidence for later replay. Rejected: physical stores as the only
  owners, which discard producers needed by surviving roots. Rejected: indexing every search submission and compacting
  rows, which changes references held by replay consumers.
