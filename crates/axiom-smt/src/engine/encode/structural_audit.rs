//! Read-only audit of a captured `StructuralCapture` recipe graph, run beside the
//! mirrored recipe-table audit at retained preparation. It walks the committed records
//! in one ascending pass (no recursion, no visit state) and reports missing, invalid,
//! cyclic, and alien recipes as the existing `ReplayIncompatibility` reasons. A poll of
//! the check's control surfaces a stop as `RetainedPreparationError::Aborted`.
use super::structural_capture::{
    CaptureStorage, CapturedTerm, CapturedUfNode, CapturedUfStep, CapturedUfTerm,
    IntroductionRecipe, StructuralCapture,
};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashSet;
use crate::engine::ir::{IrArena, IrId};
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
#[cfg(any(test, feature = "certify", feature = "proofs"))]
use crate::engine::sat::certificate::RootNormalizationOutcome;
use crate::query::QuerySnapshot;

fn rejected(reason: ReplayIncompatibility) -> RetainedPreparationError {
    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
}

/// A record-index reference must be in range (`MissingRecipe`) and strictly earlier than
/// the record that holds it (`CyclicRecipe`): records commit in order and every reference
/// resolves to a previously committed record, so a forward or self reference is a cycle.
fn bound_rec(index: usize, holder: usize, len: usize) -> Result<(), RetainedPreparationError> {
    if index >= len {
        Err(rejected(ReplayIncompatibility::MissingRecipe))
    } else if index >= holder {
        Err(rejected(ReplayIncompatibility::CyclicRecipe))
    } else {
        Ok(())
    }
}

fn in_range(index: usize, len: usize) -> Result<(), RetainedPreparationError> {
    if index >= len {
        Err(rejected(ReplayIncompatibility::MissingRecipe))
    } else {
        Ok(())
    }
}

/// An original term must still be present in the checking snapshot's IR arena
/// (`AlienRecipe`); a derived term resolves to a strictly earlier record.
fn check_term(
    term: &CapturedTerm,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    match term {
        CapturedTerm::Original(id) => {
            arena
                .view(*id)
                .map_err(|_| rejected(ReplayIncompatibility::AlienRecipe))?;
            Ok(())
        }
        CapturedTerm::Derived(index) => {
            bound_rec(*index, holder, len)?;
            // A derived index names a `Term` record: the capture's `fresh` map is filled
            // only for `CertificateRule::FreshTerm`.
            if !matches!(&records[*index], IntroductionRecipe::Term { .. }) {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
            Ok(())
        }
    }
}

fn check_literal(
    literal: &super::structural_capture::CapturedLiteral,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    use super::structural_capture::CapturedAtom;
    if let CapturedAtom::Term(term) = &literal.atom {
        check_term(term, holder, len, arena, records)
    } else {
        Ok(())
    }
}

fn check_uf_term(
    term: &CapturedUfTerm,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    match term {
        CapturedUfTerm::Term(term) => check_term(term, holder, len, arena, records),
        CapturedUfTerm::Bool(_) => Ok(()),
    }
}

fn check_uf_node(
    node: &CapturedUfNode,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    match node {
        CapturedUfNode::Term(term) => check_term(term, holder, len, arena, records),
        CapturedUfNode::Bool(_) => Ok(()),
        CapturedUfNode::Equality([left, right]) => {
            check_uf_term(left, holder, len, arena, records)?;
            check_uf_term(right, holder, len, arena, records)
        }
    }
}

fn check_uf_step(
    step: &CapturedUfStep,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    match step {
        CapturedUfStep::Congruence { left, right, .. } => {
            check_uf_node(left, holder, len, arena, records)?;
            check_uf_node(right, holder, len, arena, records)
        }
        CapturedUfStep::EqualityTrue { node }
        | CapturedUfStep::EqualityFalse { node }
        | CapturedUfStep::EqualityArguments { node } => {
            check_uf_node(node, holder, len, arena, records)
        }
    }
}

/// The clauses a record kind emitted — recoverable from the record itself for every
/// clause-emitting kind, so no kind is excluded from the ordinal bound. `None` means the
/// record emits no clauses (Root, TermIte, Proxy, Definition, DefaultEncoding carry
/// `clauses`; ImpliedEquality, Orbit, Theory, TrustedLearned carry a single `clause`).
fn clause_count(recipe: &IntroductionRecipe) -> Option<usize> {
    match recipe {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => Some(clauses.len()),
        IntroductionRecipe::ImpliedEquality { .. }
        | IntroductionRecipe::Orbit(_)
        | IntroductionRecipe::Theory(_)
        | IntroductionRecipe::TrustedLearned { .. } => Some(1),
        _ => None,
    }
}

fn clause_ordinal(
    recipe: &IntroductionRecipe,
    ordinal: u32,
) -> Result<(), RetainedPreparationError> {
    match clause_count(recipe) {
        Some(count) if (ordinal as usize) < count => Ok(()),
        _ => Err(rejected(ReplayIncompatibility::InvalidRecipe)),
    }
}

/// `Final.premise` names a record that emitted exactly one clause, and it is empty.
fn final_premise(recipe: &IntroductionRecipe) -> Result<(), RetainedPreparationError> {
    if single_empty_clause(recipe) {
        Ok(())
    } else {
        Err(rejected(ReplayIncompatibility::InvalidRecipe))
    }
}

/// Whether a record emitted exactly one clause and that clause is empty.
fn single_empty_clause(recipe: &IntroductionRecipe) -> bool {
    match recipe {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            clauses.len() == 1 && clauses[0].is_empty()
        }
        IntroductionRecipe::ImpliedEquality { clause, .. } => clause.is_empty(),
        IntroductionRecipe::Orbit(orbit) => orbit.clause.is_empty(),
        IntroductionRecipe::Theory(theory) => theory.clause.is_empty(),
        IntroductionRecipe::TrustedLearned { clause, .. } => clause.is_empty(),
        _ => false,
    }
}

/// Only an `OriginalRoot` or a `Conjunct` record carries the formula the checker requires
/// as a premise.
fn premise_kind(recipe: &IntroductionRecipe) -> Result<(), RetainedPreparationError> {
    match recipe {
        IntroductionRecipe::OriginalRoot { .. } | IntroductionRecipe::Conjunct { .. } => Ok(()),
        _ => Err(rejected(ReplayIncompatibility::InvalidRecipe)),
    }
}

/// A scope reference must name a `Scope` record: the capture's `scopes` map is filled only
/// for `CertificateRule::GuardedScope`, so a scope index naming any other kind is invalid.
fn scope_kind(
    index: usize,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    if !matches!(&records[index], IntroductionRecipe::Scope { .. }) {
        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
    }
    Ok(())
}

/// Metadata is recorded only for the steps the producers submit through
/// `capture_metadata` — the scope, rewrite, definition, root, default-encoding, term-ite,
/// proxy, and implied-equality steps — so any other record kind carrying metadata is invalid.
fn metadata_kind(recipe: &IntroductionRecipe) -> bool {
    matches!(
        recipe,
        IntroductionRecipe::Scope { .. }
            | IntroductionRecipe::Definition { .. }
            | IntroductionRecipe::Root { .. }
            | IntroductionRecipe::Rewrite { .. }
            | IntroductionRecipe::DefaultEncoding { .. }
            | IntroductionRecipe::TermIte { .. }
            | IntroductionRecipe::Proxy { .. }
            | IntroductionRecipe::ImpliedEquality { .. }
    )
}

/// A link's record must name the accepted transient submission that produced it. Store-time
/// linking is on only under the non-RUP policy, where the only recorded submissions are the
/// `TheoryLemma` and `TrustedLearnedClause` steps — the RUP step prepares no record at all, so
/// a link can never name one — so only a `Theory` or a `TrustedLearned` record can be one.
fn link_kind(
    record: usize,
    records: &[IntroductionRecipe],
) -> Result<(), RetainedPreparationError> {
    if !matches!(
        &records[record],
        IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
    ) {
        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
    }
    Ok(())
}

/// Orbit `members` are at least two distinct original zero-arity terms.
fn orbit_members(
    members: &[CapturedTerm],
    arena: &IrArena,
) -> Result<(), RetainedPreparationError> {
    if members.len() < 2 {
        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
    }
    let mut seen: FxHashSet<IrId> = FxHashSet::default();
    for member in members {
        let CapturedTerm::Original(id) = member else {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        };
        if seen.contains(id) {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        if arena
            .view(*id)
            .map_err(|_| rejected(ReplayIncompatibility::AlienRecipe))?
            .arguments()
            .count()
            != 0
        {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        seen.insert(*id);
    }
    Ok(())
}

fn check_recipe(
    recipe: &IntroductionRecipe,
    holder: usize,
    len: usize,
    arena: &IrArena,
    records: &[IntroductionRecipe],
    blocks_opened: &mut usize,
) -> Result<(), RetainedPreparationError> {
    match recipe {
        IntroductionRecipe::Root { .. } => Ok(()),
        IntroductionRecipe::OriginalRoot { term, .. } => {
            check_term(term, holder, len, arena, records)
        }
        IntroductionRecipe::Rewrite {
            from,
            to,
            premises,
            scope,
            ..
        } => {
            if !premises.is_empty() {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
            bound_rec(*scope, holder, len)?;
            scope_kind(*scope, records)?;
            check_term(from, holder, len, arena, records)?;
            check_term(to, holder, len, arena, records)
        }
        IntroductionRecipe::Conjunct { premise, term, .. } => {
            bound_rec(*premise, holder, len)?;
            premise_kind(&records[*premise])?;
            check_term(term, holder, len, arena, records)
        }
        IntroductionRecipe::TermIte { term, scope, .. } => {
            bound_rec(*scope, holder, len)?;
            scope_kind(*scope, records)?;
            check_term(term, holder, len, arena, records)
        }
        IntroductionRecipe::Proxy { term, scope, .. } => {
            bound_rec(*scope, holder, len)?;
            scope_kind(*scope, records)?;
            check_term(term, holder, len, arena, records)
        }
        IntroductionRecipe::ImpliedEquality { scope, .. } => {
            bound_rec(*scope, holder, len)?;
            scope_kind(*scope, records)
        }
        IntroductionRecipe::Orbit(orbit) => {
            // Blocks are numbered densely at capture: a position-0 record opens block
            // `blocks_opened`; a later position names an already-opened block.
            if orbit.position == 0 {
                if orbit.block != *blocks_opened {
                    return Err(rejected(ReplayIncompatibility::InvalidRecipe));
                }
                *blocks_opened += 1;
            } else if orbit.block >= *blocks_opened {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            }
            bound_rec(orbit.range_premise, holder, len)?;
            premise_kind(&records[orbit.range_premise])?;
            for term in orbit
                .members
                .iter()
                .chain(orbit.transposition.iter())
                .chain(orbit.cycle.iter())
            {
                check_term(term, holder, len, arena, records)?;
            }
            check_term(&orbit.candidate, holder, len, arena, records)?;
            check_term(&orbit.fresh, holder, len, arena, records)?;
            orbit_members(&orbit.members, arena)?;
            for literal in &orbit.clause {
                check_literal(literal, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::Theory(theory) => {
            if let Some(scope) = theory.scope {
                bound_rec(scope, holder, len)?;
                scope_kind(scope, records)?;
            }
            if theory.literals.len() != theory.clause.len() {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
            for node in &theory.literals {
                check_uf_node(node, holder, len, arena, records)?;
            }
            for step in &theory.steps {
                check_uf_step(step, holder, len, arena, records)?;
            }
            for literal in &theory.clause {
                check_literal(literal, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::TrustedLearned { clause, scope } => {
            if let Some(scope) = scope {
                bound_rec(*scope, holder, len)?;
                scope_kind(*scope, records)?;
            }
            for literal in clause {
                check_literal(literal, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::Delete { clauses } => {
            for &(record, ordinal) in clauses {
                bound_rec(record, holder, len)?;
                clause_ordinal(&records[record], ordinal)?;
            }
            Ok(())
        }
        IntroductionRecipe::Final { premise, .. } => {
            bound_rec(*premise, holder, len)?;
            final_premise(&records[*premise])
        }
        IntroductionRecipe::Scope { assumptions, .. } => {
            for assumption in assumptions {
                check_term(&assumption.term, holder, len, arena, records)?;
                check_term(&assumption.atom, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::Definition {
            term,
            auxiliaries,
            scope,
            ..
        }
        | IntroductionRecipe::DefaultEncoding {
            term,
            auxiliaries,
            scope,
            ..
        } => {
            bound_rec(*scope, holder, len)?;
            scope_kind(*scope, records)?;
            check_term(term, holder, len, arena, records)?;
            for &(_, auxiliary) in auxiliaries {
                check_term(&auxiliary, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::Term { arguments, .. } => {
            for argument in arguments {
                check_term(argument, holder, len, arena, records)?;
            }
            Ok(())
        }
        IntroductionRecipe::Atom { term, .. } => check_term(term, holder, len, arena, records),
        IntroductionRecipe::EqualityAtom { left, right, .. } => {
            check_term(left, holder, len, arena, records)?;
            check_term(right, holder, len, arena, records)
        }
        IntroductionRecipe::Alias { term, .. } => check_term(term, holder, len, arena, records),
        IntroductionRecipe::EqualityAlias { left, right, .. } => {
            check_term(left, holder, len, arena, records)?;
            check_term(right, holder, len, arena, records)
        }
        IntroductionRecipe::ReflexiveEquality { left, right, .. } => {
            check_term(left, holder, len, arena, records)?;
            check_term(right, holder, len, arena, records)
        }
    }
}

pub(super) fn audit(
    capture: &StructuralCapture,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RetainedPreparationError> {
    #[cfg(test)]
    AUDIT_WALKS.with(|count| count.set(count.get() + 1));
    let poll = || {
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
    };

    let records = capture.introductions();
    let len = records.len();
    let arena = snapshot
        .ir_arena()
        .ok_or_else(|| rejected(ReplayIncompatibility::AlienRecipe))?
        .read()
        .unwrap();

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    let artifacts = capture.artifacts();
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    let artifact_ids: FxHashSet<crate::engine::artifact::ArtifactId> =
        artifacts.iter().map(|artifact| artifact.id).collect();
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    let owner = snapshot.owner();

    let mut blocks_opened = 0;
    for (holder, recipe) in records.iter().enumerate() {
        poll()?;
        check_recipe(recipe, holder, len, &arena, records, &mut blocks_opened)?;
    }

    for (&record, _) in capture.metadata().iter() {
        poll()?;
        in_range(record, len)?;
        if !metadata_kind(&records[record]) {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
    }

    // A recorded clause's artifact is owned in the capture: a clause is recorded only once
    // its artifact has been admitted, so a recorded clause missing its owned artifact is a
    // defect. The intrinsic local id is owned by definition: it has no registry entry and
    // the capture stores no owned copy for it.
    for clause in capture.clauses() {
        poll()?;
        in_range(clause.record, len)?;
        clause_ordinal(&records[clause.record], clause.ordinal)?;
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        if !clause.artifact.is_local() && !artifact_ids.contains(&clause.artifact) {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
    }

    // A pending submission outlives its check only when nothing stores or drops it before
    // the graph is presented for audit: a later store would then tie a new clause to this
    // check's evidence, so a non-empty pending list is an invalid recipe.
    if !capture.pending_links().is_empty() {
        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
    }

    // A stored transient link ties the stored clause to the accepted submission that
    // introduced it: the record is in range and of a transient-submission kind, and the
    // stored artifact is owned by the capture or the intrinsic local id, as for every
    // recorded clause.
    for link in capture.links() {
        poll()?;
        in_range(link.record, len)?;
        link_kind(link.record, records)?;
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        if !link.artifact.is_local() && !artifact_ids.contains(&link.artifact) {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
    }

    // The binding's session is the session that captured the graph; the snapshot's owner
    // is the checking session, so a differing session is an alien recipe.
    if let Some(binding) = capture.capture_binding() {
        if binding.session() != snapshot.owner() {
            return Err(rejected(ReplayIncompatibility::AlienRecipe));
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    for artifact in artifacts.iter() {
        poll()?;
        if !artifact.ancestry.same_owner(owner) {
            return Err(rejected(ReplayIncompatibility::AlienRecipe));
        }
        if let Some(defect) = artifact.ancestry.structure_defect() {
            let reason = match defect {
                crate::engine::artifact::AncestryDefect::Missing => {
                    ReplayIncompatibility::MissingRecipe
                }
                crate::engine::artifact::AncestryDefect::Cyclic => {
                    ReplayIncompatibility::CyclicRecipe
                }
                crate::engine::artifact::AncestryDefect::Duplicate => {
                    ReplayIncompatibility::InvalidRecipe
                }
            };
            return Err(rejected(reason));
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    for normalization in capture.normalizations().iter() {
        poll()?;
        if !normalization.source_artifact.is_local()
            && !artifact_ids.contains(&normalization.source_artifact)
        {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
        for &(_, id) in &normalization.reasons {
            if !id.is_local() && !artifact_ids.contains(&id) {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            }
        }
        if let RootNormalizationOutcome::Simplified(id) = normalization.outcome {
            if !id.is_local() && !artifact_ids.contains(&id) {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            }
        }
    }

    poll()?;
    Ok(())
}

#[cfg(test)]
thread_local! {
    pub(super) static AUDIT_WALKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
