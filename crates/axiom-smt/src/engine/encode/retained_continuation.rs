use super::*;
use crate::certify::TransientCertificateFailure;
#[cfg(test)]
use crate::engine::hash::FxHashSet;
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::certificate::{AttachmentSink, ProofPolicy};
use crate::engine::sat::retained::{CheckedOccurrenceSource, InspectedRawEmission};
use crate::engine::sat::transport::{
    consumed_preparation, dispose_owned, CheckedExecutionError, MoveGuard, RetainedTransportError,
};

type Sink<'a, P> = CheckingCertificate<'a, P, super::super::retained::RetainedTables>;
type Owner<'a, P> = super::super::retained::RetainedEngine<Sink<'a, P>>;
type Failure = RetainedTransportError<TransientCertificateFailure>;
mod completion;
mod controlled_export;
pub(super) use completion::CompletionFailure;
mod atom_retirement;
mod current_readiness;
pub(in crate::engine) mod preview_handoff;
pub(super) use controlled_export::ExportFailure;
pub(super) use current_readiness::ReadinessFailure;
use current_readiness::{CurrentReplayReady, PlanMemo};

#[cfg(test)]
pub(super) fn plan_observations_for_test() -> (usize, usize, usize, usize) {
    current_readiness::plan_observations_for_test()
}

#[cfg(test)]
pub(super) fn reseal_for_test(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    activation: &[Lit],
    user_assumptions: &[Lit],
) -> Result<(), RepeatFailure> {
    CurrentReplayReady::seal(owner, snapshot, control, activation, user_assumptions).map(|_| ())
}

#[cfg(test)]
thread_local! {
    pub(super) static OBSERVE_NORMALIZATION_STORES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(super) static SEARCH_PRIORITY: std::cell::RefCell<Vec<TermRef>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(super) static SEARCH_PHASES: std::cell::RefCell<Vec<(TermRef, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub(super) enum ContinuationRefusal<'old, 'new, P: ProofPolicy> {
    Reusable {
        owner: Box<Owner<'old, P>>,
        sink: Box<Sink<'new, P>>,
        reason: ReplayIncompatibility,
    },
    Consumed(Failure),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SearchDeficit {
    TheoryCertificateNodes,
    SatTerms,
    EqualityLiterals,
    Scopes,
    Roots,
    AcceptedClauses,
    AcceptedClauseKeys,
    BooleanAtoms,
    Equalities,
    Truth,
    QueryDirections,
    Providers,
    Assumptions,
    ReadinessSeal,
    TerminalEvidence,
    ExportEvidence,
    CompletionEvidence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DeficitState {
    Absent,
    Incomplete,
}

pub(super) struct RetiredEngine<'a, P: ProofPolicy> {
    owner: Owner<'a, P>,
    activation: Vec<Lit>,
    deficits: Vec<(SearchDeficit, DeficitState)>,
    repeat_assertions: Vec<crate::session::AssertionId>,
    repeat_had_assumptions: bool,
    repeat_scope: std::sync::Arc<crate::query::ScopeIdentity>,
    symmetry_prepared: bool,
}

pub(super) struct DeferredEngine<'a> {
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
}

#[allow(dead_code, reason = "The checked retained owner is fenced.")]
pub(super) fn defer_checked_unsat<'a>(
    owner: Owner<'a, sat::certificate::NoLrat>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> Result<DeferredEngine<'a>, Failure> {
    let mut owner = MoveGuard::new(owner, control, |payload, control, cause| {
        payload.dispose_checked(control, cause)
    });
    let result = (|| {
        control.poll().map_err(|reason| {
            Failure::from(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                reason,
            )))
        })?;
        let sink = &owner.solver.certificate;
        sink.preflight_replay_policy().map_err(preparation)?;
        if !sink.builder.binding().matches_snapshot(snapshot)
            || !sink
                .control
                .is_some_and(|bound| std::ptr::eq(bound, control))
        {
            return Err(
                RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction).into(),
            );
        }
        if !sink
            .structural_capture
            .search_terminal()
            .is_some_and(|event| event.is_assumption_failure())
        {
            return Err(preparation(ReplayIncompatibility::InvalidRecipe));
        }
        replay_approval::capture_current_normalizations(&mut owner.solver, snapshot, control)?;
        let sink = &mut owner.solver.certificate;
        if !sink.final_conflict() {
            return Err(match (sink.symmetry_failure(), sink.stopped) {
                (Some(error), _) => Failure::Certificate(error),
                (_, Some(reason)) => {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into()
                }
                _ => Failure::Certificate(TransientCertificateFailure::MISSING_PAYLOAD),
            });
        }
        Ok(())
    })();
    owner.record(result)?;
    let owner = owner.take();
    let deficits = deficits(&owner);
    let symmetry_prepared = symmetry_prepared(&owner);
    Ok(DeferredEngine {
        retired: RetiredEngine {
            repeat_assertions: snapshot
                .assertions()
                .iter()
                .map(|assertion| assertion.id)
                .collect(),
            repeat_had_assumptions: !snapshot.assumptions().is_empty(),
            repeat_scope: snapshot.scope().clone(),
            owner,
            activation: Vec::new(),
            deficits,
            symmetry_prepared,
        },
    })
}

#[allow(dead_code, reason = "The checked retained owner is fenced.")]
impl<'old> DeferredEngine<'old> {
    pub(super) fn preview(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<(), Failure> {
        let mut sink =
            Sink::<sat::certificate::NoLrat>::with_level(snapshot, UnsatEvidenceLevel::Lemma);
        sink.control = Some(control);
        self.retired
            .owner
            .preview_compatibility(&sink, snapshot, control)?;
        if self.retired.repeat_scope.is_live() {
            return Err(
                RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction).into(),
            );
        }
        Ok(())
    }

    pub(super) fn complete_scope_change<'new>(
        self,
        snapshot: &'new QuerySnapshot,
        control: &'new CheckControl,
        stats: &mut EngineStats,
    ) -> Result<CompletedRepeat<'new>, PopFailure<'old, 'new>> {
        complete_scope_change(self.retired, snapshot, control, stats)
    }

    #[cfg(test)]
    pub(super) fn owner(&self) -> &Owner<'old, sat::certificate::NoLrat> {
        &self.retired.owner
    }

    #[cfg(test)]
    pub(super) fn symmetry_prepared(&self) -> bool {
        self.retired.symmetry_prepared
    }

    #[cfg(test)]
    pub(super) fn owner_mut(&mut self) -> &mut Owner<'old, sat::certificate::NoLrat> {
        &mut self.retired.owner
    }
}

fn preparation(reason: ReplayIncompatibility) -> Failure {
    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason)).into()
}

fn consuming(error: Failure) -> Failure {
    match error {
        Failure::Preparation(error) => Failure::Preparation(consumed_preparation(error, true)),
        error => error,
    }
}

fn execution(error: CheckedExecutionError<TransientCertificateFailure>) -> Failure {
    match error {
        CheckedExecutionError::Certificate(error) => Failure::Certificate(error),
        CheckedExecutionError::Artifact(error) => {
            RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into()
        }
        CheckedExecutionError::Stopped(reason) => {
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into()
        }
        CheckedExecutionError::IdentityCapacity => {
            RetainedPreparationError::Aborted(RetainedAbort::IdentityCapacity).into()
        }
        CheckedExecutionError::FailedOwner => {
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner).into()
        }
    }
}

fn dispose_sink<P: ProofPolicy>(
    mut sink: Sink<'_, P>,
    control: &CheckControl,
    cause: Option<Failure>,
) {
    sink.revoke_retained_authority();
    #[cfg(test)]
    {
        record_revocation(&sink, cause);
        if let Some(probe) = &mut sink.continuation_probe {
            probe.cause = cause.map(|error| format!("{error:?}"));
        }
    }
    sink.control = None;
    if control.poll().is_err() {
        sink.defer_owned_disposal(cause);
    }
    drop((sink, cause));
}

fn survivor_key(
    source: CheckedOccurrenceSource,
    emission: &InspectedRawEmission,
) -> (u8, u32, Vec<Lit>) {
    let kind = match source {
        CheckedOccurrenceSource::Unit { role, .. } => role,
        CheckedOccurrenceSource::Binary { .. } => 10,
        CheckedOccurrenceSource::Long { role, .. } => 20 + role,
        CheckedOccurrenceSource::Reason { .. } => 30,
    };
    (kind, emission.artifact().raw(), emission.raw().to_vec())
}

fn deficits<P: ProofPolicy>(owner: &Owner<'_, P>) -> Vec<(SearchDeficit, DeficitState)> {
    use DeficitState::{Absent, Incomplete};
    use SearchDeficit::*;
    let sink = &owner.solver.certificate;
    let state = |empty| if empty { Absent } else { Incomplete };
    vec![
        (TheoryCertificateNodes, Absent),
        (SatTerms, state(sink.sat_terms.iter().all(Option::is_none))),
        (EqualityLiterals, state(sink.equality_lits.is_empty())),
        (Scopes, state(sink.scopes.is_empty())),
        (Roots, state(sink.roots.is_empty())),
        (AcceptedClauses, state(sink.accepted_clauses.is_empty())),
        (
            AcceptedClauseKeys,
            state(sink.accepted_clause_keys.is_empty()),
        ),
        (
            BooleanAtoms,
            state(owner.bool_atoms.iter().all(|lit| *lit == NO_LIT)),
        ),
        (Equalities, state(owner.equalities.is_empty())),
        (Truth, Incomplete),
        (QueryDirections, state(owner.projections.is_empty())),
        (Providers, state(owner.recipes.is_empty())),
        (Assumptions, Absent),
        (ReadinessSeal, Absent),
        (TerminalEvidence, state(sink.terminal.is_none())),
        (ExportEvidence, Absent),
        (CompletionEvidence, Absent),
    ]
}

fn symmetry_prepared<P: ProofPolicy>(owner: &Owner<'_, P>) -> bool {
    owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .any(|recipe| matches!(recipe, structural_capture::IntroductionRecipe::Orbit(_)))
}

#[cfg(test)]
pub(super) fn symmetry_prepared_for_test<P: ProofPolicy>(owner: &Owner<'_, P>) -> bool {
    symmetry_prepared(owner)
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) fn continue_checked<'old, 'a, P: ProofPolicy>(
    owner: Owner<'old, P>,
    sink: Sink<'a, P>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> Result<RetiredEngine<'a, P>, ContinuationRefusal<'old, 'a, P>>
where
    P::ProofClauses: Send + 'static,
{
    let mut owner = MoveGuard::new(
        owner,
        control,
        dispose_owner::<P> as fn(Owner<'old, P>, &CheckControl, Option<Failure>),
    );
    let mut sink = MoveGuard::new(
        sink,
        control,
        dispose_sink::<P> as fn(Sink<'a, P>, &CheckControl, Option<Failure>),
    );
    let entry = control
        .poll()
        .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into());
    if let Err(error) = owner.record(entry) {
        let _ = sink.record::<()>(Err(error));
        return Err(ContinuationRefusal::Consumed(error));
    }
    if P::ENABLED {
        let error = preparation(ReplayIncompatibility::UnsupportedPolicy);
        let _ = owner.record::<()>(Err(error));
        let _ = sink.record::<()>(Err(error));
        return Err(ContinuationRefusal::Consumed(consuming(error)));
    }
    // Initial root simplification also needs an accepted producer for each stored output.
    // Capture it only while the original checking stream and controls are still current.
    let current = &owner.solver.certificate;
    if current.builder.binding().matches_snapshot(snapshot)
        && current
            .structural_capture
            .capture_binding()
            .is_some_and(|binding| binding.matches_snapshot(snapshot))
        && current.current_map.is_some()
        && current
            .control
            .is_some_and(|bound| std::ptr::eq(bound, control))
    {
        if let Err(error) =
            replay_approval::capture_current_normalizations(&mut owner.solver, snapshot, control)
        {
            let _ = owner.record::<()>(Err(error));
            let _ = sink.record::<()>(Err(error));
            return Err(ContinuationRefusal::Consumed(consuming(error)));
        }
    }
    let handoff = preview_handoff::PreviewHandoff::new(owner, sink, snapshot, control)?;
    let (repeat_assertions, repeat_had_assumptions) = handoff.repeat_context();
    let (detached, old, mut sink, evidence) = handoff.detach()?;
    #[cfg(test)]
    let mut evidence = evidence;
    let mut old = MoveGuard::new(old, control, dispose_sink);
    #[cfg(test)]
    OBSERVATION
        .with(|state| state.borrow_mut().issued = Some(detached.issued_transaction().clone()));
    let mut detached = MoveGuard::new(detached, control, |payload, control, cause| {
        payload.dispose_checked(control, cause)
    });
    let result = (|| {
        #[cfg(test)]
        if FAULT.with(|fault| *fault.borrow() == Some(Fault::DescriptorDifference)) {
            assert!(!evidence
                .seed
                .descriptor
                .matches_issued(detached.issued_transaction()));
        }
        if !evidence
            .seed
            .descriptor
            .matches_issued(detached.issued_transaction())
        {
            let error = preparation(ReplayIncompatibility::AlienRecipe);
            let _ = detached.record::<()>(Err(error));
            let _ = sink.record::<()>(Err(error));
            return Err(error);
        }
        #[cfg(test)]
        if hit_fault(Fault::AttachMismatch) {
            sink.control = None;
        }
        #[cfg(test)]
        if FAULT.with(|fault| *fault.borrow() == Some(Fault::WrongAttachControlStopped)) {
            sink.control = None;
            let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
        }
        let attached = detached
            .take()
            .attach_checked(sink.take(), snapshot, control)?;
        #[cfg(test)]
        let attached = {
            let mut attached = attached;
            if hit_fault(Fault::PurgeCensus) {
                attached.damage_purge_census_for_test();
            }
            attached
        };
        #[cfg(test)]
        let purged = if hit_fault(Fault::PurgeMismatch) {
            let other = CheckControl::new(&crate::query::CheckLimits::default());
            attached.purge_checked(snapshot, &other)?
        } else {
            attached.purge_checked(snapshot, control)?
        };
        #[cfg(not(test))]
        let purged = attached.purge_checked(snapshot, control)?;
        let mut purged = MoveGuard::new(purged, control, |payload, control, cause| {
            payload.dispose_checked(control, cause)
        });
        let carrier = purged
            .take_first_capture()
            .ok_or_else(|| preparation(ReplayIncompatibility::MissingRecipe))?;
        #[cfg(test)]
        let carrier = {
            let mut carrier = carrier;
            if let Some(probe) = CARRIER_PROBE.with(|probe| probe.borrow_mut().take()) {
                carrier.observe_disposal_for_test(probe);
            }
            carrier
        };
        let mut carrier = MoveGuard::new(carrier, control, dispose_owned);
        #[cfg(test)]
        let mut replay_term = None;
        #[cfg(test)]
        let mut replay_binding = None;
        let replay = (|| {
            let solver = purged.replay_solver();
            #[cfg(test)]
            if FAULT.with(|fault| *fault.borrow() == Some(Fault::RetirementStorage(2))) {
                solver.reorder_arena_roots_for_test();
            }
            #[cfg(test)]
            sat::observe::reset_replay_mutations_for_test();
            #[cfg(test)]
            let storage = solver.replay_storage_for_test();
            solver
                .bind_certificate_map(snapshot)
                .map_err(|error| match error {
                    sat::certificate::ConsumptionError::Artifact(error) => {
                        RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into()
                    }
                    sat::certificate::ConsumptionError::Certificate(error) => {
                        Failure::Certificate(error)
                    }
                    sat::certificate::ConsumptionError::Callback(_) => {
                        preparation(ReplayIncompatibility::InvalidRecipe)
                    }
                })?;
            solver.recapture_context(|sink, actual, registry| {
                sink.recapture_local_context(actual, actual, registry)?;
                Ok(())
            })?;
            let mut census = solver.checked_occurrences(snapshot).map_err(execution)?;
            let plan = replay_plan::ReplayPlan::build(&carrier, &census)?;
            let mut predicted: Vec<_> = evidence
                .seed
                .survivors
                .iter()
                .filter(|(_, _, admin)| !admin)
                .map(|(source, emission, _)| survivor_key(*source, emission))
                .collect();
            let mut actual: Vec<_> = census
                .planning_records()
                .filter(|(_, _, admin)| !admin)
                .map(|(source, emission, _)| survivor_key(source, emission))
                .collect();
            predicted.sort_unstable();
            actual.sort_unstable();
            #[cfg(test)]
            if hit_fault(Fault::PlanDifference) {
                actual.pop();
            }
            #[cfg(test)]
            if hit_fault(Fault::NeededDifference) {
                assert!(!evidence.records.is_empty());
                evidence.records.pop();
                assert_eq!(actual, predicted);
                assert_ne!(plan.records, evidence.records);
                OBSERVATION.with(|state| state.borrow_mut().needed_only_difference = true);
            }
            if plan.records != evidence.records || actual != predicted {
                return Err(preparation(ReplayIncompatibility::InvalidRecipe));
            }
            #[cfg(test)]
            {
                observe_plan(&census, &plan, carrier.graph());
                OBSERVATION.with(|state| {
                    let mut state = state.borrow_mut();
                    state.carrier_stamp = Some(carrier.stamp().clone());
                    state.carrier_binding = carrier.graph().capture_binding().cloned();
                    state.carrier_counts = Some(*carrier.counts());
                    state.raw = census
                        .planning_records()
                        .map(|(_, emission, administrative)| {
                            (emission.artifact(), emission.raw().to_vec(), administrative)
                        })
                        .collect();
                });
            }
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "records");
            #[cfg(test)]
            let replay_start = sat::observe::replay_mutations_for_test();
            let receipts = replay_approval::recapture_records(
                &mut census,
                carrier.graph(),
                &plan,
                snapshot,
                control,
            )?;
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "approvals");
            replay_approval::recapture_approvals(&mut census, carrier.graph(), &plan, &receipts)?;
            #[cfg(test)]
            OBSERVATION.with(|state| {
                let end = sat::observe::replay_mutations_for_test();
                state.borrow_mut().replay_only_mutations =
                    (end.0 - replay_start.0, end.1 - replay_start.1);
            });
            #[cfg(test)]
            if hit_fault(Fault::CaptureAudit) {
                let graph = &mut census.certificate().structural_capture;
                let recipe = graph
                    .introductions_mut_for_test()
                    .iter_mut()
                    .find(|recipe| {
                        matches!(recipe, structural_capture::IntroductionRecipe::Atom { .. })
                    })
                    .unwrap();
                if let structural_capture::IntroductionRecipe::Atom { term, .. } = recipe {
                    replay_term = Some(*term);
                    *term = structural_capture::CapturedTerm::Derived(usize::MAX);
                }
            }
            #[cfg(test)]
            if hit_fault(Fault::ReplayBinding) {
                let sink = census.certificate();
                replay_binding = Some(sink.builder.binding().clone());
                let stale = carrier.graph().capture_binding().unwrap().clone();
                assert_eq!(stale.session(), snapshot.owner());
                assert!(!stale.same_check(sink.builder.binding()));
                sink.structural_capture.set_capture_binding_for_test(stale);
            }
            census
                .certificate()
                .audit_structural_capture(snapshot, control)?;
            let sink = census.certificate();
            if !sink
                .structural_capture
                .capture_binding()
                .is_some_and(|binding| binding.same_check(sink.builder.binding()))
            {
                return Err(preparation(ReplayIncompatibility::AlienRecipe));
            }
            #[cfg(test)]
            OBSERVATION.with(|state| {
                state.borrow_mut().replay_mutations = sat::observe::replay_mutations_for_test()
            });
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "seal");
            let completion = census.seal_retirement().map_err(execution)?;
            #[cfg(test)]
            let completion = {
                let mut completion = completion;
                if hit_fault(Fault::RetirementRecord) {
                    completion.corrupt_record_for_test(2);
                }
                for field in 0..5 {
                    if hit_fault(Fault::RetirementStamp(field)) {
                        completion.damage_stamp_for_test(field);
                    }
                }
                for field in 0..4 {
                    if hit_fault(Fault::RetirementStorage(field)) {
                        solver.mutate_sealed_storage_for_test(field);
                    }
                }
                completion
            };
            #[cfg(test)]
            OBSERVATION.with(|state| {
                state.borrow_mut().storage_preserved = storage == solver.replay_storage_for_test()
            });
            Ok(completion)
        })();
        let completion = purged.record(carrier.record(replay))?;
        let final_result = (|| {
            #[cfg(test)]
            sat::observe::reset_replay_mutations_for_test();
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "retire");
            #[cfg(test)]
            if hit_fault(Fault::RetirementLatchedStop) {
                let solver = purged.replay_solver();
                solver.before_retirement_for_test(|solver| {
                    solver.invalidate_retained_owner_for_test();
                });
                solver.after_retirement_for_test(|solver| {
                    assert!(matches!(
                        solver.transport_health(solver.certificate.control.unwrap()),
                        Err(RetainedTransportError::Preparation(
                            RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                                crate::engine::artifact::ArtifactError::InvalidRetainedContext
                            ))
                        ))
                    ));
                    assert_eq!(solver.certificate.control.unwrap().poll(), Ok(()));
                    assert_eq!(solver.certificate.attachment_stop(), None);
                    solver.certificate.stopped = Some(crate::check_control::StopReason::Cancelled);
                    assert_eq!(
                        solver.certificate.attachment_stop(),
                        Some(crate::check_control::StopReason::Cancelled)
                    );
                });
            }
            let (owner, activation) = purged
                .take()
                .retire_checked(snapshot, control, completion)
                .map_err(execution)?;
            #[cfg(test)]
            OBSERVATION.with(|state| {
                state.borrow_mut().retirement_mutations = sat::observe::replay_mutations_for_test()
            });
            let mut owner = MoveGuard::new(owner, control, |payload, control, cause| {
                payload.dispose_checked(control, cause)
            });
            #[cfg(test)]
            if let Some(term) = replay_term {
                let recipe = owner
                    .solver
                    .certificate
                    .structural_capture
                    .introductions_mut_for_test()
                    .iter_mut()
                    .find(|recipe| {
                        matches!(recipe, structural_capture::IntroductionRecipe::Atom { .. })
                    })
                    .unwrap();
                if let structural_capture::IntroductionRecipe::Atom { term: damaged, .. } = recipe {
                    assert_eq!(
                        *damaged,
                        structural_capture::CapturedTerm::Derived(usize::MAX)
                    );
                    *damaged = term;
                }
            }
            #[cfg(test)]
            if let Some(binding) = replay_binding {
                owner
                    .solver
                    .certificate
                    .structural_capture
                    .set_capture_binding_for_test(binding);
            }
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "final context");
            #[cfg(test)]
            if hit_fault(Fault::FinalContextArtifact) {
                owner.solver.damage_final_context_for_test();
            }
            let final_capture =
                owner
                    .solver
                    .recapture_retired_context(control, |sink, actual, registry| {
                        sink.recapture_local_context(actual, actual, registry)?;
                        #[cfg(test)]
                        if hit_fault(Fault::FinalCaptureAudit) {
                            let recipe = sink
                                .structural_capture
                                .introductions_mut_for_test()
                                .iter_mut()
                                .find(|recipe| {
                                    matches!(
                                        recipe,
                                        structural_capture::IntroductionRecipe::Atom { .. }
                                    )
                                })
                                .unwrap();
                            if let structural_capture::IntroductionRecipe::Atom { term, .. } =
                                recipe
                            {
                                *term = structural_capture::CapturedTerm::Derived(usize::MAX);
                            }
                        }
                        #[cfg(test)]
                        if hit_fault(Fault::FinalBinding) {
                            let stale = carrier.graph().capture_binding().unwrap().clone();
                            assert_eq!(stale.session(), snapshot.owner());
                            assert!(!stale.same_check(sink.builder.binding()));
                            sink.structural_capture.set_capture_binding_for_test(stale);
                        }
                        sink.audit_structural_capture(snapshot, control)?;
                        if !sink
                            .structural_capture
                            .capture_binding()
                            .is_some_and(|binding| binding.same_check(sink.builder.binding()))
                        {
                            return Err(preparation(ReplayIncompatibility::AlienRecipe));
                        }
                        Ok(())
                    });
            #[cfg(test)]
            if FAULT.with(|fault| *fault.borrow() == Some(Fault::FinalContextArtifact)) {
                OBSERVATION.with(|state| {
                    state.borrow_mut().immediate_revocation =
                        Some(owner.solver.certificate.failed.get());
                });
            }
            owner.record(final_capture)?;
            #[cfg(test)]
            if FAULT.with(|fault| *fault.borrow() == Some(Fault::UnwindAtRetiredOwner)) {
                panic!("retired owner unwind probe");
            }
            let deficits = deficits(&owner);
            let symmetry_prepared = symmetry_prepared(&owner);
            Ok(RetiredEngine {
                owner: owner.take(),
                activation,
                deficits,
                repeat_assertions,
                repeat_had_assumptions,
                repeat_scope: snapshot.scope().clone(),
                symmetry_prepared,
            })
        })();
        let final_result = carrier.record(final_result)?;
        drop(carrier.take());
        Ok(final_result)
    })();
    match old.record(result) {
        Ok(result) => {
            let mut result = MoveGuard::new(result, control, |payload, control, cause| {
                payload.owner.dispose_checked(control, cause)
            });
            let mut old = old.take();
            old.revoke_retained_authority();
            old.select_retained_disposal(control.poll().is_err());
            drop(old);
            let polled = control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into()
            });
            if let Err(error) = result.record(polled) {
                return Err(ContinuationRefusal::Consumed(error));
            }
            Ok(result.take())
        }
        Err(error) => Err(ContinuationRefusal::Consumed(consuming(error))),
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engine) enum Fault {
    AttachMismatch,
    PurgeCensus,
    PurgeMismatch,
    DetachFailure,
    DetachRejected,
    RetirementLatchedStop,
    IssueCapacity,
    ResetStop,
    SealFailure,
    AtomPrepare,
    TranslationInverse,
    SparseIntroduction,
    WrongIntroductionSign,
    ArgumentAcceptance,
    SubmissionVeto,
    CaptureFailure,
    MetadataDuplicate,
    MetadataForeign,
    ApprovalDamage(usize),
    ApprovalSource,
    ApprovalRevision,
    ApprovalSign,
    CaptureAudit,
    RetirementRecord,
    RetirementStamp(usize),
    RetirementStorage(usize),
    RetirementTransition,
    RetirementConflict,
    RetirementMapRefresh,
    FinalContextArtifact,
    ApprovalCaptureFailure,
    PlanDifference,
    NeededDifference,
    DescriptorDifference,
    ReplayBinding,
    FinalCaptureAudit,
    FinalBinding,
    UnwindAtRetiredOwner,
    WrongAttachControlStopped,
    OmitProvider,
    LoseParentAfterAcceptance,
    RenewalStep,
    RenewalAdmission,
    OmitApproval(usize),
    OmitRole(usize),
    DuplicateApproval(usize),
    OmitZeroApprovalFinish,
    CurrentReady(usize, usize),
    CurrentOriginal,
    CurrentProvider(usize, bool),
    CurrentSemantic(usize, bool),
    CurrentUnboundTheory(usize),
    CurrentEquality(usize),
    AcrossSearch(usize),
    AppendAssumptions(usize, usize),
    AppendDeltaAdmission,
    NormalizationAdmission(u8),
    Export(u8),
    Terminal(u8),
    Completion(u8),
    InsertionTerminal(u8),
    AtomRetirement(u8),
}

#[cfg(test)]
#[derive(Default, Debug)]
pub(super) struct Observation {
    pub(super) issued: Option<sat::retained::RetainedCheckId>,
    pub(super) carrier_stamp: Option<sat::retained::RetainedCheckId>,
    pub(super) carrier_binding: Option<crate::certify::CheckBinding>,
    pub(super) carrier_counts: Option<structural_transfer::RecordCounts>,
    pub(super) raw: Vec<(ArtifactId, Vec<Lit>, bool)>,
    pub(super) phase: &'static str,
    pub(super) normalized_originals: Vec<(u32, ArtifactId, Vec<Lit>, usize)>,
    pub(super) stores_before_search: usize,
    pub(super) completion_sealed: bool,
    pub(super) readiness_copies: usize,
    pub(super) retired_atoms: Vec<Var>,
    pub(super) renewed_definitions: Vec<(IrId, u32, u64)>,
    pub(super) invalidated_projections: Vec<IrId>,
    pub(super) forced_retirement_conflict: Option<(Var, bool)>,
    pub(super) insertion_terminal: Option<InsertionTerminalObservation>,
    pub(super) search_stats: Option<sat::SolverStats>,
    pub(super) search_result: Option<&'static str>,
    pub(super) search_inactive_activation: Vec<Lit>,
    pub(super) compatibility_passes: usize,
    pub(super) roles: [usize; 4],
    pub(super) replay_only_mutations: (usize, usize),
    pub(super) replay_mutations: (usize, usize),
    pub(super) retirement_mutations: (usize, usize),
    pub(super) revoked_sinks: Vec<(bool, Option<Failure>)>,
    pub(super) disposing_owners: usize,
    pub(super) needed: Vec<usize>,
    pub(super) fault_hit: bool,
    pub(super) accepted_before_damage: u64,
    pub(super) omitted_receipt_approvals: Option<usize>,
    pub(super) omitted_role: Option<(usize, String, Vec<Lit>, bool)>,
    pub(super) omitted_mirror_peer: Option<usize>,
    pub(super) approved_ordinals: Vec<usize>,
    pub(super) immediate_revocation: Option<bool>,
    pub(super) accepted_approval_before_failure: usize,
    pub(super) storage_preserved: bool,
    pub(super) needed_only_difference: bool,
    pub(super) introduction_damage: Option<(
        Var,
        super::certificate_map::MapEntriesForTest,
        super::certificate_map::MapEntriesForTest,
        u32,
        u32,
    )>,
}

#[cfg(test)]
#[derive(Debug)]
pub(super) struct InsertionTerminalObservation {
    pub(super) issuer: sat::retained::RetainedCheckId,
    pub(super) source: ArtifactId,
    pub(super) raw: Vec<Lit>,
    pub(super) assumptions: Vec<Lit>,
}

#[cfg(test)]
std::thread_local! {
    pub(super) static OBSERVATION: std::cell::RefCell<Observation> = std::cell::RefCell::new(Observation::default());
    pub(super) static FAULT: std::cell::RefCell<Option<Fault>> = const { std::cell::RefCell::new(None) };
    pub(super) static CARRIER_PROBE: std::cell::RefCell<Option<crate::engine::retained::PayloadDropProbe>> = const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
pub(in crate::engine) fn observe_retirement_issuer_failure_for_test(latched: bool) {
    if FAULT.with(|fault| *fault.borrow() == Some(Fault::RetirementStamp(1))) {
        OBSERVATION.with(|state| state.borrow_mut().immediate_revocation = Some(latched));
    }
}

#[cfg(test)]
pub(in crate::engine) fn observe_retirement_conflict_for_test(query: Var, failed: bool) {
    OBSERVATION.with(|state| state.borrow_mut().forced_retirement_conflict = Some((query, failed)));
}

#[cfg(test)]
pub(in crate::engine) fn note_compatibility_retry_for_test() {
    OBSERVATION.with(|state| state.borrow_mut().compatibility_passes += 1);
}

#[cfg(test)]
pub(in crate::engine) fn hit_fault(expected: Fault) -> bool {
    if FAULT.with(|fault| *fault.borrow() == Some(expected))
        && OBSERVATION.with(|state| !state.borrow().fault_hit)
    {
        OBSERVATION.with(|state| state.borrow_mut().fault_hit = true);
        true
    } else {
        false
    }
}

#[cfg(test)]
fn record_revocation<P: ProofPolicy>(sink: &Sink<'_, P>, cause: Option<Failure>) {
    OBSERVATION.with(|state| {
        state
            .borrow_mut()
            .revoked_sinks
            .push((sink.failed.get(), cause))
    });
}
#[cfg(test)]
fn record_owner_revocation<P: ProofPolicy>(_owner: &Owner<'_, P>, _cause: Option<Failure>) {
    OBSERVATION.with(|state| state.borrow_mut().disposing_owners += 1);
}
#[cfg(test)]
fn observe_plan<P: ProofPolicy>(
    census: &sat::retained::CheckedOccurrenceSnapshot<'_, Sink<'_, P>>,
    plan: &replay_plan::ReplayPlan,
    _graph: &structural_capture::StructuralCapture,
) {
    OBSERVATION.with(|state| {
        let mut state = state.borrow_mut();
        state.needed = plan.records.clone();
        for (source, _, _) in census.planning_records() {
            state.roles[match source {
                CheckedOccurrenceSource::Unit { .. } => 0,
                CheckedOccurrenceSource::Binary { .. } => 1,
                CheckedOccurrenceSource::Long { .. } => 2,
                CheckedOccurrenceSource::Reason { .. } => 3,
            }] += 1;
        }
    });
}

#[cfg(test)]
impl<'a, P: ProofPolicy> RetiredEngine<'a, P> {
    pub(super) fn into_owner(self) -> Owner<'a, P> {
        self.owner
    }

    pub(super) fn owner(&self) -> &Owner<'a, P> {
        &self.owner
    }
    pub(super) fn owner_mut(&mut self) -> &mut Owner<'a, P> {
        &mut self.owner
    }
    pub(super) fn activation(&self) -> &[Lit] {
        &self.activation
    }
    pub(super) fn deficits(&self) -> &[(SearchDeficit, DeficitState)] {
        &self.deficits
    }

    pub(super) fn symmetry_prepared(&self) -> bool {
        self.symmetry_prepared
    }
}

#[allow(
    dead_code,
    reason = "The checked retained search is fenced and unsealed."
)]
#[derive(Debug)]
#[cfg_attr(test, derive(Eq, PartialEq))]
pub(super) enum RepeatFailure {
    ChangedQuery,
    UserAssumptions,
    Readiness(ReadinessFailure),
    Export(ExportFailure),
    Completion(CompletionFailure),
    UnsupportedRootTerminal,
    MissingBinding(SearchDeficit),
    Execution(Failure),
    Inconclusive(SolveUnknown<std::convert::Infallible, TransientCertificateFailure>),
}

fn publish_current_terminal(
    sink: &mut Sink<'_, sat::certificate::NoLrat>,
) -> Result<AcceptedStepId, RepeatFailure> {
    let empty = sink
        .builder
        .trusted_learned_clause(Box::new([]), ScopeId::FULL);
    let retain = true;
    #[cfg(test)]
    let retain = retain && !hit_fault(Fault::Terminal(5));
    let conflict =
        sink.submit_with_retention(empty, retain)
            .ok_or(RepeatFailure::MissingBinding(
                SearchDeficit::TerminalEvidence,
            ))?;
    #[cfg(test)]
    let conflict = if hit_fault(Fault::Terminal(6)) {
        sink.roots[0]
    } else {
        conflict
    };
    let final_step = sink.builder.step(CertificateRule::FinalConflict {
        premise: conflict,
        requested: sink.evidence_level,
    });
    if sink.submit(final_step).is_none() {
        return Err(RepeatFailure::Execution(Failure::Certificate(
            sink.symmetry_failure()
                .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
        )));
    }
    sink.terminal = Some(conflict);
    Ok(conflict)
}

fn repeat_stopped(reason: StopReason) -> RepeatFailure {
    RepeatFailure::Execution(
        RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into(),
    )
}

fn repeat_inspection(error: super::super::artifact::ArtifactInspectionError) -> RepeatFailure {
    match error {
        super::super::artifact::ArtifactInspectionError::Artifact(error) => {
            RepeatFailure::Execution(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into(),
            )
        }
        super::super::artifact::ArtifactInspectionError::Stopped(reason) => repeat_stopped(reason),
    }
}

pub(super) fn captured_original(
    snapshot: &QuerySnapshot,
    term: crate::term::Term,
) -> Result<structural_capture::CapturedTerm, RepeatFailure> {
    snapshot
        .ir_id(term)
        .map(structural_capture::CapturedTerm::Original)
        .ok_or(RepeatFailure::Readiness(ReadinessFailure::Originals))
}

fn bind_current_originals(
    sink: &mut Sink<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    introductions: &current_readiness::IntroductionIndex,
) -> Result<(), RepeatFailure> {
    for assertion in snapshot.assertions() {
        let occurrence = InputOccurrence::Assertion(assertion.id);
        let term = captured_original(snapshot, assertion.term)?;
        if !introductions.has_original(occurrence, term) {
            let step = sink.builder.step(CertificateRule::OriginalRoot {
                occurrence,
                term: TermRef::Original(assertion.term),
            });
            let handle = sink.submit(step).ok_or_else(|| {
                RepeatFailure::Execution(Failure::Certificate(
                    sink.symmetry_failure()
                        .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
                ))
            })?;
            sink.roots.push(handle);
        }
    }
    Ok(())
}

#[allow(
    dead_code,
    reason = "The checked retained search is fenced and unsealed."
)]
pub(super) enum UnsealedAnswer {
    Sat(Box<EngineCandidate>),
    Unsat,
}

#[allow(
    dead_code,
    reason = "The checked retained search is fenced and unsealed."
)]
pub(super) struct UnsealedRepeat<'a> {
    pub(super) answer: UnsealedAnswer,
    pub(super) retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    pub(super) export: controlled_export::ControlledExport,
    finished: Option<completion::Finished>,
}

// Completion remains a private owning entry until session activation is separately authorized.
#[allow(dead_code, reason = "The checked completion is fenced.")]
pub(super) struct CompletedRepeat<'a> {
    pub(super) answer: EngineAnswer<TransientCertificateFailure>,
    pub(super) retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    pub(super) export: controlled_export::ControlledExport,
}

#[allow(dead_code, reason = "The checked completion is fenced.")]
pub(super) fn complete_repeat<'a>(
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> Result<CompletedRepeat<'a>, RepeatFailure> {
    search_current(retired, snapshot, control, stats, false, true)
        .and_then(|result| completed(result, control))
}

#[allow(dead_code, reason = "The checked completion is fenced.")]
pub(super) fn complete_append<'a>(
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> Result<CompletedRepeat<'a>, RepeatFailure> {
    search_current(retired, snapshot, control, stats, true, true)
        .and_then(|result| completed(result, control))
}

fn completed<'a>(
    result: UnsealedRepeat<'a>,
    control: &CheckControl,
) -> Result<CompletedRepeat<'a>, RepeatFailure> {
    let mut result = MoveGuard::new(result, control, |payload, control, cause| {
        payload.retired.owner.dispose_checked(control, cause)
    });
    if result.finished.is_none() {
        let _ = result.record::<()>(Err(preparation(ReplayIncompatibility::InvalidRecipe)));
        return Err(RepeatFailure::Completion(CompletionFailure::MissingSeal));
    }
    let result = result.take();
    let UnsealedRepeat {
        answer,
        retired,
        mut export,
        finished,
    } = result;
    // Only the attached finish operation constructs this affine witness.
    let _finished = finished;
    let answer = match answer {
        UnsealedAnswer::Sat(candidate) => EngineAnswer::Sat(*candidate),
        UnsealedAnswer::Unsat => {
            EngineAnswer::Unsat(export.unsat_ledger.take().expect("finished UNSAT export"))
        }
    };
    Ok(CompletedRepeat {
        answer,
        retired,
        export,
    })
}

#[allow(dead_code, reason = "The checked completion is fenced.")]
pub(super) fn complete_pop<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
) -> Result<CompletedRepeat<'new>, PopFailure<'old, 'new>> {
    pop_current(retired, snapshot, control, stats, true)
        .and_then(|result| completed(result, control).map_err(PopFailure::Search))
}

struct SearchView<'e, 'a>(&'e mut Owner<'a, sat::certificate::NoLrat>);

impl<'a> std::ops::Deref for SearchView<'_, 'a> {
    type Target = Owner<'a, sat::certificate::NoLrat>;
    fn deref(&self) -> &Self::Target {
        self.0
    }
}
impl std::ops::DerefMut for SearchView<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
    }
}
impl<'e, 'a> EngineOwner<Sink<'a, sat::certificate::NoLrat>> for SearchView<'e, 'a> {
    const RETAIN: bool = false;
    type EqualityTerm = IrId;
    type RecipeCursor<'cursor> = [usize; 0];
    type Retention = super::super::retained::RetainedTables;
    fn equality_term(dag: &Dag, id: u32) -> IrId {
        dag.ir_id(id)
    }
}

fn append_artifacts(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    dag: &Dag,
    local: ArtifactId,
) -> Result<(ArtifactId, Vec<ArtifactId>), RepeatFailure> {
    let metadata = ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::SingleQuery(dag.single_query_key()),
    )
    .map_err(|error| repeat_inspection(error.into()))?;
    let assumptions = <Sink<'_, sat::certificate::NoLrat> as CertificateEmission>::admit_metadata(
        &mut owner.solver,
        snapshot,
        metadata,
    )
    .map_err(|error| repeat_inspection(error.into()))?;
    let mut assertions = Vec::new();
    for (index, assertion) in snapshot.assertions().iter().enumerate() {
        let scope = ScopeToken::for_assertion(snapshot, assertion.id)
            .map_err(|error| repeat_inspection(error.into()))?;
        let metadata = ArtifactMeta::new(
            PassDiscipline::Scoped,
            dag.assertion_provenance(index).clone(),
            ValidityContext::Scoped(scope),
        )
        .map_err(|error| repeat_inspection(error.into()))?;
        assertions.push(
            <Sink<'_, sat::certificate::NoLrat> as CertificateEmission>::admit_metadata(
                &mut owner.solver,
                snapshot,
                metadata,
            )
            .map_err(|error| repeat_inspection(error.into()))?,
        );
    }
    owner
        .solver
        .set_artifact_context(local, assumptions)
        .map_err(|error| repeat_inspection(error.into()))?;
    Ok((assumptions, assertions))
}

fn append_encoding_error(
    sink: &Sink<'_, sat::certificate::NoLrat>,
    error: EncodeAbort,
) -> RepeatFailure {
    match error {
        EncodeAbort::Stopped(reason) => repeat_stopped(reason),
        EncodeAbort::BooleanBinding => RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms),
        EncodeAbort::Certificate => sink.stopped.map(repeat_stopped).unwrap_or_else(|| {
            RepeatFailure::Execution(Failure::Certificate(
                sink.symmetry_failure()
                    .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
            ))
        }),
        _ => RepeatFailure::MissingBinding(SearchDeficit::Providers),
    }
}

fn admit_current_directions<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
) -> Result<(), RepeatFailure> {
    let directions = encoder.solver.certificate.take_direction_delta();
    for (body, artifact) in directions {
        #[cfg(test)]
        let body = {
            let mut body = body;
            if hit_fault(Fault::AppendDeltaAdmission) {
                assert!(!body.is_empty());
                body[0] = !body[0];
            }
            body
        };
        encoder.add_clause_slice(&body, ClauseSource::BooleanDefinition, artifact);
        if encoder.solver.certificate.failed() {
            return Err(append_encoding_error(
                &encoder.solver.certificate,
                EncodeAbort::Certificate,
            ));
        }
    }
    Ok(())
}

fn begin_append<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
) -> Result<(), RepeatFailure> {
    encoder.compute_assumption_dependencies();
    if !encoder.emit_certificate_inputs() {
        return Err(append_encoding_error(
            &encoder.solver.certificate,
            EncodeAbort::Certificate,
        ));
    }
    Ok(())
}

/// Encodes one term of the appended query unless a held node or a current literal answers it.
fn encode_append_term<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
    id: u32,
) -> Result<(), RepeatFailure> {
    if !encoder.dag.boolean(id) {
        if encoder.node_cell(id) == NO_NODE {
            let term = encoder
                .encode_term(id)
                .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
            encoder.set_node(id, term);
        }
    } else if encoder.polarity[id as usize] != 0
        && !encoder.dag.flattened(id)
        && encoder.lits[id as usize] == NO_LIT
    {
        encoder.lits[id as usize] = encoder
            .encode_formula(id)
            .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
    }
    if encoder.solver.certificate.failed() {
        return Err(append_encoding_error(
            &encoder.solver.certificate,
            EncodeAbort::Certificate,
        ));
    }
    Ok(())
}

/// Whether the current stream supports the link from a Boolean argument to the node the Hub holds
/// for it: the constant's own node, or an atom registered at that node, accepted in the stream
/// and equivalent there to the argument's literal.
fn boolean_argument_supported<'d, 'e, 'a>(
    encoder: &Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
    id: u32,
    enode: NodeId,
) -> bool {
    let source = encoder.lits[id as usize];
    if source == encoder.true_lit {
        enode == encoder.solver.theory().true_node()
    } else if source == !encoder.true_lit {
        enode == encoder.solver.theory().false_node()
    } else {
        let (atom, _) = encoder.projection.boolean_atom(encoder.dag.ir_id(id));
        encoder
            .solver
            .theory()
            .atom_lit(atom)
            .is_some_and(|literal| {
                encoder.solver.theory().boolean_node(literal) == Some(enode)
                    && encoder
                        .solver
                        .certificate
                        .current_map
                        .as_ref()
                        .is_some_and(|map| {
                            encoder
                                .solver
                                .certificate
                                .replay_stream
                                .as_ref()
                                .is_some_and(|stream| {
                                    map.accepted_variable(literal.var(), stream).is_ok()
                                })
                        })
                    && encoder.solver.certificate.replay_approval.proxy_supported(
                        TermRef::Original(encoder.dag.node(id).term),
                        literal,
                        source,
                    )
            })
    }
}

/// Gives a held term the definition the current stream does not support, through the ordinary
/// encoder and on the node the Hub holds: the proxy atom of a Boolean argument, or the two clauses
/// of a term-level ite. Emits nothing where the encoder would bind the term to another node or
/// atom; the caller asks for support again either way.
fn renew_held_definition<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
    id: u32,
    enode: NodeId,
    append: bool,
) -> Result<(), RepeatFailure> {
    let dag = encoder.dag;
    let truth = encoder.true_lit;
    let theory = encoder.solver.theory();
    // The repeat path runs no encoder.
    let renewable = append
        && if dag.boolean(id) {
            let source = encoder.lits[id as usize];
            let (atom, _) = encoder.projection.boolean_atom(dag.ir_id(id));
            let bound = theory.boolean_node(source);
            // The encoder registers the argument's own literal when that literal is already an
            // atom of the node or is free to become one, and a new variable otherwise.
            let own = bound.is_some()
                || !source.is_negated() && !encoder.engine.theory_atom[source.var().index()];
            source.var() != truth.var()
                && bound.is_none_or(|bound| bound == enode)
                && theory
                    .atom_lit(atom)
                    .is_none_or(|held| own && held == source)
        } else {
            let args = dag.args(id);
            let condition = encoder.lits[args[0] as usize];
            condition != NO_LIT
                && condition.var() != truth.var()
                && encoder.node_cell(args[1]) != encoder.node_cell(args[2])
        };
    if !renewable {
        return Ok(());
    }
    #[cfg(test)]
    let before = (
        encoder.solver.certificate.checker.emitted_step_count(),
        encoder.clauses,
    );
    #[cfg(test)]
    if hit_fault(Fault::RenewalStep) {
        encoder.solver.certificate.fault = if dag.boolean(id) {
            CertificateFault::ProxyClause
        } else {
            CertificateFault::TermIteClause
        };
    }
    if dag.boolean(id) {
        encoder.proxy(id)
    } else {
        encoder.encode_term(id)
    }
    .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
    #[cfg(test)]
    if hit_fault(Fault::RenewalAdmission) {
        encoder
            .solver
            .certificate
            .replay_approval
            .withhold_native_admissions_for_test();
    }
    if encoder.solver.certificate.failed() {
        return Err(append_encoding_error(
            &encoder.solver.certificate,
            EncodeAbort::Certificate,
        ));
    }
    #[cfg(test)]
    OBSERVATION.with(|state| {
        state.borrow_mut().renewed_definitions.push((
            dag.ir_id(id),
            encoder.solver.certificate.checker.emitted_step_count() - before.0,
            encoder.clauses - before.1,
        ))
    });
    Ok(())
}

fn encode_append_roots<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
    old_assertion_count: usize,
) -> Result<(), RepeatFailure> {
    for index in old_assertion_count..encoder.dag.assertions.len() {
        let artifact = encoder.assertion_artifacts[index];
        let metadata = encoder
            .solver
            .artifact_metadata(artifact)
            .map_err(|error| repeat_inspection(error.into()))?;
        let occurrence =
            InputOccurrence::Assertion(encoder.projection.snapshot.assertions()[index].id);
        encoder
            .certified_assertion(
                encoder.dag.assertions[index],
                occurrence,
                artifact,
                &metadata,
            )
            .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
    }
    for (ordinal, &(term, _)) in encoder.dag.assumption_terms.iter().enumerate() {
        encoder
            .certified_root(
                term,
                InputOccurrence::Assumption(ordinal as u32),
                encoder.assumption_artifact,
                encoder.dag.assumption_metadata(ordinal),
            )
            .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
    }
    Ok(())
}

fn prepare_current_query<'d, 'e, 'a>(
    encoder: &mut Encoder<'d, Sink<'a, sat::certificate::NoLrat>, SearchView<'e, 'a>>,
    symmetry_prepared: &mut bool,
    old_assertion_count: Option<usize>,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> Result<(), RepeatFailure> {
    if !*symmetry_prepared {
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "symmetry");
        control.poll().map_err(repeat_stopped)?;
        #[allow(clippy::disallowed_methods, reason = "R B165")]
        let mut mark = Instant::now();
        stats.symmetry_clauses = encoder.assert_checked_symmetry_breaking() as u64;
        stats.symmetry_time = lap(&mut mark);
        if encoder.solver.certificate.failed() {
            return Err(append_encoding_error(
                &encoder.solver.certificate,
                EncodeAbort::Certificate,
            ));
        }
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "symmetry accepted");
        control.poll().map_err(repeat_stopped)?;
        *symmetry_prepared = true;
    }
    #[cfg(test)]
    OBSERVATION.with(|state| state.borrow_mut().phase = "delta");
    if let Some(old_assertion_count) = old_assertion_count {
        encoder
            .assert_implied_equalities_from(old_assertion_count)
            .map_err(|error| append_encoding_error(&encoder.solver.certificate, error))?;
    }
    Ok(())
}

#[allow(
    dead_code,
    reason = "The checked retained search is fenced and unsealed."
)]
pub(super) fn search_repeat<'a>(
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> Result<UnsealedRepeat<'a>, RepeatFailure> {
    search_current(retired, snapshot, control, stats, false, false)
}

#[allow(
    dead_code,
    reason = "The checked retained append is fenced and unsealed."
)]
pub(super) fn search_append<'a>(
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> Result<UnsealedRepeat<'a>, RepeatFailure> {
    search_current(retired, snapshot, control, stats, true, false)
}

#[allow(dead_code, reason = "The checked retained pop is fenced and unsealed.")]
pub(super) enum PopFailure<'old, 'new> {
    Continuation(ContinuationRefusal<'old, 'new, sat::certificate::NoLrat>),
    Search(RepeatFailure),
}

#[allow(dead_code, reason = "The checked retained pop is fenced and unsealed.")]
pub(super) fn search_pop<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
) -> Result<UnsealedRepeat<'new>, PopFailure<'old, 'new>> {
    pop_current(retired, snapshot, control, stats, false)
}

#[allow(dead_code, reason = "The checked scope change is fenced.")]
pub(super) fn search_scope_change<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
) -> Result<UnsealedRepeat<'new>, PopFailure<'old, 'new>> {
    scope_change_current(retired, snapshot, control, stats, false)
}

#[allow(dead_code, reason = "The checked scope change is fenced.")]
pub(super) fn complete_scope_change<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
) -> Result<CompletedRepeat<'new>, PopFailure<'old, 'new>> {
    scope_change_current(retired, snapshot, control, stats, true)
        .and_then(|result| completed(result, control).map_err(PopFailure::Search))
}

fn scope_change_current<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
    complete: bool,
) -> Result<UnsealedRepeat<'new>, PopFailure<'old, 'new>> {
    let mut retired = MoveGuard::new(retired, control, |payload, control, cause| {
        payload.owner.dispose_checked(control, cause)
    });
    let surviving_assertions = (|| -> Result<Vec<crate::session::AssertionId>, Failure> {
        let invalid =
            || RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction).into();
        control.poll().map_err(|reason| {
            Failure::from(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                reason,
            )))
        })?;
        let mut ancestor = &retired.repeat_scope;
        if ancestor.is_live() {
            return Err(invalid());
        }
        while !ancestor.is_live() {
            control.poll().map_err(|reason| {
                Failure::from(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    reason,
                )))
            })?;
            ancestor = ancestor.parent.as_ref().ok_or_else(invalid)?;
        }
        if !snapshot
            .scope()
            .ancestor_at(ancestor.depth)
            .is_some_and(|scope| std::sync::Arc::ptr_eq(scope, ancestor))
        {
            return Err(invalid());
        }
        let mut prefix = Vec::new();
        for (old, assertion) in retired.repeat_assertions.iter().zip(snapshot.assertions()) {
            control.poll().map_err(|reason| {
                Failure::from(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    reason,
                )))
            })?;
            if *old != assertion.id {
                break;
            }
            if !snapshot.assertion_scope(assertion.id).is_some_and(|scope| {
                ancestor
                    .ancestor_at(scope.depth)
                    .is_some_and(|old| std::sync::Arc::ptr_eq(old, scope))
            }) {
                return Err(invalid());
            }
            prefix.push(*old);
        }
        let old_tail: crate::engine::hash::FxHashSet<_> = retired
            .repeat_assertions
            .iter()
            .skip(prefix.len())
            .collect();
        for assertion in snapshot.assertions().iter().skip(prefix.len()) {
            control.poll().map_err(|reason| {
                Failure::from(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    reason,
                )))
            })?;
            if old_tail.contains(&assertion.id) {
                return Err(invalid());
            }
        }
        Ok(prefix)
    })();
    let surviving_assertions = match retired.record(surviving_assertions) {
        Ok(prefix) => prefix,
        Err(cause) => {
            return Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
                consuming(cause),
            )))
        }
    };
    let mut sink = Sink::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    let owner = retired.take().owner;
    let mut retired =
        continue_checked(owner, sink, snapshot, control).map_err(PopFailure::Continuation)?;
    retired.repeat_assertions = surviving_assertions;
    let mut retired = MoveGuard::new(retired, control, |payload, control, cause| {
        payload.owner.dispose_checked(control, cause)
    });
    if let Err(error) = prepare_scope_change_atoms(&mut retired.owner, snapshot, control) {
        let cause = match &error {
            RepeatFailure::Execution(error) => *error,
            _ => preparation(ReplayIncompatibility::InvalidRecipe),
        };
        let _ = retired.record::<()>(Err(cause));
        return Err(PopFailure::Search(error));
    }
    search_current(retired.take(), snapshot, control, stats, true, complete)
        .map_err(PopFailure::Search)
}

fn prepare_scope_change_atoms(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    atom_retirement::retire_unobserved_atoms(owner, snapshot, control)?;
    bind_scope_change_atoms(owner, snapshot, control)
}

fn bind_scope_change_atoms(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    let producers = owner.solver.theory().producers_by_variable();
    let truth = owner.true_lit;
    let mut variables: Vec<_> = producers.keys().copied().collect();
    variables.sort_unstable();
    for variable in variables {
        control.poll().map_err(repeat_stopped)?;
        let sink = &mut owner.solver.certificate;
        let map = sink
            .current_map
            .as_ref()
            .ok_or(RepeatFailure::MissingBinding(SearchDeficit::Providers))?;
        let stream = sink
            .replay_stream
            .as_ref()
            .ok_or(RepeatFailure::MissingBinding(SearchDeficit::Providers))?;
        if map.accepted_variable(variable, stream).is_ok() {
            if let Some((AtomKind::Equality(left, right), literal)) =
                producers.get(&variable).copied()
            {
                let (Some(left), Some(right)) = (snapshot.ir_term(left), snapshot.ir_term(right))
                else {
                    continue;
                };
                let (left, right) = (TermRef::Original(left), TermRef::Original(right));
                if sink.equality_literal(left, right).is_none() {
                    let accepted = if literal == truth {
                        sink.reflexive_equality(left, right, literal)
                    } else {
                        sink.equality_alias(left, right, literal)
                    };
                    if !accepted {
                        return Err(append_encoding_error(sink, EncodeAbort::Certificate));
                    }
                }
            }
            continue;
        }
        let Some((kind, literal)) = producers.get(&variable).copied() else {
            continue;
        };
        let original = |id| snapshot.ir_term(id).map(TermRef::Original);
        let (term, equality) = match kind {
            AtomKind::Boolean(id) => {
                let Some(term) = snapshot.ir_term(id) else {
                    continue;
                };
                if !snapshot
                    .term(term)
                    .is_some_and(|view| matches!(view.operator, Operator::Apply(_)))
                {
                    continue;
                }
                if !sink.introduce_current_atom(TermRef::Original(term), variable) {
                    return Err(append_encoding_error(sink, EncodeAbort::Certificate));
                }
                continue;
            }
            AtomKind::Equality(left, right) => {
                let (Some(left), Some(right)) = (original(left), original(right)) else {
                    continue;
                };
                let Some(term) = sink.fresh_boolean(
                    snapshot,
                    FreshBoolean {
                        operator: Operator::Equal,
                        arguments: Box::new([left, right]),
                    },
                ) else {
                    return Err(append_encoding_error(sink, EncodeAbort::Certificate));
                };
                (term, Some((left, right)))
            }
        };
        // A native atom needs an accepted introduction in the current certificate stream.
        if !sink.atom(term, variable.pos())
            || equality.is_some_and(|(left, right)| !sink.remember_equality(left, right, literal))
        {
            return Err(append_encoding_error(sink, EncodeAbort::Certificate));
        }
    }
    Ok(())
}

fn pop_current<'old, 'new>(
    retired: RetiredEngine<'old, sat::certificate::NoLrat>,
    snapshot: &'new QuerySnapshot,
    control: &'new CheckControl,
    stats: &mut EngineStats,
    complete: bool,
) -> Result<UnsealedRepeat<'new>, PopFailure<'old, 'new>> {
    let mut retired = MoveGuard::new(retired, control, |payload, control, cause| {
        payload.owner.dispose_checked(control, cause)
    });
    let old_scope = &retired.repeat_scope;
    let current_assertions: Vec<_> = snapshot.assertions().iter().map(|a| a.id).collect();
    if !old_scope
        .parent
        .as_ref()
        .is_some_and(|parent| std::sync::Arc::ptr_eq(parent, snapshot.scope()))
        || !retired.repeat_assertions.starts_with(&current_assertions)
    {
        let cause: Failure =
            RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction).into();
        let _ = retired.record::<()>(Err(cause));
        return Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
            consuming(cause),
        )));
    }
    let mut sink = Sink::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    let owner = retired.take().owner;
    let mut retired =
        continue_checked(owner, sink, snapshot, control).map_err(PopFailure::Continuation)?;
    retired.repeat_assertions = current_assertions;
    let mut retired = MoveGuard::new(retired, control, |payload, control, cause| {
        payload.owner.dispose_checked(control, cause)
    });
    if let Err(error) = prepare_scope_change_atoms(&mut retired.owner, snapshot, control) {
        let cause = match &error {
            RepeatFailure::Execution(error) => *error,
            _ => preparation(ReplayIncompatibility::InvalidRecipe),
        };
        let _ = retired.record::<()>(Err(cause));
        return Err(PopFailure::Search(error));
    }
    search_current(retired.take(), snapshot, control, stats, true, complete)
        .map_err(PopFailure::Search)
}

fn search_current<'a>(
    retired: RetiredEngine<'a, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    append: bool,
    complete: bool,
) -> Result<UnsealedRepeat<'a>, RepeatFailure> {
    let mut retired = MoveGuard::new(retired, control, |payload, control, cause| {
        payload.owner.dispose_checked(control, cause)
    });
    let mut plan_memo = PlanMemo::new(snapshot, control);
    #[allow(clippy::disallowed_methods, reason = "R B167")]
    let result = (|| {
        if !append && (!snapshot.assumptions().is_empty() || retired.repeat_had_assumptions) {
            return Err(RepeatFailure::UserAssumptions);
        }
        let current_assertions: Vec<_> = snapshot.assertions().iter().map(|a| a.id).collect();
        let same_query = if append {
            current_assertions.starts_with(&retired.repeat_assertions)
        } else {
            current_assertions == retired.repeat_assertions
        };
        if !same_query
            || !retired
                .owner
                .solver
                .certificate
                .structural_capture
                .capture_binding()
                .is_some_and(|binding| binding.matches_snapshot(snapshot))
            || !retired
                .owner
                .solver
                .certificate
                .control
                .is_some_and(|bound| std::ptr::eq(bound, control))
        {
            return Err(RepeatFailure::ChangedQuery);
        }
        control.poll().map_err(repeat_stopped)?;
        let dag = plan_memo.dag(snapshot, control)?;
        let activation = retired.activation.clone();
        let old_assertion_count = retired.repeat_assertions.len();
        let RetiredEngine {
            owner,
            symmetry_prepared,
            ..
        } = &mut *retired;
        owner
            .solver
            .certificate
            .restore_search_terms()
            .map_err(RepeatFailure::Execution)?;
        let local = owner
            .solver
            .certificate
            .structural_capture
            .local_context()
            .ok_or(RepeatFailure::MissingBinding(SearchDeficit::Truth))?;
        let (assumption_artifact, assertion_artifacts) =
            append_artifacts(owner, snapshot, &dag, local)?;
        let mut encoder = Encoder::scratch(
            snapshot,
            &dag,
            SearchView(owner),
            local,
            assumption_artifact,
            assertion_artifacts,
            CandidateLedger {
                clauses: Vec::new(),
                admitted: Vec::new(),
            },
        );
        bind_scope_change_atoms(&mut encoder.engine, snapshot, control)?;
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "delta");
        admit_current_directions(&mut encoder)?;
        encoder.compute_polarity();
        if append {
            begin_append(&mut encoder)?;
        }
        let mut boolean_arguments = vec![false; dag.len()];
        for id in 0..dag.len() as u32 {
            if matches!(dag.node(id).operator, Operator::Apply(_))
                && encoder.solver.theory().term_node(dag.ir_id(id)).is_some()
                && (!dag.boolean(id)
                    || encoder
                        .solver
                        .certificate
                        .current_literal(TermRef::Original(dag.node(id).term))
                        .is_some())
            {
                for &child in dag.args(id) {
                    boolean_arguments[child as usize] |= dag.boolean(child);
                }
            }
        }
        for id in 0..dag.len() as u32 {
            control.poll().map_err(repeat_stopped)?;
            let node = dag.node(id);
            if let Some(enode) = encoder.solver.theory().term_node(dag.ir_id(id)) {
                if !dag.boolean(id)
                    && node.operator == Operator::Ite
                    && !encoder
                        .solver
                        .certificate
                        .replay_approval
                        .term_ite_supported(TermRef::Original(node.term))
                    && {
                        let args = dag.args(id);
                        let condition = encoder.lits[args[0] as usize];
                        let then_node = encoder.node_cell(args[1]);
                        let else_node = encoder.node_cell(args[2]);
                        !((condition == encoder.true_lit || then_node == else_node)
                            && then_node == enode
                            || condition == !encoder.true_lit && else_node == enode)
                    }
                {
                    renew_held_definition(&mut encoder, id, enode, append)?;
                    if !encoder
                        .solver
                        .certificate
                        .replay_approval
                        .term_ite_supported(TermRef::Original(node.term))
                    {
                        return Err(RepeatFailure::MissingBinding(SearchDeficit::Providers));
                    }
                }
                encoder.set_node(id, enode);
                if dag.boolean(id)
                    && matches!(node.operator, Operator::Apply(_))
                    && !dag.args(id).is_empty()
                {
                    encoder
                        .solver
                        .theory()
                        .validate_term_binding(dag.ir_id(id), node.sort, ENodeRole::Uf, enode)
                        .map_err(|_| RepeatFailure::MissingBinding(SearchDeficit::Providers))?;
                    encoder.set_bool_node(id, enode);
                }
            } else if !dag.boolean(id) && !append {
                return Err(RepeatFailure::MissingBinding(
                    SearchDeficit::TheoryCertificateNodes,
                ));
            }
            if let Some(literal) = encoder
                .solver
                .certificate
                .current_literal(TermRef::Original(node.term))
            {
                if dag.boolean(id)
                    && encoder.polarity[id as usize] != 0
                    && !dag.flattened(id)
                    && !matches!(node.operator, Operator::BoolConst(_))
                    && !encoder
                        .solver
                        .certificate
                        .replay_approval
                        .formula_supported(
                            TermRef::Original(node.term),
                            literal,
                            encoder.polarity[id as usize],
                            matches!(node.operator, Operator::Apply(_)),
                        )
                {
                    return Err(RepeatFailure::MissingBinding(
                        SearchDeficit::QueryDirections,
                    ));
                }
                encoder.lits[id as usize] = literal;
            }
            if !append && dag.boolean(id) && matches!(node.operator, Operator::Apply(_)) {
                let (atom, _) = encoder.projection.boolean_atom(dag.ir_id(id));
                let lit = encoder
                    .solver
                    .theory()
                    .atom_lit(atom)
                    .ok_or(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))?;
                if encoder
                    .solver
                    .certificate
                    .literal_term(snapshot, lit)
                    .is_none()
                {
                    return Err(RepeatFailure::MissingBinding(SearchDeficit::SatTerms));
                }
                encoder.lits[id as usize] = lit;
            }
            if append {
                encode_append_term(&mut encoder, id)?;
            }
            if boolean_arguments[id as usize] {
                if let Some(enode) = encoder.solver.theory().term_node(dag.ir_id(id)) {
                    if encoder.lits[id as usize] == NO_LIT {
                        return Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms));
                    }
                    #[cfg(test)]
                    if encoder.lits[id as usize].var() != encoder.true_lit.var()
                        && hit_fault(Fault::ArgumentAcceptance)
                    {
                        let (atom, _) = encoder.projection.boolean_atom(dag.ir_id(id));
                        let literal = encoder.solver.theory().atom_lit(atom).unwrap();
                        encoder
                            .solver
                            .certificate
                            .current_map
                            .as_mut()
                            .unwrap()
                            .damage_inverse_for_test(literal.var());
                    }
                    if !boolean_argument_supported(&encoder, id, enode) {
                        renew_held_definition(&mut encoder, id, enode, append)?;
                        if !boolean_argument_supported(&encoder, id, enode) {
                            return Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms));
                        }
                    }
                    if !matches!(node.operator, Operator::Apply(_)) || dag.args(id).is_empty() {
                        encoder.set_proxy(id, enode);
                    }
                }
            }
        }
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "delta");
        if append {
            encode_append_roots(&mut encoder, old_assertion_count)?;
        }
        prepare_current_query(
            &mut encoder,
            symmetry_prepared,
            append.then_some(old_assertion_count),
            control,
            stats,
        )?;
        let user_assumptions = if append {
            encoder.assumption_lits()
        } else {
            Vec::new()
        };
        #[cfg(test)]
        let mut user_assumptions = user_assumptions;
        #[cfg(test)]
        CurrentReplayReady::corrupt_assumptions_for_test(
            &mut encoder.engine,
            &mut user_assumptions,
            0,
        );
        let mut search_assumptions = activation.clone();
        search_assumptions.extend_from_slice(&user_assumptions);
        encoder.bind_certificate_nodes();
        let introductions = plan_memo.introductions(
            &encoder.engine.solver.certificate.structural_capture,
            control,
        )?;
        bind_current_originals(
            &mut encoder.engine.solver.certificate,
            snapshot,
            &introductions,
        )?;
        CurrentReplayReady::bind_search_producers(
            &mut encoder.engine,
            snapshot,
            control,
            &mut plan_memo,
        )?;
        let issuer = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .ok_or(RepeatFailure::MissingBinding(
                SearchDeficit::TerminalEvidence,
            ))?
            .transaction()
            .clone();
        encoder.solver.certificate.terminal = None;
        encoder
            .solver
            .certificate
            .structural_capture
            .arm_search_terminal(issuer.clone(), search_assumptions.clone());
        #[cfg(test)]
        for case in 0..4 {
            if hit_fault(Fault::InsertionTerminal(case)) {
                encoder
                    .solver
                    .corrupt_insertion_witness_for_test(&search_assumptions, case);
            }
        }
        let insertion_terminal = encoder
            .solver
            .report_retained_insertion_terminal(&search_assumptions)
            .map_err(|error| match error {
                sat::certificate::ConsumptionError::Artifact(error) => {
                    repeat_inspection(error.into())
                }
                sat::certificate::ConsumptionError::Certificate(error) => {
                    RepeatFailure::Execution(Failure::Certificate(error))
                }
                sat::certificate::ConsumptionError::Callback(error) => match error {},
            })?;
        #[cfg(test)]
        if insertion_terminal {
            let event = encoder
                .solver
                .certificate
                .structural_capture
                .search_terminal()
                .unwrap();
            assert!(event.is_assumption_failure());
            OBSERVATION.with(|state| {
                state.borrow_mut().insertion_terminal = Some(InsertionTerminalObservation {
                    issuer: event.issuer().clone(),
                    source: event.source(),
                    raw: event.raw().to_vec(),
                    assumptions: event.assumptions().to_vec(),
                });
            });
        }
        replay_approval::capture_current_normalizations(&mut encoder.solver, snapshot, control)
            .map_err(RepeatFailure::Execution)?;
        #[cfg(test)]
        if hit_fault(Fault::CurrentOriginal) {
            use structural_capture::IntroductionRecipe;
            let graph = &mut encoder.solver.certificate.structural_capture;
            let roots: Vec<_> = graph.introductions().iter().enumerate().filter_map(|(index, recipe)| match recipe {
                IntroductionRecipe::OriginalRoot { occurrence, .. } | IntroductionRecipe::Root { occurrence, .. }
                    if matches!(occurrence, InputOccurrence::Assertion(id) if snapshot.assertions().iter().find(|a| a.id == *id).is_some_and(|a| snapshot.term(a.term).unwrap().operator == Operator::BoolConst(true))) => Some((index, *occurrence)),
                _ => None,
            }).collect();
            assert_eq!(roots.len(), 2);
            if let IntroductionRecipe::OriginalRoot { occurrence, .. }
            | IntroductionRecipe::Root { occurrence, .. } =
                &mut graph.introductions_mut_for_test()[roots[0].0]
            {
                *occurrence = roots[1].1;
            }
            graph.audit_structure(snapshot, control).unwrap();
        }
        #[cfg(test)]
        CurrentReplayReady::corrupt_provider_for_test(&mut encoder.engine, snapshot, control, 0);
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "current readiness before search");
        let across_search = CurrentReplayReady::seal_for_search(
            &mut encoder.engine,
            snapshot,
            control,
            &activation,
            &user_assumptions,
            &mut plan_memo,
        )?;
        #[cfg(test)]
        let old_epoch = encoder
            .solver
            .certificate
            .structural_capture
            .mutation_epoch();
        #[cfg(test)]
        let across_search = {
            let mut across_search = across_search;
            across_search.inject_for_test();
            across_search
        };
        #[cfg(test)]
        if OBSERVE_NORMALIZATION_STORES.with(|observe| observe.get()) {
            let (_, rows, _) = encoder
                .solver
                .current_occurrence_records(snapshot, control)
                .unwrap();
            let graph = &encoder.solver.certificate.structural_capture;
            OBSERVATION.with(|state| {
                let mut state = state.borrow_mut();
                state.stores_before_search = graph.live_store_events();
                for (source, emission, administrative) in rows {
                    if administrative { continue; }
                    let CheckedOccurrenceSource::Long { role: 0, reference } = source else { continue; };
                    for link in graph.links() {
                        if link.artifact == emission.artifact() && matches!(&link.target, structural_capture::TransientLinkTarget::Clause(raw) if canonical_clause(raw) == canonical_clause(emission.raw())) && matches!(graph.introductions()[link.record], structural_capture::IntroductionRecipe::TrustedLearned { .. }) {
                            state.normalized_originals.push((reference, emission.artifact(), canonical_clause(emission.raw()), link.record));
                        }
                    }
                }
            });
        }
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().phase = "search");
        #[cfg(test)]
        SEARCH_PRIORITY.with(|terms| {
            if !terms.borrow().is_empty() {
                encoder.solver.transient_backtrack_for_test();
            }
            for &term in terms.borrow().iter() {
                let literal = encoder
                    .solver
                    .certificate
                    .current_literal(term)
                    .expect("current priority literal");
                encoder.solver.prioritize_decision_for_test(literal.var());
            }
        });
        #[cfg(test)]
        SEARCH_PHASES.with(|phases| {
            for &(term, value) in phases.borrow().iter() {
                let id = (0..dag.len() as u32)
                    .find(|&id| term == TermRef::Original(dag.node(id).term))
                    .expect("phase perturbation names a current DAG term");
                let literal = encoder.lit(id);
                assert_ne!(literal, NO_LIT);
                assert!(encoder
                    .solver
                    .certificate
                    .literal_term(snapshot, literal)
                    .is_some());
                encoder
                    .solver
                    .set_phase(literal.var(), value != literal.is_negated());
            }
        });
        if !insertion_terminal {
            encoder
                .solver
                .certificate
                .structural_capture
                .arm_search_terminal(issuer, search_assumptions.clone());
        }
        #[cfg(test)]
        for case in 7..=8 {
            if hit_fault(Fault::Terminal(case)) {
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .corrupt_terminal_arm_for_test(case);
            }
        }
        #[allow(clippy::disallowed_methods, reason = "R B166")]
        let started = Instant::now();
        let mut stopped = None;
        let result = if insertion_terminal {
            SolveResult::Unsat
        } else {
            encoder
                .solver
                .solve(&search_assumptions, &mut || match control.poll() {
                    Ok(()) => false,
                    Err(reason) => {
                        stopped = Some(reason);
                        true
                    }
                })
        };
        #[cfg(test)]
        OBSERVATION.with(|state| {
            let mut state = state.borrow_mut();
            state.search_stats = Some(encoder.solver.stats().clone());
            state.search_result = Some(match result {
                SolveResult::Sat => "SAT",
                SolveResult::Unsat => "UNSAT",
                SolveResult::Unknown => "UNKNOWN",
            });
            state.search_inactive_activation = encoder
                .solver
                .root_reason_kinds_for_test()
                .into_iter()
                .filter_map(|(_, literal)| activation.contains(&!literal).then_some(literal))
                .collect();
        });
        stats.search_time = started.elapsed();
        encoder.record_sizes(stats);
        #[cfg(test)]
        for case in (0..5).chain(std::iter::once(9)) {
            if hit_fault(Fault::Terminal(case)) {
                assert!(matches!(result, SolveResult::Unsat));
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .corrupt_search_terminal_for_test(case);
            }
        }
        #[cfg(test)]
        for case in 10..=11 {
            if hit_fault(Fault::Terminal(case)) {
                assert!(matches!(result, SolveResult::Unsat));
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .pin_terminal_reset_for_test(case == 11);
                if case == 10 {
                    assert!(
                        matches!(encoder.solver.solve(&[], &mut || false), SolveResult::Sat),
                        "later native search ends without a terminal report"
                    );
                    assert!(
                        encoder
                            .solver
                            .certificate
                            .structural_capture
                            .search_terminal()
                            .is_none(),
                        "new arm cannot retain an unconsumed old terminal"
                    );
                }
            }
        }
        if matches!(result, SolveResult::Unsat)
            && encoder
                .solver
                .certificate
                .structural_capture
                .search_terminal()
                .is_none()
        {
            return Err(RepeatFailure::MissingBinding(
                SearchDeficit::TerminalEvidence,
            ));
        }
        if encoder
            .solver
            .certificate
            .structural_capture
            .search_terminal()
            .is_some_and(|event| !event.is_assumption_failure())
        {
            return Err(RepeatFailure::UnsupportedRootTerminal);
        }
        if !matches!(result, SolveResult::Unknown) {
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().phase = "current readiness after search");
            replay_approval::capture_current_normalizations(&mut encoder.solver, snapshot, control)
                .map_err(RepeatFailure::Execution)?;
            #[cfg(test)]
            if hit_fault(Fault::CurrentReady(1, 12)) {
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .restore_mutation_epoch_for_test(old_epoch);
            }
            #[cfg(test)]
            CurrentReplayReady::corrupt_assumptions_for_test(
                &mut encoder.engine,
                &mut user_assumptions,
                1,
            );
            #[cfg(test)]
            CurrentReplayReady::corrupt_provider_for_test(
                &mut encoder.engine,
                snapshot,
                control,
                1,
            );
            CurrentReplayReady::validate_after_search(
                &mut encoder.engine,
                snapshot,
                control,
                &activation,
                &user_assumptions,
                across_search,
                &mut plan_memo,
            )?;
        }
        let (exported, mut export, payload) = match result {
            SolveResult::Sat => {
                let values = encoder
                    .ground_values_controlled(&mut || control.poll())
                    .map_err(repeat_stopped)?;
                let (exported, export) =
                    controlled_export::export(&mut encoder, snapshot, control, None, None)?;
                let reconstruction = encoder
                    .reconstruction_log_controlled(&exported.ids, &mut || {
                        control
                            .poll()
                            .map_err(super::super::artifact::ArtifactInspectionError::from)
                    })
                    .map_err(repeat_inspection)?;
                (
                    exported,
                    export,
                    completion::Payload::Sat {
                        values,
                        reconstruction,
                    },
                )
            }
            SolveResult::Unsat => {
                let sink = &mut encoder.solver.certificate;
                let conflict = publish_current_terminal(sink)?;
                let source = sink
                    .structural_capture
                    .search_terminal()
                    .map(|event| event.source());
                let (exported, export) = controlled_export::export(
                    &mut encoder,
                    snapshot,
                    control,
                    Some(conflict),
                    source,
                )?;
                (exported, export, completion::Payload::Unsat)
            }
            SolveResult::Unknown => {
                return Err(match encoder.solver.unknown_reason() {
                    Some(SolveUnknown::Certificate(error)) => {
                        match encoder.solver.certificate.certificate_precedence() {
                            CertificatePrecedence::Stop => repeat_stopped(
                                encoder
                                    .solver
                                    .certificate
                                    .stopped
                                    .expect("a stop precedence records a reason"),
                            ),
                            _ => RepeatFailure::Execution(Failure::Certificate(error)),
                        }
                    }
                    Some(SolveUnknown::Stopped) => {
                        repeat_stopped(stopped.expect("control stopped warm search"))
                    }
                    Some(SolveUnknown::Artifact(error)) => RepeatFailure::Execution(
                        RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into(),
                    ),
                    Some(reason) => RepeatFailure::Inconclusive(reason),
                    None => unreachable!("an unknown solve carries its cause"),
                })
            }
        };
        #[cfg(test)]
        let mut exported = exported;
        let (answer, finished) = if complete {
            #[cfg(test)]
            completion::corrupt_before_seal(
                &mut encoder,
                snapshot,
                control,
                &mut exported,
                &mut export,
            )?;
            let seal = completion::CurrentCompletion::seal(
                &mut encoder,
                snapshot,
                control,
                &activation,
                &user_assumptions,
                &exported,
                &export,
                &mut plan_memo,
            )?;
            #[cfg(test)]
            OBSERVATION.with(|state| state.borrow_mut().completion_sealed = true);
            #[cfg(test)]
            let omit = hit_fault(Fault::Completion(0));
            #[cfg(not(test))]
            let omit = false;
            if omit {
                (payload.into_answer(exported.ledger), None)
            } else {
                let (answer, finished) = seal.finish(
                    &mut encoder,
                    snapshot,
                    control,
                    &activation,
                    &user_assumptions,
                    exported,
                    &export,
                    payload,
                    &mut plan_memo,
                )?;
                (answer, Some(finished))
            }
        } else {
            (payload.into_answer(exported.ledger), None)
        };
        let answer = match answer {
            EngineAnswer::Sat(candidate) => UnsealedAnswer::Sat(Box::new(candidate)),
            EngineAnswer::Unsat(ledger) => {
                export.unsat_ledger = Some(ledger);
                UnsealedAnswer::Unsat
            }
            _ => unreachable!("the attached finish returns only conclusive answers"),
        };
        encoder
            .solver
            .certificate
            .structural_capture
            .clear_search_terminal();
        Ok((answer, export, finished))
    })();
    plan_memo.clear();
    match result {
        Ok((answer, export, finished)) => {
            let mut retired = retired.take();
            retired.repeat_assertions = snapshot
                .assertions()
                .iter()
                .map(|assertion| assertion.id)
                .collect();
            retired.repeat_had_assumptions = !snapshot.assumptions().is_empty();
            retired.deficits = deficits(&retired.owner);
            retired.deficits.retain(|(deficit, _)| {
                !(matches!(
                    deficit,
                    SearchDeficit::TheoryCertificateNodes
                        | SearchDeficit::SatTerms
                        | SearchDeficit::ReadinessSeal
                        | SearchDeficit::ExportEvidence
                ) || append && matches!(deficit, SearchDeficit::Assumptions))
            });
            if export.terminal.is_some() {
                retired
                    .deficits
                    .retain(|(deficit, _)| *deficit != SearchDeficit::TerminalEvidence);
            }
            if finished.is_some() {
                retired
                    .deficits
                    .retain(|(deficit, _)| *deficit != SearchDeficit::CompletionEvidence);
            }
            Ok(UnsealedRepeat {
                finished,
                answer,
                retired,
                export,
            })
        }
        Err(error) => {
            let cause = match &error {
                RepeatFailure::Execution(error) => *error,
                _ => preparation(ReplayIncompatibility::InvalidRecipe),
            };
            let _ = retired.record::<()>(Err(cause));
            Err(error)
        }
    }
}

#[cfg(test)]
pub(super) fn bind_scope_change_atoms_for_test(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    bind_scope_change_atoms(owner, snapshot, control)
}

#[cfg(test)]
pub(super) fn bind_search_producers_for_test(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    CurrentReplayReady::bind_search_producers(
        owner,
        snapshot,
        control,
        &mut PlanMemo::new(snapshot, control),
    )
}

#[cfg(test)]
pub(super) fn append_encoding_stopped_for_test(
    sink: &Sink<'_, sat::certificate::NoLrat>,
) -> RepeatFailure {
    append_encoding_error(sink, EncodeAbort::Certificate)
}

#[cfg(test)]
pub(super) fn retire_atoms_for_test(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    atom_retirement::retire_unobserved_atoms(owner, snapshot, control)
}

fn dispose_owner<P: ProofPolicy>(
    payload: Owner<'_, P>,
    control: &CheckControl,
    cause: Option<Failure>,
) where
    P::ProofClauses: Send + 'static,
{
    #[cfg(test)]
    record_owner_revocation(&payload, cause);
    payload.dispose_checked(control, cause);
}

#[cfg(test)]
pub(super) fn prediction_difference_for_test<'old, 'a>(
    owner: Owner<'old, sat::certificate::NoLrat>,
    sink: Sink<'a, sat::certificate::NoLrat>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) {
    preview_handoff::prediction_difference_for_test(owner, sink, snapshot, control);
}

#[cfg(test)]
pub(in crate::engine) fn seed_initial_keys_for_test(
    theory: &crate::engine::theory::TheoryHub<crate::engine::theory::UfOnly>,
    variables: &FxHashSet<Var>,
    control: &CheckControl,
) -> FxHashSet<IrId> {
    atom_retirement::seed_initial_keys(theory, variables, control)
        .expect("seed control never stops")
}

#[cfg(test)]
pub(in crate::engine) fn invalidation_closure_for_test(
    gates: &[crate::engine::retained::GateRecipe],
    projections: &FxHashMap<IrId, crate::engine::retained::StoredProjection>,
    recipes: &FxHashMap<IrId, crate::engine::retained::ProjectionRecipe>,
    variables: &FxHashSet<Var>,
    initial_keys: &FxHashSet<IrId>,
    control: &CheckControl,
) -> atom_retirement::InvalidationSets {
    atom_retirement::invalidation_closure(
        gates,
        projections,
        recipes,
        variables,
        initial_keys,
        control,
    )
    .expect("closure control never stops")
}
