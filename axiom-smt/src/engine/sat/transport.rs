use super::certificate::{AttachmentSink, AttachmentTheory};
use super::retained::RetainedPreflight;
use super::*;
#[cfg(any(test, feature = "certify"))]
pub(in crate::engine) use crate::engine::encode::retained_continuation::preview_handoff::DetachPreparation;
#[cfg(not(any(test, feature = "certify")))]
pub(in crate::engine) enum DetachPreparation {}

use crate::check_control::CheckControl;
use crate::engine::retained::{RetainedAbort, RetainedPreparationError, ReuseRejection};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RetainedTransportError<F> {
    Certificate(F),
    Preparation(RetainedPreparationError),
}

impl<F> From<RetainedPreparationError> for RetainedTransportError<F> {
    fn from(error: RetainedPreparationError) -> Self {
        Self::Preparation(error)
    }
}

impl<F> RetainedTransportError<F> {
    fn consumed(self, checking: bool) -> Self {
        match self {
            Self::Preparation(error) => Self::Preparation(consumed_preparation(error, checking)),
            error => error,
        }
    }
}

pub(in crate::engine) fn consumed_preparation(
    error: RetainedPreparationError,
    checking: bool,
) -> RetainedPreparationError {
    if !checking {
        return error;
    }
    use crate::engine::retained::ReuseRejection;
    match error {
        RetainedPreparationError::Rejected(
            ReuseRejection::Artifact(error) | ReuseRejection::ExpiredConsumer(error),
        ) => RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)),
        RetainedPreparationError::Rejected(_) => {
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        }
        error => error,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckedExecutionError<F> {
    Certificate(F),
    Artifact(ArtifactError),
    Stopped(crate::check_control::StopReason),
    FailedOwner,
    IdentityCapacity,
}

impl<F> From<RetainedPreparationError> for CheckedExecutionError<F> {
    fn from(error: RetainedPreparationError) -> Self {
        use crate::engine::retained::ReuseRejection;
        match error {
            RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
            | RetainedPreparationError::Rejected(
                ReuseRejection::Artifact(error) | ReuseRejection::ExpiredConsumer(error),
            ) => Self::Artifact(error),
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)) => {
                Self::Stopped(reason)
            }
            RetainedPreparationError::Aborted(RetainedAbort::IdentityCapacity) => {
                Self::IdentityCapacity
            }
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            | RetainedPreparationError::Rejected(_) => Self::FailedOwner,
        }
    }
}

impl<F> From<RetainedTransportError<F>> for CheckedExecutionError<F> {
    fn from(error: RetainedTransportError<F>) -> Self {
        match error {
            RetainedTransportError::Certificate(error) => Self::Certificate(error),
            RetainedTransportError::Preparation(error) => error.into(),
        }
    }
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(crate) struct MoveGuard<'control, T, E: Copy, D: FnOnce(T, &CheckControl, Option<E>)> {
    payload: Option<T>,
    control: &'control CheckControl,
    dispose: Option<D>,
    cause: Option<E>,
}
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
impl<'control, T, E: Copy, D: FnOnce(T, &CheckControl, Option<E>)> MoveGuard<'control, T, E, D> {
    pub(crate) fn new(payload: T, control: &'control CheckControl, dispose: D) -> Self {
        Self {
            payload: Some(payload),
            control,
            dispose: Some(dispose),
            cause: None,
        }
    }
    pub(crate) fn take(mut self) -> T {
        self.payload.take().unwrap()
    }
    pub(crate) fn record<R>(&mut self, result: Result<R, E>) -> Result<R, E> {
        if let Err(error) = result {
            self.cause = Some(error);
        }
        result
    }
}
impl<T, E: Copy, D: FnOnce(T, &CheckControl, Option<E>)> std::ops::Deref
    for MoveGuard<'_, T, E, D>
{
    type Target = T;
    fn deref(&self) -> &T {
        self.payload.as_ref().unwrap()
    }
}
impl<T, E: Copy, D: FnOnce(T, &CheckControl, Option<E>)> std::ops::DerefMut
    for MoveGuard<'_, T, E, D>
{
    fn deref_mut(&mut self) -> &mut T {
        self.payload.as_mut().unwrap()
    }
}
impl<T, E: Copy, D: FnOnce(T, &CheckControl, Option<E>)> Drop for MoveGuard<'_, T, E, D> {
    fn drop(&mut self) {
        if let Some(payload) = self.payload.take() {
            self.dispose.take().unwrap()(payload, self.control, self.cause);
        }
    }
}

type DetachedForSink<'check, T, C> = DetachedRetainedSolver<
    'check,
    T,
    <C as crate::certify::TransientCertificateSink>::Failure,
    <C as ConsumptionSink>::ProofClauses,
    <C as ConsumptionSink>::Error,
>;
type DetachedCheckResult<'check, T, C> = Result<
    (DetachedForSink<'check, T, C>, C),
    RetainedTransportError<<C as crate::certify::TransientCertificateSink>::Failure>,
>;
type RetiredCheckResult<T, C> = Result<
    (Solver<T, C>, Vec<Lit>),
    RetainedTransportError<<C as crate::certify::TransientCertificateSink>::Failure>,
>;
type CheckedRetiredCheckResult<T, C> = Result<
    (Solver<T, C>, Vec<Lit>),
    CheckedExecutionError<<C as crate::certify::TransientCertificateSink>::Failure>,
>;

#[cfg(test)]
type RetirementHook<'check, T, C> = Box<dyn FnOnce(&mut Solver<T, C>) + 'check>;

#[cfg(test)]
type ReplayStorage = (
    Vec<LBool>,
    Vec<Lit>,
    Vec<u32>,
    Vec<(u32, ArtifactId)>,
    usize,
    usize,
    usize,
);

pub(crate) struct DetachedRetainedSolver<'check, T: Theory, F, P, E> {
    control: &'check CheckControl,
    storage: DetachedStorage<T, F, P>,
    preflight: RetainedPreflight,
    checking: bool,
    error: std::marker::PhantomData<fn() -> E>,
}

struct DetachedStorage<T: Theory, F, P> {
    proof_clauses: P,
    certificate_pending: Option<F>,
    theory: T,
    values: Vec<LBool>,
    levels: Vec<u32>,
    reasons: Vec<Reason>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    theory_head: usize,
    arena: Arena,
    artifacts: ArtifactRegistry,
    retained: Option<Box<retained::RetainedContext>>,
    local_artifact: ArtifactId,
    assumption_artifact: ArtifactId,
    watches: Vec<Vec<Watcher>>,
    bins: Vec<BinaryEdges>,
    units: Vec<UnitClause>,
    originals: Vec<CRef>,
    learnts: Vec<CRef>,
    explanations: Vec<CRef>,
    dirty: Vec<Lit>,
    is_dirty: Vec<bool>,
    scores: ScoreHeap,
    vmtf: Vmtf,
    excluded_decisions: Vec<bool>,
    phases: Phases,
    stable: bool,
    evsids: bool,
    focused_vmtf: bool,
    seen: Vec<u8>,
    analyzed: Vec<u32>,
    minimized: Vec<u32>,
    learnt: Vec<Lit>,
    minimize_stack: Vec<(u32, u32)>,
    level_stamp: Vec<u32>,
    stamp: u32,
    conflict_lits: Vec<Lit>,
    clause_buf: Vec<Lit>,
    lemma_buf: Vec<Lit>,
    reduce_buf: Vec<(u64, CRef)>,
    is_theory: Vec<bool>,
    #[cfg(any(test, feature = "certify"))]
    retired_variables: Vec<bool>,
    frozen: Vec<bool>,
    has_theory_vars: bool,
    theory_lits: Vec<Lit>,
    pending_theory: Vec<Lit>,
    requests: TheoryRequests,
    extensions: Option<Box<extension::ExtensionState>>,
    explain_buf: Vec<Lit>,
    theory_phase_hint: Option<Lit>,
    theory_decision_hint: Option<Lit>,
    fast_glue: Ema,
    slow_glue: Ema,
    decision_rate: Ema,
    conflict_decisions: u64,
    reason_bump_delay: u64,
    reason_bump_interval: u64,
    reluctant: Reluctant,
    last_restart: u64,
    ticks: u64,
    mode_start_ticks: u64,
    mode_ticks: u64,
    mode_unit: u64,
    next_reduce: u64,
    next_rephase: u64,
    rephase_policy: RephasePolicy,
    walks: u64,
    walk_last_ticks: u64,
    walk_ticks: u64,
    walk_workspace: Option<Box<walk::Workspace>>,
    next_poll_conflicts: u64,
    next_poll_propagations: u64,
    simplified_units: usize,
    assumptions: Vec<Lit>,
    failed: Vec<Lit>,
    model: Vec<LBool>,
    unknown: Option<SolveUnknown<T::IncompleteReason, F>>,
    ok: bool,
    stats: SolverStats,
}

pub(crate) struct AttachedRetainedSolver<'check, T: Theory, C: ConsumptionSink> {
    control: &'check CheckControl,
    solver: Solver<T, C>,
    preflight: RetainedPreflight,
    replay_revision: Option<std::sync::Arc<()>>,
}

pub(crate) struct PurgedRetainedSolver<'check, T: Theory, C: ConsumptionSink> {
    control: &'check CheckControl,
    solver: Solver<T, C>,
    preflight: RetainedPreflight,
    replay_revision: Option<std::sync::Arc<()>>,
    #[cfg(test)]
    after_retirement: Option<RetirementHook<'check, T, C>>,
    #[cfg(test)]
    before_retirement: Option<RetirementHook<'check, T, C>>,
}

#[allow(private_bounds)]
impl<T: AttachmentTheory, C: AttachmentSink> Solver<T, C> {
    #[cfg(test)]
    pub(crate) fn local_context_for_test(&self) -> ArtifactId {
        self.local_artifact
    }
    #[cfg(test)]
    pub(crate) fn damage_final_context_for_test(&mut self) {
        self.local_artifact = ArtifactId::from_raw(u32::MAX - 1);
    }
    #[cfg(test)]
    pub(crate) fn replay_storage_for_test(&self) -> ReplayStorage {
        (
            self.values.clone(),
            self.trail.clone(),
            self.levels.clone(),
            self.reasons
                .iter()
                .map(|reason| (reason.packed, reason.artifact()))
                .collect(),
            self.units.len(),
            self.bins.iter().map(|edges| edges.len()).sum(),
            self.arena.data.len(),
        )
    }
    #[cfg(test)]
    pub(crate) fn reset_retained_bindings_for_test(&mut self) {
        self.reset_retained_bindings();
    }

    #[cfg(test)]
    pub(crate) fn latch_retirement_failure_for_test(&mut self, error: C::Failure) {
        self.certificate_pending = Some(error);
    }

    fn reset_retained_bindings(&mut self) {
        #[cfg(test)]
        TRANSPORT_MOVES.with(|moves| moves.borrow_mut().1 += 1);
        self.proof_clauses.reset_bindings();
        self.theory.reset_certificate_bindings();
    }

    pub(crate) fn transport_health(
        &self,
        control: &CheckControl,
    ) -> Result<(), RetainedTransportError<C::Failure>> {
        self.transport_health_with_failure(control, self.certificate.attachment_failure())
    }

    fn transport_health_with_failure(
        &self,
        control: &CheckControl,
        failure: Option<C::Failure>,
    ) -> Result<(), RetainedTransportError<C::Failure>> {
        if let Some(reason) =
            failure.and_then(|failure| self.certificate.attachment_replay_failure(failure))
        {
            return Err(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason)).into(),
            );
        }
        if let Some(error) = failure.or(self.certificate_pending).or(match self.unknown {
            Some(SolveUnknown::Certificate(error)) => Some(error),
            _ => None,
        }) {
            return Err(RetainedTransportError::Certificate(error));
        }
        if let Some(error) = self.artifacts.failure() {
            return Err(RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into());
        }
        if let Some(reason) = self.certificate.attachment_stop() {
            return Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into());
        }
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        if !self.ok || self.unknown.is_some() || self.extensions.is_some() {
            return Err(RetainedPreparationError::Aborted(RetainedAbort::FailedOwner).into());
        }
        Ok(())
    }

    pub(crate) fn detach_retained_for_check<'check>(
        self,
        snapshot: &QuerySnapshot,
        control: &'check CheckControl,
        roots: &[ArtifactId],
    ) -> DetachedCheckResult<'check, T, C> {
        self.detach_with_disposal(snapshot, control, roots, |payload, _, _| drop(payload))
    }

    pub(crate) fn detach_with_disposal<'check>(
        self,
        snapshot: &QuerySnapshot,
        control: &'check CheckControl,
        roots: &[ArtifactId],
        dispose: impl FnOnce(Self, &CheckControl, Option<RetainedTransportError<C::Failure>>),
    ) -> DetachedCheckResult<'check, T, C> {
        self.detach_using_preparation(snapshot, control, roots, None, dispose)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(in crate::engine) fn detach_previewed_with_disposal<'check>(
        self,
        snapshot: &QuerySnapshot,
        control: &'check CheckControl,
        preparation: DetachPreparation,
        dispose: impl FnOnce(Self, &CheckControl, Option<RetainedTransportError<C::Failure>>),
    ) -> DetachedCheckResult<'check, T, C> {
        self.detach_using_preparation(snapshot, control, &[], Some(preparation), dispose)
    }

    fn detach_using_preparation<'check>(
        self,
        snapshot: &QuerySnapshot,
        control: &'check CheckControl,
        roots: &[ArtifactId],
        preparation: Option<DetachPreparation>,
        dispose: impl FnOnce(Self, &CheckControl, Option<RetainedTransportError<C::Failure>>),
    ) -> DetachedCheckResult<'check, T, C> {
        let mut solver = MoveGuard::new(self, control, dispose);
        let result = (|| {
            solver.transport_health(control)?;
            solver
                .certificate
                .preflight_replay_policy()
                .map_err(|error| {
                    RetainedPreparationError::Rejected(
                        crate::engine::retained::ReuseRejection::CheckedReplay(error),
                    )
                })?;

            #[cfg(test)]
            TRANSPORT_MOVES.with(|moves| moves.borrow_mut().0 += 1);
            let transaction = solver.issue_retained_check(snapshot)?;
            #[cfg(not(any(test, feature = "certify")))]
            let preflight = {
                let _ = preparation;
                solver.preflight_retained_transaction(snapshot, &transaction, control, roots)?
            };
            #[cfg(any(test, feature = "certify"))]
            let preflight = if let Some(preparation) = preparation {
                RetainedPreflight::from_preview(&transaction, preparation)?
            } else {
                let mut preflight = solver.preflight_retained_transaction(
                    snapshot,
                    &transaction,
                    control,
                    roots,
                )?;
                solver.select_semantic_retirement_preflight(snapshot, control, &mut preflight)?;
                preflight
            };
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            solver.reset_retained_bindings();
            #[cfg(test)]
            if crate::engine::encode::continuation_fault(
                crate::engine::encode::ContinuationFault::ResetStop,
            ) {
                let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
            }
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            Ok(preflight)
        })();
        let preflight = solver.record(result)?;
        let solver = solver.take();
        let (storage, certificate) = solver.split_owned_storage();
        Ok((
            DetachedRetainedSolver {
                control,
                storage,
                preflight,
                checking: C::CHECK_TRANSIENT,
                error: std::marker::PhantomData,
            },
            certificate,
        ))
    }
    fn split_owned_storage(self) -> (DetachedStorage<T, C::Failure, C::ProofClauses>, C) {
        let Solver {
            proof_clauses,
            certificate,
            certificate_pending,
            theory,
            values,
            levels,
            reasons,
            trail,
            trail_lim,
            qhead,
            theory_head,
            arena,
            artifacts,
            retained,
            local_artifact,
            assumption_artifact,
            watches,
            bins,
            units,
            originals,
            learnts,
            explanations,
            dirty,
            is_dirty,
            scores,
            vmtf,
            excluded_decisions,
            phases,
            stable,
            evsids,
            focused_vmtf,
            seen,
            analyzed,
            minimized,
            learnt,
            noted: _,
            minimize_stack,
            level_stamp,
            stamp,
            conflict_lits,
            clause_buf,
            lemma_buf,
            reduce_buf,
            is_theory,
            #[cfg(any(test, feature = "certify"))]
            retired_variables,
            frozen,
            has_theory_vars,
            theory_lits,
            pending_theory,
            requests,
            extensions,
            explain_buf,
            theory_phase_hint,
            theory_decision_hint,
            fast_glue,
            slow_glue,
            decision_rate,
            conflict_decisions,
            reason_bump_delay,
            reason_bump_interval,
            reluctant,
            last_restart,
            ticks,
            mode_start_ticks,
            mode_ticks,
            mode_unit,
            next_reduce,
            next_rephase,
            rephase_policy,
            walks,
            walk_last_ticks,
            walk_ticks,
            walk_workspace,
            next_poll_conflicts,
            next_poll_propagations,
            simplified_units,
            assumptions,
            #[cfg(any(test, feature = "certify"))]
                assumption_floor: _,
            failed,
            model,
            unknown,
            ok,
            stats,
        } = self;
        (
            DetachedStorage {
                proof_clauses,
                certificate_pending,
                theory,
                values,
                levels,
                reasons,
                trail,
                trail_lim,
                qhead,
                theory_head,
                arena,
                artifacts,
                retained,
                local_artifact,
                assumption_artifact,
                watches,
                bins,
                units,
                originals,
                learnts,
                explanations,
                dirty,
                is_dirty,
                scores,
                vmtf,
                excluded_decisions,
                phases,
                stable,
                evsids,
                focused_vmtf,
                seen,
                analyzed,
                minimized,
                learnt,
                minimize_stack,
                level_stamp,
                stamp,
                conflict_lits,
                clause_buf,
                lemma_buf,
                reduce_buf,
                is_theory,
                #[cfg(any(test, feature = "certify"))]
                retired_variables,
                frozen,
                has_theory_vars,
                theory_lits,
                pending_theory,
                requests,
                extensions,
                explain_buf,
                theory_phase_hint,
                theory_decision_hint,
                fast_glue,
                slow_glue,
                decision_rate,
                conflict_decisions,
                reason_bump_delay,
                reason_bump_interval,
                reluctant,
                last_restart,
                ticks,
                mode_start_ticks,
                mode_ticks,
                mode_unit,
                next_reduce,
                next_rephase,
                rephase_policy,
                walks,
                walk_last_ticks,
                walk_ticks,
                walk_workspace,
                next_poll_conflicts,
                next_poll_propagations,
                simplified_units,
                assumptions,
                failed,
                model,
                unknown,
                ok,
                stats,
            },
            certificate,
        )
    }
}

impl<'check, T: AttachmentTheory, F: Copy, P, E> DetachedRetainedSolver<'check, T, F, P, E> {
    pub(crate) fn preflight_transaction(&self) -> &super::retained::RetainedCheckId {
        &self.preflight.transaction
    }
    pub(crate) fn attach_checked<C>(
        self,
        certificate: C,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<AttachedRetainedSolver<'check, T, C>, CheckedExecutionError<F>>
    where
        C: AttachmentSink<Failure = F, ProofClauses = P, Error = E>,
    {
        self.attach(certificate, snapshot, control)
            .map_err(CheckedExecutionError::from)
    }

    pub(crate) fn attach<C>(
        self,
        certificate: C,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<AttachedRetainedSolver<'check, T, C>, RetainedTransportError<F>>
    where
        C: AttachmentSink<Failure = F, ProofClauses = P, Error = E>,
    {
        self.attach_with_disposal(
            certificate,
            snapshot,
            control,
            |payload, _, _| drop(payload),
            |payload, _, _| drop(payload),
        )
    }

    pub(crate) fn attach_with_disposal<C>(
        self,
        certificate: C,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        detached_dispose: impl FnOnce((Self, C), &CheckControl, Option<RetainedTransportError<F>>),
        solver_dispose: impl FnOnce(Solver<T, C>, &CheckControl, Option<RetainedTransportError<F>>),
    ) -> Result<AttachedRetainedSolver<'check, T, C>, RetainedTransportError<F>>
    where
        C: AttachmentSink<Failure = F, ProofClauses = P, Error = E>,
    {
        let original_control = self.control;
        let mut payload = MoveGuard::new((self, certificate), original_control, detached_dispose);
        let result = (|| {
            if let Some(error) = payload.1.attachment_failure() {
                return Err(RetainedTransportError::Certificate(error));
            }
            payload.0.control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            if !std::ptr::eq(payload.0.control, control)
                || !payload
                    .0
                    .preflight
                    .transaction
                    .capture
                    .same_capture(snapshot)
                || !snapshot.scope().is_live()
                || !payload.1.attachment_matches(snapshot, control)
            {
                return Err(RetainedPreparationError::Rejected(
                    crate::engine::retained::ReuseRejection::InvalidTransaction,
                )
                .into());
            }
            if let Some(reason) = payload.1.attachment_stop() {
                return Err(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into(),
                );
            }
            if payload.0.checking != C::CHECK_TRANSIENT {
                return Err(RetainedPreparationError::Aborted(RetainedAbort::FailedOwner).into());
            }
            Ok(())
        })();
        let checking = payload.0.checking || C::CHECK_TRANSIENT;
        payload
            .record(result)
            .map_err(|error: RetainedTransportError<F>| error.consumed(checking))?;
        let (detached, certificate) = payload.take();
        let DetachedStorage {
            proof_clauses,
            certificate_pending,
            theory,
            values,
            levels,
            reasons,
            trail,
            trail_lim,
            qhead,
            theory_head,
            arena,
            artifacts,
            retained,
            local_artifact,
            assumption_artifact,
            watches,
            bins,
            units,
            originals,
            learnts,
            explanations,
            dirty,
            is_dirty,
            scores,
            vmtf,
            excluded_decisions,
            phases,
            stable,
            evsids,
            focused_vmtf,
            seen,
            analyzed,
            minimized,
            learnt,
            minimize_stack,
            level_stamp,
            stamp,
            conflict_lits,
            clause_buf,
            lemma_buf,
            reduce_buf,
            is_theory,
            #[cfg(any(test, feature = "certify"))]
            retired_variables,
            frozen,
            has_theory_vars,
            theory_lits,
            pending_theory,
            requests,
            extensions,
            explain_buf,
            theory_phase_hint,
            theory_decision_hint,
            fast_glue,
            slow_glue,
            decision_rate,
            conflict_decisions,
            reason_bump_delay,
            reason_bump_interval,
            reluctant,
            last_restart,
            ticks,
            mode_start_ticks,
            mode_ticks,
            mode_unit,
            next_reduce,
            next_rephase,
            rephase_policy,
            walks,
            walk_last_ticks,
            walk_ticks,
            walk_workspace,
            next_poll_conflicts,
            next_poll_propagations,
            simplified_units,
            assumptions,
            failed,
            model,
            unknown,
            ok,
            stats,
        } = detached.storage;
        let solver = Solver {
            certificate,
            proof_clauses,
            certificate_pending,
            theory,
            values,
            levels,
            reasons,
            trail,
            trail_lim,
            qhead,
            theory_head,
            arena,
            artifacts,
            retained,
            local_artifact,
            assumption_artifact,
            watches,
            bins,
            units,
            originals,
            learnts,
            explanations,
            dirty,
            is_dirty,
            scores,
            vmtf,
            excluded_decisions,
            phases,
            stable,
            evsids,
            focused_vmtf,
            seen,
            analyzed,
            minimized,
            learnt,
            noted: Vec::new(),
            minimize_stack,
            level_stamp,
            stamp,
            conflict_lits,
            clause_buf,
            lemma_buf,
            reduce_buf,
            is_theory,
            #[cfg(any(test, feature = "certify"))]
            retired_variables,
            frozen,
            has_theory_vars,
            theory_lits,
            pending_theory,
            requests,
            extensions,
            explain_buf,
            theory_phase_hint,
            theory_decision_hint,
            fast_glue,
            slow_glue,
            decision_rate,
            conflict_decisions,
            reason_bump_delay,
            reason_bump_interval,
            reluctant,
            last_restart,
            ticks,
            mode_start_ticks,
            mode_ticks,
            mode_unit,
            next_reduce,
            next_rephase,
            rephase_policy,
            walks,
            walk_last_ticks,
            walk_ticks,
            walk_workspace,
            next_poll_conflicts,
            next_poll_propagations,
            simplified_units,
            assumptions,
            #[cfg(any(test, feature = "certify"))]
            assumption_floor: false,
            failed,
            model,
            unknown,
            ok,
            stats,
        };
        let mut solver = MoveGuard::new(solver, original_control, solver_dispose);
        solver.reset_retained_bindings();
        let result = control.poll().map_err(|reason| {
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)).into()
        });
        solver.record(result)?;
        Ok(AttachedRetainedSolver {
            control: detached.control,
            solver: solver.take(),
            preflight: detached.preflight,
            replay_revision: None,
        })
    }
}

macro_rules! retained_replay_access {
    ($state:ident) => {
        #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
        impl<T: AttachmentTheory, C: AttachmentSink> $state<'_, T, C> {
            fn checked_replay_result<R, E>(&mut self, result: Result<R, E>) -> Result<R, E> {
                if C::CHECK_TRANSIENT && result.is_err() {
                    self.solver.ok = false;
                    self.solver.certificate.revoke_retained_authority();
                }
                result
            }

            pub(crate) fn preflight_transaction(&self) -> &super::retained::RetainedCheckId {
                &self.preflight.transaction
            }
            pub(crate) fn checked_selector_view(
                &mut self,
                snapshot: &QuerySnapshot,
            ) -> Result<super::retained::CheckedSelectorView, ArtifactError> {
                let result = self
                    .solver
                    .checked_selector_view(snapshot, &self.preflight.transaction);
                self.checked_replay_result(result)
            }
            pub(crate) fn bind_certificate_map(
                &mut self,
                snapshot: &QuerySnapshot,
            ) -> Result<(), C::Error> {
                let result = (|| {
                    let view = self.checked_selector_view(snapshot)?;
                    self.solver.certificate.bind_retained_map(view)
                })();
                self.checked_replay_result(result)
            }
            pub(crate) fn refresh_certificate_map(
                &mut self,
                snapshot: &QuerySnapshot,
            ) -> Result<(), C::Error> {
                let result = (|| {
                    let view = self.checked_selector_view(snapshot)?;
                    self.solver.certificate.refresh_retained_map(view)
                })();
                self.checked_replay_result(result)
            }
            pub(crate) fn schedule_certificate_variable(
                &mut self,
                variable: Var,
            ) -> Result<u32, C::Error> {
                let result = (|| {
                    self.solver
                        .certificate
                        .check_projection_issuer(Some(&self.preflight.transaction))
                        .map_err(C::certificate_error)?;
                    self.solver.certificate.schedule_retained_variable(variable)
                })();
                self.checked_replay_result(result)
            }
            pub(crate) fn recapture_context<R>(
                &mut self,
                operation: impl FnOnce(
                    &mut C,
                    ArtifactId,
                    &super::super::artifact::ArtifactRegistry,
                ) -> Result<R, RetainedTransportError<C::Failure>>,
            ) -> Result<R, RetainedTransportError<C::Failure>> {
                let result = (|| {
                    self.solver.transport_health_with_failure(
                        self.control,
                        self.solver.certificate.attachment_latched_failure(),
                    )?;
                    let actual = self
                        .solver
                        .artifacts
                        .require_local_context(self.solver.local_artifact)
                        .map_err(|error| {
                            RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
                        })?;
                    operation(&mut self.solver.certificate, actual, &self.solver.artifacts)
                })();
                self.checked_replay_result(result)
            }

            pub(crate) fn certificate(&mut self) -> &mut C {
                &mut self.solver.certificate
            }
            pub(crate) fn checked_occurrences<'storage>(
                &'storage mut self,
                snapshot: &'storage QuerySnapshot,
            ) -> Result<
                super::retained::CheckedOccurrenceSnapshot<'storage, C>,
                CheckedExecutionError<C::Failure>,
            > {
                if let Err(error) = self.solver.transport_health_with_failure(
                    self.control,
                    self.solver.certificate.attachment_latched_failure(),
                ) {
                    self.solver.ok = false;
                    if C::CHECK_TRANSIENT {
                        self.solver.certificate.revoke_retained_authority();
                    }
                    return Err(error.into());
                }
                let census = self
                    .solver
                    .checked_occurrences(snapshot, &self.preflight.transaction, self.control)
                    .map_err(CheckedExecutionError::from)?;
                self.replay_revision = Some(census.revision());
                Ok(census)
            }
            pub(crate) fn bind_checked_raw_emission(
                &mut self,
                snapshot: &QuerySnapshot,
                raw: &[Lit],
                artifact: ArtifactId,
            ) -> Result<super::retained::CheckedRawEmission, ArtifactError> {
                let result = self.solver.bind_checked_raw_emission(
                    snapshot,
                    &self.preflight.transaction,
                    raw,
                    artifact,
                );
                self.checked_replay_result(result)
            }
            pub(crate) fn add_checked_raw_emission(
                &mut self,
                _snapshot: &QuerySnapshot,
                _emission: super::retained::CheckedRawEmission,
            ) -> Result<bool, RetainedTransportError<C::Failure>> {
                let result = self
                    .solver
                    .transport_health_with_failure(
                        self.control,
                        self.solver.certificate.attachment_latched_failure(),
                    )
                    .and_then(|()| {
                        Err(RetainedPreparationError::Aborted(RetainedAbort::FailedOwner).into())
                    });
                self.checked_replay_result(result)
            }

            #[cfg(test)]
            pub(crate) fn set_recapture_context_for_test(&mut self, id: ArtifactId) {
                self.solver.local_artifact =
                    self.solver.artifacts.require_local_context(id).unwrap();
            }

            #[cfg(test)]
            pub(crate) fn compatibility_after_difference_for_test(
                &self,
                capture: &crate::engine::encode::structural_capture::StructuralCapture,
                snapshot: &QuerySnapshot,
                control: &CheckControl,
            ) {
                crate::engine::encode::note_compatibility_retry_for_test();
                let result = self
                    .solver
                    .preview_compatibility_seed(snapshot, control, &[])
                    .and_then(|seed| {
                        crate::engine::encode::replay_plan::ReplayPlan::from_survivors(
                            capture,
                            snapshot,
                            control,
                            &seed.projection,
                            seed.survivors
                                .iter()
                                .map(|(source, emission, administrative)| {
                                    (*source, emission, *administrative)
                                }),
                            |id| self.solver.artifacts.contains(id),
                        )
                    });
                let records = result.expect("actual second compatibility failed").records;
                eprintln!("POST-DIFFERENCE COMPATIBILITY accepted records: {records:?}");
            }

            #[cfg(test)]
            pub(crate) fn reorder_arena_roots_for_test(&mut self) {
                assert!(self.solver.originals.len() >= 2);
                self.solver.originals.swap(0, 1);
            }

            #[cfg(test)]
            pub(crate) fn mutate_sealed_storage_for_test(&mut self, field: usize) {
                let solver = &mut self.solver;
                let before = solver.consumers_for_test();
                if field == 2 {
                    solver.collect_garbage();
                    let after = solver.consumers_for_test();
                    let stable = |rows: &[super::observe::Consumer]| {
                        let mut bodies: Vec<_> = rows
                            .iter()
                            .map(|row| (row.artifact.raw(), row.lits.clone()))
                            .collect();
                        bodies.sort();
                        bodies
                    };
                    assert_eq!(stable(&before), stable(&after));
                    assert_ne!(before, after, "compaction did not relocate storage");
                    return;
                }
                let slot = solver
                    .originals
                    .iter()
                    .position(|&reference| {
                        !solver.arena.is_deleted(reference)
                            && !solver.is_locked(reference)
                            && solver.arena.lits(reference).len() >= 3
                    })
                    .expect("unlocked original long clause absent");
                let reference = solver.originals[slot];
                let body = solver.arena.lits(reference).to_vec();
                let artifact = solver.arena.artifact(reference);
                match field {
                    0 => {
                        let tail = body.len() - 1;
                        solver.arena.data[reference as usize + super::clause::HEADER + tail] =
                            !body[tail];
                        assert_ne!(solver.arena.lits(reference), body);
                    }
                    1 => {
                        solver.delete_clause(reference);
                        solver.flush_dirty_watches();
                        solver.originals.remove(slot);
                        let after = solver.consumers_for_test();
                        assert!(after.len() < before.len());
                        assert!(!after.iter().any(|row| row.location.0 == "original"
                            && row.location.1 == reference as usize));
                    }
                    3 => {
                        let replacement =
                            solver
                                .arena
                                .alloc(&body, super::clause::Kind::Original, 0, artifact);
                        assert_ne!(replacement, reference);
                        solver.delete_clause(reference);
                        solver.originals[slot] = replacement;
                        solver.flush_dirty_watches();
                        for (lit, blocker) in [(body[0], body[1]), (body[1], body[0])] {
                            solver.watches[lit.index()].push(super::propagate::Watcher {
                                blocker,
                                cref: replacement,
                            });
                        }
                        assert_eq!(solver.arena.lits(replacement), body);
                        assert_eq!(solver.arena.artifact(replacement), artifact);
                    }
                    _ => unreachable!(),
                }
            }

            #[cfg(test)]
            pub(crate) fn change_replay_body_for_test(&mut self) {
                let reference = self.solver.originals[0];
                assert_eq!(self.solver.arena.lits(reference).len(), 3);
                self.solver.arena.data[reference as usize + super::clause::HEADER + 2] =
                    Var(2).neg();
            }

            #[cfg(test)]
            pub(crate) fn append_replay_clause_for_test(&mut self, artifact: ArtifactId) {
                let body = self.solver.arena.lits(self.solver.originals[0]).to_vec();
                self.solver
                    .add_clause_with_artifact(&body, artifact)
                    .unwrap();
            }

            #[cfg(test)]
            pub(crate) fn admit_replay_artifact_for_test(
                &mut self,
                snapshot: &QuerySnapshot,
                metadata: &super::super::artifact::ArtifactMeta,
            ) -> ArtifactId {
                self.solver
                    .artifacts
                    .admit(metadata.clone(), snapshot)
                    .unwrap()
            }

            #[cfg(test)]
            pub(crate) fn remove_replay_artifact_for_test(&mut self, artifact: ArtifactId) {
                self.solver.artifacts.remove_entry_for_test(artifact);
            }

            #[cfg(test)]
            pub(crate) fn replay_storage_for_test(&self) -> ReplayStorage {
                self.solver.replay_storage_for_test()
            }
        }
    };
}
retained_replay_access!(AttachedRetainedSolver);
retained_replay_access!(PurgedRetainedSolver);

impl<'check, T: AttachmentTheory, C: AttachmentSink> AttachedRetainedSolver<'check, T, C> {
    #[cfg(test)]
    pub(crate) fn corrupt_survivor_census_for_test(&mut self) {
        self.preflight.corrupt_survivor_census_for_test();
    }

    pub(crate) fn purge_checked(
        self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        retain: impl FnOnce(
            &crate::engine::artifact::ArtifactRetirement,
        ) -> Result<Vec<ArtifactId>, ArtifactInspectionError>,
    ) -> Result<PurgedRetainedSolver<'check, T, C>, CheckedExecutionError<C::Failure>> {
        self.purge(snapshot, control, retain)
            .map_err(CheckedExecutionError::from)
    }

    pub(crate) fn purge(
        self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        retain: impl FnOnce(
            &crate::engine::artifact::ArtifactRetirement,
        ) -> Result<Vec<ArtifactId>, ArtifactInspectionError>,
    ) -> Result<PurgedRetainedSolver<'check, T, C>, RetainedTransportError<C::Failure>> {
        self.purge_with_disposal(snapshot, control, retain, |payload, _, _| drop(payload))
    }

    pub(crate) fn purge_with_disposal(
        self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        retain: impl FnOnce(
            &crate::engine::artifact::ArtifactRetirement,
        ) -> Result<Vec<ArtifactId>, ArtifactInspectionError>,
        dispose: impl FnOnce(Solver<T, C>, &CheckControl, Option<RetainedTransportError<C::Failure>>),
    ) -> Result<PurgedRetainedSolver<'check, T, C>, RetainedTransportError<C::Failure>> {
        let original_control = self.control;
        let preflight = self.preflight;
        let mut solver = MoveGuard::new(self.solver, original_control, dispose);
        let result = (|| {
            solver.transport_health(original_control)?;
            if !std::ptr::eq(original_control, control) {
                return Err(RetainedPreparationError::Rejected(
                    crate::engine::retained::ReuseRejection::InvalidTransaction,
                )
                .into());
            }
            if !preflight.transaction.capture.same_capture(snapshot) || !snapshot.scope().is_live()
            {
                return Err(RetainedPreparationError::Rejected(
                    crate::engine::retained::ReuseRejection::InvalidTransaction,
                )
                .into());
            }
            solver.purge_retained_preflight(snapshot, &preflight, control, retain)?;
            Ok(())
        })();
        solver
            .record(result)
            .map_err(|error: RetainedTransportError<C::Failure>| {
                error.consumed(C::CHECK_TRANSIENT)
            })?;
        Ok(PurgedRetainedSolver {
            control: original_control,
            solver: solver.take(),
            preflight,
            replay_revision: None,
            #[cfg(test)]
            after_retirement: None,
            #[cfg(test)]
            before_retirement: None,
        })
    }
}

impl<'check, T: AttachmentTheory, C: AttachmentSink> PurgedRetainedSolver<'check, T, C> {
    #[cfg(test)]
    pub(crate) fn solver_mut_for_store_deletion_test(&mut self) -> &mut Solver<T, C> {
        &mut self.solver
    }
    #[cfg(test)]
    pub(crate) fn before_retirement_for_test(
        &mut self,
        hook: impl FnOnce(&mut Solver<T, C>) + 'check,
    ) {
        self.before_retirement = Some(Box::new(hook));
    }

    #[cfg(test)]
    pub(crate) fn after_retirement_for_test(
        &mut self,
        hook: impl FnOnce(&mut Solver<T, C>) + 'check,
    ) {
        self.after_retirement = Some(Box::new(hook));
    }

    pub(crate) fn retire_after_replay(
        self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        completion: super::retained::RetirementCompletion,
    ) -> CheckedRetiredCheckResult<T, C> {
        self.retire_with_disposal(snapshot, control, completion, |payload, _, _| drop(payload))
    }

    pub(crate) fn retire_with_disposal(
        self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        completion: super::retained::RetirementCompletion,
        dispose: impl FnOnce(Solver<T, C>, &CheckControl, Option<CheckedExecutionError<C::Failure>>),
    ) -> CheckedRetiredCheckResult<T, C> {
        let original_control = self.control;
        let preflight = self.preflight;
        let replay_revision = self.replay_revision;
        #[cfg(test)]
        let mut before_retirement = self.before_retirement;
        #[cfg(test)]
        let mut after_retirement = self.after_retirement;
        let mut solver = MoveGuard::new(self.solver, original_control, dispose);
        let result = (|| {
            solver
                .transport_health(original_control)
                .map_err(CheckedExecutionError::from)?;
            if !C::CHECK_TRANSIENT
                || !std::ptr::eq(original_control, control)
                || !preflight.transaction.capture.same_capture(snapshot)
                || !snapshot.scope().is_live()
                || !replay_revision
                    .as_ref()
                    .is_some_and(|revision| std::sync::Arc::ptr_eq(revision, completion.revision()))
            {
                return Err(CheckedExecutionError::FailedOwner);
            }
            #[cfg(any(test, feature = "certify"))]
            let seed;
            {
                let mut census = solver
                    .checked_occurrences(snapshot, &preflight.transaction, control)
                    .map_err(CheckedExecutionError::from)?;
                let validation = completion.validate(&mut census);
                #[cfg(test)]
                crate::engine::encode::observe_retirement_issuer_failure_for_test(
                    census.certificate().attachment_latched_failure().is_some(),
                );
                validation.map_err(CheckedExecutionError::from)?;
                #[cfg(any(test, feature = "certify"))]
                {
                    seed = census
                        .into_occurrence_seed()
                        .map_err(CheckedExecutionError::from)?;
                }
            }
            #[cfg(any(test, feature = "certify"))]
            solver.install_occurrence_seed(seed);
            let transaction = preflight.transaction.clone();
            #[cfg(test)]
            if let Some(hook) = before_retirement.take() {
                hook(&mut solver);
            }
            #[cfg(test)]
            {
                use crate::engine::encode::{
                    continuation_fault as hit_fault, ContinuationFault as Fault,
                };
                if hit_fault(Fault::RetirementTransition) {
                    solver.invalidate_retained_owner_for_test();
                }
            }
            #[cfg(test)]
            let forced_query = crate::engine::encode::continuation_fault(
                crate::engine::encode::ContinuationFault::RetirementConflict,
            )
            .then(|| solver.force_retiring_query_conflict_for_test());
            let continued = solver
                .continue_retained_preflight(snapshot, &transaction, preflight, control)
                .map(|prepared| prepared.activation.to_vec());
            #[cfg(test)]
            if let Some(query) = forced_query {
                crate::engine::encode::observe_retirement_conflict_for_test(query, !solver.ok);
            }
            #[cfg(test)]
            if let Some(hook) = after_retirement.take() {
                hook(&mut solver);
            }
            #[cfg(test)]
            if crate::engine::encode::continuation_fault(
                crate::engine::encode::ContinuationFault::RetirementLatchedStop,
            ) {
                assert!(matches!(
                    continued,
                    Err(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                        ArtifactError::InvalidRetainedContext
                    )))
                ));
                assert_eq!(control.poll(), Ok(()));
                assert_eq!(
                    solver.certificate.attachment_stop(),
                    Some(crate::check_control::StopReason::Cancelled)
                );
            }
            if let Some(error) = solver
                .certificate
                .attachment_latched_failure()
                .or(solver.certificate_pending)
            {
                return Err(CheckedExecutionError::Certificate(error));
            }
            if let Some(reason) = solver.certificate.attachment_stop() {
                return Err(CheckedExecutionError::Stopped(reason));
            }
            let activation = continued.map_err(CheckedExecutionError::from)?;
            solver
                .transport_health(control)
                .map_err(CheckedExecutionError::from)?;
            let view = solver
                .checked_selector_view(snapshot, &transaction)
                .map_err(CheckedExecutionError::Artifact)?;
            solver
                .certificate
                .refresh_retained_map(view)
                .map_err(|error| {
                    use super::certificate::ConsumptionError;
                    match error.into() {
                        ConsumptionError::Artifact(error) => CheckedExecutionError::Artifact(error),
                        ConsumptionError::Certificate(error) => {
                            CheckedExecutionError::Certificate(error)
                        }
                        ConsumptionError::Callback(_) => CheckedExecutionError::FailedOwner,
                    }
                })?;
            Ok(activation)
        })();
        let activation = solver.record(result)?;
        Ok((solver.take(), activation))
    }

    pub(crate) fn finish_disabled(
        mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> RetiredCheckResult<T, C> {
        self.solver.transport_health(self.control)?;
        if !std::ptr::eq(self.control, control) {
            return Err(consumed_preparation(
                RetainedPreparationError::Rejected(
                    crate::engine::retained::ReuseRejection::InvalidTransaction,
                ),
                C::CHECK_TRANSIENT,
            )
            .into());
        }
        if !self.preflight.transaction.capture.same_capture(snapshot) || !snapshot.scope().is_live()
        {
            return Err(consumed_preparation(
                RetainedPreparationError::Rejected(
                    crate::engine::retained::ReuseRejection::InvalidTransaction,
                ),
                C::CHECK_TRANSIENT,
            )
            .into());
        }
        let transaction = self.preflight.transaction.clone();
        let activation = self
            .solver
            .complete_retained_preflight(snapshot, &transaction, self.preflight, control)?
            .activation
            .to_vec();
        Ok((self.solver, activation))
    }
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(crate) fn dispose_owned<T: Send + 'static, E: Send + 'static>(
    payload: T,
    control: &CheckControl,
    cause: Option<E>,
) {
    #[cfg(test)]
    let cause = DisposalCauseProbe {
        cause,
        events: DISPOSAL_CAUSES.with(|events| events.borrow().clone()),
    };
    let deferred = control.poll().is_err();
    #[cfg(test)]
    DISPOSAL_PATHS.with(|paths| paths.borrow_mut().push(deferred));
    if deferred {
        crate::check_control::defer_drop((payload, cause));
    } else {
        drop((payload, cause));
    }
}

#[cfg(test)]
pub(crate) type CauseEvents = std::sync::Arc<std::sync::Mutex<Vec<String>>>;

#[cfg(test)]
struct DisposalCauseProbe<E: 'static> {
    cause: Option<E>,
    events: Option<CauseEvents>,
}

#[cfg(test)]
impl<E: 'static> Drop for DisposalCauseProbe<E> {
    fn drop(&mut self) {
        if let (Some(cause), Some(events)) = (&self.cause, &self.events) {
            let cause = cause as &dyn std::any::Any;
            type Failure = crate::certify::TransientCertificateFailure;
            let text = if let Some(cause) = cause.downcast_ref::<RetainedTransportError<Failure>>()
            {
                format!("{cause:?}")
            } else if let Some(cause) = cause.downcast_ref::<CheckedExecutionError<Failure>>() {
                format!("{cause:?}")
            } else {
                std::any::type_name::<E>().to_owned()
            };
            events.lock().unwrap().push(text);
        }
    }
}

#[cfg(test)]
std::thread_local! {
    pub(crate) static DISPOSAL_CAUSES: std::cell::RefCell<Option<CauseEvents>> = const { std::cell::RefCell::new(None) };
    pub(crate) static TRANSPORT_MOVES: std::cell::RefCell<(usize, usize)> = const { std::cell::RefCell::new((0, 0)) };
    pub(crate) static DISPOSAL_PATHS: std::cell::RefCell<Vec<bool>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
#[allow(private_bounds)]
impl<T: AttachmentTheory, C: AttachmentSink> Solver<T, C> {
    pub(crate) fn recapture_retired_context<R>(
        &mut self,
        control: &CheckControl,
        operation: impl FnOnce(
            &mut C,
            ArtifactId,
            &ArtifactRegistry,
        ) -> Result<R, RetainedTransportError<C::Failure>>,
    ) -> Result<R, RetainedTransportError<C::Failure>> {
        let result = (|| {
            self.transport_health_with_failure(
                control,
                self.certificate.attachment_latched_failure(),
            )?;
            let actual = self
                .artifacts
                .require_local_context(self.local_artifact)
                .map_err(|error| {
                    RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
                })?;
            operation(&mut self.certificate, actual, &self.artifacts)
        })();
        if result.is_err() {
            self.ok = false;
            self.certificate.revoke_retained_authority();
        }
        result
    }
    pub(crate) fn dispose_checked_storage<E: Send + 'static>(
        mut self,
        control: &CheckControl,
        cause: Option<E>,
    ) where
        T: Send + 'static,
        C::ProofClauses: Send + 'static,
        C::Failure: Send + 'static,
        T::IncompleteReason: Send + 'static,
    {
        self.ok = false;
        self.certificate.revoke_retained_authority();
        let (storage, mut certificate) = self.split_owned_storage();
        certificate.select_retained_disposal(control.poll().is_err());
        dispose_owned(storage, control, cause);
        drop(certificate);
    }
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
impl<T: AttachmentTheory + Send + 'static, F: Send + 'static, P: Send + 'static, E>
    DetachedRetainedSolver<'_, T, F, P, E>
where
    T::IncompleteReason: Send + 'static,
{
    pub(crate) fn dispose_checked_storage<R: Send + 'static>(
        self,
        control: &CheckControl,
        cause: Option<R>,
    ) {
        dispose_owned((self.storage, self.preflight), control, cause);
    }
}

macro_rules! checked_disposal {
    ($state:ident) => {
        #[cfg(any(test, feature = "certify"))]
        #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
        impl<T: AttachmentTheory + Send + 'static, C: AttachmentSink> $state<'_, T, C>
        where
            C::ProofClauses: Send + 'static,
            C::Failure: Send + 'static,
            T::IncompleteReason: Send + 'static,
        {
            pub(crate) fn dispose_checked_storage<E: Send + 'static>(
                self,
                control: &CheckControl,
                cause: Option<E>,
            ) {
                self.solver.dispose_checked_storage(control, cause);
                dispose_owned(self.preflight, control, None::<()>);
            }
        }
    };
}
checked_disposal!(AttachedRetainedSolver);
checked_disposal!(PurgedRetainedSolver);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::{
        CertificateError, TransientCertificateFailure, TransientCertificateSink, TransientEvidence,
    };
    use crate::engine::theory::{FinalCheck, TheoryCtx};
    use crate::query::{CancellationToken, CheckLimits};
    use crate::session::Session;
    use std::cell::Cell;
    use std::convert::Infallible;
    use std::rc::Rc;

    std::thread_local! { static RESET_UNWIND: Cell<usize> = const { Cell::new(0) }; }
    std::thread_local! { static RESET_CANCEL: std::cell::RefCell<Option<(usize, CancellationToken)>> = const { std::cell::RefCell::new(None) }; }
    struct DropTheory(Rc<Cell<usize>>);
    impl AttachmentTheory for DropTheory {
        fn reset_certificate_bindings(&mut self) {
            RESET_CANCEL.with(|state| {
                if let Some((remaining, token)) = state.borrow_mut().as_mut() {
                    *remaining -= 1;
                    if *remaining == 0 {
                        token.cancel();
                    }
                }
            });
            RESET_UNWIND.with(|remaining| {
                let n = remaining.get();
                if n > 0 {
                    remaining.set(n - 1);
                    if n == 1 {
                        panic!("attachment unwind");
                    }
                }
            });
        }
    }
    impl Drop for DropTheory {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    impl Theory for DropTheory {
        const HAS_EXTENSIONS: bool = true;
        type IncompleteReason = Infallible;
        fn push_level(&mut self) {}
        fn pop_levels(&mut self, _: u32) {}
        fn assert_lits(&mut self, _: &[Lit], _: &mut TheoryCtx<'_>) {}
        fn final_check(&mut self, _: &mut TheoryCtx<'_>) -> FinalCheck<Infallible> {
            FinalCheck::Done
        }
        fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {
            unreachable!()
        }
    }

    struct Probe<'a, P> {
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        failure: Option<TransientCertificateFailure>,
        stopped: Option<crate::check_control::StopReason>,
        revoked: bool,
        policy: std::marker::PhantomData<P>,
    }
    impl<'a, P> Probe<'a, P> {
        fn new(snapshot: &'a QuerySnapshot, control: &'a CheckControl) -> Self {
            Self {
                snapshot,
                control,
                failure: None,
                stopped: None,
                revoked: false,
                policy: std::marker::PhantomData,
            }
        }
    }
    impl<P: certificate::ProofPolicy> certificate::ProofPolicy for Probe<'_, P> {
        type ProofClauses = P::ProofClauses;
    }
    impl<P> TransientCertificateSink for Probe<'_, P> {
        type Failure = TransientCertificateFailure;
        const CHECK_TRANSIENT: bool = true;
        fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
            self.failure
                .or(self
                    .revoked
                    .then_some(TransientCertificateFailure::MISSING_PAYLOAD))
                .map_or(Ok(()), Err)
        }
    }
    impl<P: certificate::ProofPolicy> AttachmentSink for Probe<'_, P> {
        fn revoke_retained_authority(&mut self) {
            self.revoked = true;
        }
        fn attachment_failure(&self) -> Option<Self::Failure> {
            self.failure.or((self.stopped.is_none() && self.revoked)
                .then_some(TransientCertificateFailure::MISSING_PAYLOAD))
        }
        fn attachment_stop(&self) -> Option<crate::check_control::StopReason> {
            self.stopped
        }
        fn attachment_matches(&self, snapshot: &QuerySnapshot, control: &CheckControl) -> bool {
            self.snapshot.capture_identity().same_capture(snapshot)
                && std::ptr::eq(self.control, control)
        }
    }

    fn snapshot() -> QuerySnapshot {
        Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap()
    }

    #[test]
    fn retained_semantic_preflight_without_capture_skips_stopped_occurrence_walk() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let mut solver = Solver::new(crate::engine::theory::NoTheory);
        let a = solver.new_var();
        let b = solver.new_var();
        solver.add_clause(&[a.pos(), b.pos()]);
        let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
        let mut preflight = solver
            .preflight_retained_transaction(&snapshot, &transaction, &control, &[])
            .unwrap();
        let cancel = CancellationToken::new();
        cancel.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancel),
            ..CheckLimits::default()
        });
        let before = solver.preview_readback_for_test();
        solver
            .select_semantic_retirement_preflight(&snapshot, &stopped, &mut preflight)
            .unwrap();
        assert!(solver.preview_readback_for_test() == before);
    }

    #[test]
    fn retained_unmapped_attachment_hooks_reject_checked_consumption() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let mut solver = Solver::new(crate::engine::theory::NoTheory);
        let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
        solver
            .prepare_retained_transaction(&snapshot, &transaction, &control)
            .unwrap();
        let view = solver
            .checked_selector_view(&snapshot, &transaction)
            .unwrap();
        let mut probe = Probe::<certificate::NoLrat>::new(&snapshot, &control);
        assert!(probe.bind_retained_map(view.clone()).is_err());
        assert!(probe.refresh_retained_map(view.clone()).is_err());
        assert!(probe.schedule_retained_variable(Var(0)).is_err());
        assert!(probe.check_retained_raw(&view, &[], &[]).is_err());
        assert!(DisabledCertificateSink
            .check_retained_raw(&view, &[], &[])
            .is_ok());
    }

    #[test]
    fn retained_checked_failures_keep_type_and_drop_owner() {
        use crate::certify::CertificateIncomplete;
        for failure in [
            TransientCertificateFailure::rejected(CertificateError::BindingMismatch),
            TransientCertificateFailure::incomplete(CertificateIncomplete::CertificationDisabled),
            TransientCertificateFailure::MISSING_PAYLOAD,
        ] {
            for site in 0..3 {
                let snapshot = snapshot();
                let live = CheckControl::new(&CheckLimits::default());
                let cancel = CancellationToken::new();
                cancel.cancel();
                let stopped = CheckControl::new(&CheckLimits {
                    cancellation: Some(cancel),
                    ..CheckLimits::default()
                });
                let drops = Rc::new(Cell::new(0));
                let mut solver = Solver::new_with_certificate(
                    DropTheory(drops.clone()),
                    Probe::<certificate::NoLrat>::new(&snapshot, &live),
                );
                match site {
                    0 => solver.certificate.failure = Some(failure),
                    1 => solver.certificate_pending = Some(failure),
                    2 => solver.unknown = Some(SolveUnknown::Certificate(failure)),
                    _ => unreachable!(),
                }
                solver.artifacts.quarantine(ArtifactError::SuspectLedger);
                assert!(
                    matches!(solver.detach_retained_for_check(&snapshot, &stopped, &[]), Err(RetainedTransportError::Certificate(error)) if error == failure)
                );
                assert_eq!(drops.get(), 1);
            }
        }
    }

    #[test]
    fn retained_checked_attach_failure_precedes_stop_and_drops_storage() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let drops = Rc::new(Cell::new(0));
        let solver = Solver::new_with_certificate(
            DropTheory(drops.clone()),
            Probe::<certificate::NoLrat>::new(&snapshot, &control),
        );
        let (detached, old) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let _ = old;
        let cancel = CancellationToken::new();
        cancel.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancel),
            ..CheckLimits::default()
        });
        let failure = TransientCertificateFailure::MISSING_PAYLOAD;
        let mut sink = Probe::<certificate::NoLrat>::new(&snapshot, &stopped);
        sink.failure = Some(failure);
        assert!(
            matches!(detached.attach(sink, &snapshot, &stopped), Err(RetainedTransportError::Certificate(error)) if error == failure)
        );
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn retained_checked_new_sink_stop_disposes_storage() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let drops = Rc::new(Cell::new(0));
        let solver = Solver::new_with_certificate(
            DropTheory(drops.clone()),
            Probe::<certificate::NoLrat>::new(&snapshot, &control),
        );
        let (detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let mut sink = Probe::<certificate::NoLrat>::new(&snapshot, &control);
        sink.stopped = Some(crate::check_control::StopReason::Cancelled);
        assert!(matches!(
            detached.attach(sink, &snapshot, &control),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    crate::check_control::StopReason::Cancelled
                ))
            ))
        ));
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn retained_checked_attachment_keeps_allocations_and_fences_retirement() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let drops = Rc::new(Cell::new(0));
        let mut solver = Solver::new_with_certificate(
            DropTheory(drops.clone()),
            Probe::<certificate::NoLrat>::new(&snapshot, &control),
        );
        let a = solver.new_var();
        let b = solver.new_var();
        solver.add_clause(&[a.pos(), b.pos()]);
        let values = solver.values.as_ptr();
        let bins = solver.bins.as_ptr();
        let stats = solver.stats.clone();
        let (detached, old) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let token = detached.preflight.transaction.clone();
        let _ = old;
        let attached = detached
            .attach(
                Probe::<certificate::NoLrat>::new(&snapshot, &control),
                &snapshot,
                &control,
            )
            .unwrap();
        assert_eq!(attached.solver.values.as_ptr(), values);
        assert_eq!(attached.solver.bins.as_ptr(), bins);
        assert_eq!(
            (
                attached.solver.stats.conflicts,
                attached.solver.stats.decisions
            ),
            (stats.conflicts, stats.decisions)
        );
        assert!(attached.preflight.transaction.same_transaction(&token));
        assert_eq!(std::mem::size_of_val(&attached.solver.proof_clauses), 0);
        let purged = attached
            .purge(&snapshot, &control, |_| Ok(Vec::new()))
            .unwrap();
        assert!(purged.solver.retained_query_for_test().is_none());
        assert_eq!(purged.solver.num_vars(), 2);
        assert!(matches!(
            purged.finish_disabled(&snapshot, &control),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        ));
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn retained_checked_attachment_rejects_foreign_capture_and_control() {
        for corrupt_control in [false, true] {
            let snapshot = snapshot();
            let alien = self::snapshot();
            let control = CheckControl::new(&CheckLimits::default());
            let other = CheckControl::new(&CheckLimits::default());
            let drops = Rc::new(Cell::new(0));
            let solver = Solver::new_with_certificate(
                DropTheory(drops.clone()),
                Probe::<certificate::NoLrat>::new(&snapshot, &control),
            );
            let (detached, old) = solver
                .detach_retained_for_check(&snapshot, &control, &[])
                .unwrap();
            let _ = old;
            let sink = if corrupt_control {
                Probe::<certificate::NoLrat>::new(&snapshot, &other)
            } else {
                Probe::<certificate::NoLrat>::new(&alien, &control)
            };
            assert!(matches!(
                detached.attach(sink, &snapshot, &control),
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
                ))
            ));
            assert_eq!(drops.get(), 1);
        }
    }

    #[test]
    fn retained_attachment_rejects_replacement_control_and_capture_at_every_phase() {
        for stage in 0..3 {
            for alien_capture in [false, true] {
                let snapshot = snapshot();
                let alien = self::snapshot();
                let control = CheckControl::new(&CheckLimits::default());
                let other = CheckControl::new(&CheckLimits::default());
                let drops = Rc::new(Cell::new(0));
                let solver = Solver::new_with_certificate(
                    DropTheory(drops.clone()),
                    DisabledCertificateSink,
                );
                let (detached, _) = solver
                    .detach_retained_for_check(&snapshot, &control, &[])
                    .unwrap();
                let target = if alien_capture { &alien } else { &snapshot };
                let replacement = if alien_capture { &control } else { &other };
                let result = match stage {
                    0 => detached
                        .attach(DisabledCertificateSink, target, replacement)
                        .map(|_| ()),
                    1 => detached
                        .attach(DisabledCertificateSink, &snapshot, &control)
                        .unwrap()
                        .purge(target, replacement, |_| Ok(Vec::new()))
                        .map(|_| ()),
                    2 => detached
                        .attach(DisabledCertificateSink, &snapshot, &control)
                        .unwrap()
                        .purge(&snapshot, &control, |_| Ok(Vec::new()))
                        .unwrap()
                        .finish_disabled(target, replacement)
                        .map(|_| ()),
                    _ => unreachable!(),
                };
                assert!(matches!(
                    result,
                    Err(RetainedTransportError::Preparation(
                        RetainedPreparationError::Rejected(
                            crate::engine::retained::ReuseRejection::InvalidTransaction
                        )
                    ))
                ));
                assert_eq!(drops.get(), 1);
            }
        }
    }

    #[test]
    fn retained_attachment_cannot_replace_cancelled_transaction_control() {
        let snapshot = snapshot();
        let cancellation = CancellationToken::new();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation.clone()),
            ..CheckLimits::default()
        });
        let other = CheckControl::new(&CheckLimits::default());
        let solver = Solver::new(crate::engine::theory::NoTheory);
        let (detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        cancellation.cancel();
        assert!(matches!(
            detached.attach(DisabledCertificateSink, &snapshot, &other),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    crate::check_control::StopReason::Cancelled
                ))
            ))
        ));
    }

    #[test]
    fn retained_checked_attachment_rejects_policy_downgrade() {
        struct Silent;
        impl certificate::ProofPolicy for Silent {
            type ProofClauses = certificate::NoLrat;
        }
        impl TransientCertificateSink for Silent {
            type Failure = TransientCertificateFailure;
            const CHECK_TRANSIENT: bool = false;
            fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
                Ok(())
            }
        }
        impl AttachmentSink for Silent {
            fn revoke_retained_authority(&mut self) {}
            fn attachment_failure(&self) -> Option<Self::Failure> {
                None
            }
            fn attachment_matches(&self, _: &QuerySnapshot, _: &CheckControl) -> bool {
                true
            }
        }
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let drops = Rc::new(Cell::new(0));
        let solver = Solver::new_with_certificate(
            DropTheory(drops.clone()),
            Probe::<certificate::NoLrat>::new(&snapshot, &control),
        );
        let (detached, old) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let _ = old;
        assert!(matches!(
            detached.attach(Silent, &snapshot, &control),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        ));
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn retained_transport_health_disposes_failed_owners_before_attachment() {
        for fault in 0..4 {
            let snapshot = snapshot();
            let control = CheckControl::new(&CheckLimits::default());
            let drops = Rc::new(Cell::new(0));
            let mut solver = Solver::new_with_certificate(
                DropTheory(drops.clone()),
                Probe::<certificate::NoLrat>::new(&snapshot, &control),
            );
            match fault {
                0 => {
                    solver.artifacts.quarantine(ArtifactError::SuspectLedger);
                }
                1 => solver.ok = false,
                2 => solver.unknown = Some(SolveUnknown::NoProgress),
                3 => solver.set_extension_scope(&snapshot, &[]).unwrap(),
                _ => unreachable!(),
            }
            let expected = if fault == 0 {
                RetainedAbort::Artifact(ArtifactError::SuspectLedger)
            } else {
                RetainedAbort::FailedOwner
            };
            assert!(
                matches!(solver.detach_retained_for_check(&snapshot, &control, &[]), Err(RetainedTransportError::Preparation(RetainedPreparationError::Aborted(error))) if error == expected)
            );
            assert_eq!(drops.get(), 1);
        }
    }

    #[test]
    fn retained_full_transport_discards_previous_checker_receipts() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let mut solver = Solver::new_with_certificate(
            crate::engine::theory::NoTheory,
            Probe::<certificate::ProofIds>::new(&snapshot, &control),
        );
        let accepted = super::super::lrat::tests::accepted_unit();
        let id = solver
            .proof_clauses
            .insert(|| {
                (
                    vec![Lit(0)],
                    super::super::clause::Kind::Original,
                    ArtifactId::LOCAL,
                )
            })
            .unwrap();
        solver.proof_clauses.bind(Some(id), || Some(accepted));
        assert_eq!(solver.proof_clauses.accepted_id(id), Some(id));
        let (mut detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        assert_eq!(detached.storage.proof_clauses.accepted_id(id), None);
        assert_eq!(
            detached.storage.proof_clauses.schedule(&[Lit(0)], &[id], 1),
            Err(CertificateError::RupHintMissing)
        );
        let attached = detached
            .attach(
                Probe::<certificate::ProofIds>::new(&snapshot, &control),
                &snapshot,
                &control,
            )
            .unwrap();
        let purged = attached
            .purge(&snapshot, &control, |_| Ok(Vec::new()))
            .unwrap();
        assert!(matches!(
            purged.finish_disabled(&snapshot, &control),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        ));
    }

    #[test]
    fn retained_attachment_rejects_retired_scope_at_every_phase() {
        for stage in 0..3 {
            let mut session = Session::new();
            session.push(1).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let control = CheckControl::new(&CheckLimits::default());
            let drops = Rc::new(Cell::new(0));
            let solver =
                Solver::new_with_certificate(DropTheory(drops.clone()), DisabledCertificateSink);
            let (detached, _) = solver
                .detach_retained_for_check(&snapshot, &control, &[])
                .unwrap();
            let result = match stage {
                0 => {
                    session.pop(1).unwrap();
                    detached
                        .attach(DisabledCertificateSink, &snapshot, &control)
                        .map(|_| ())
                }
                1 => {
                    let attached = detached
                        .attach(DisabledCertificateSink, &snapshot, &control)
                        .unwrap();
                    session.pop(1).unwrap();
                    attached
                        .purge(&snapshot, &control, |_| Ok(Vec::new()))
                        .map(|_| ())
                }
                2 => {
                    let purged = detached
                        .attach(DisabledCertificateSink, &snapshot, &control)
                        .unwrap()
                        .purge(&snapshot, &control, |_| Ok(Vec::new()))
                        .unwrap();
                    session.pop(1).unwrap();
                    purged.finish_disabled(&snapshot, &control).map(|_| ())
                }
                _ => unreachable!(),
            };
            assert!(matches!(
                result,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(
                        crate::engine::retained::ReuseRejection::InvalidTransaction
                    )
                ))
            ));
            assert_eq!(drops.get(), 1);
        }
    }

    #[test]
    fn retained_attachment_reset_cancellation_cannot_escape_as_storage() {
        for stage in 1..=2 {
            let snapshot = snapshot();
            let token = CancellationToken::new();
            let control = CheckControl::new(&CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            });
            let drops = Rc::new(Cell::new(0));
            let solver =
                Solver::new_with_certificate(DropTheory(drops.clone()), DisabledCertificateSink);
            RESET_CANCEL.with(|state| *state.borrow_mut() = Some((stage, token)));
            let result = if stage == 1 {
                solver
                    .detach_retained_for_check(&snapshot, &control, &[])
                    .map(|_| ())
            } else {
                solver
                    .detach_retained_for_check(&snapshot, &control, &[])
                    .and_then(|(detached, _)| {
                        detached.attach(DisabledCertificateSink, &snapshot, &control)
                    })
                    .map(|_| ())
            };
            RESET_CANCEL.with(|state| *state.borrow_mut() = None);
            assert!(matches!(
                result,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                        crate::check_control::StopReason::Cancelled
                    ))
                ))
            ));
            assert_eq!(drops.get(), 1);
        }
    }

    #[test]
    fn retained_transport_artifact_failure_precedes_current_stop() {
        let token = CancellationToken::new();
        token.cancel();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        let mut solver = Solver::new(crate::engine::theory::NoTheory);
        solver.artifacts.quarantine(ArtifactError::SuspectLedger);
        assert!(matches!(
            solver.transport_health(&control),
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    ArtifactError::SuspectLedger
                ))
            ))
        ));
    }

    #[test]
    fn retained_checked_attachment_stop_unwind_sweep() {
        fn run(stop_at: Option<usize>, unwind: bool) -> (usize, bool) {
            let snapshot = snapshot();
            let polls = Rc::new(Cell::new(0));
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(std::time::Duration::from_secs(1)),
                    ..CheckLimits::default()
                },
                {
                    let polls = polls.clone();
                    move || {
                        let n = polls.get();
                        polls.set(n + 1);
                        std::time::Duration::from_secs(u64::from(stop_at.is_some_and(|at| n >= at)))
                    }
                },
            );
            let drops = Rc::new(Cell::new(0));
            let solver = Solver::new_with_certificate(
                DropTheory(drops.clone()),
                Probe::<certificate::NoLrat>::new(&snapshot, &control),
            );
            RESET_UNWIND.with(|remaining| remaining.set(if unwind { 2 } else { 0 }));
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let (detached, old) = solver.detach_retained_for_check(&snapshot, &control, &[])?;
                let _ = old;
                let attached = detached.attach(
                    Probe::<certificate::NoLrat>::new(&snapshot, &control),
                    &snapshot,
                    &control,
                )?;
                let purged = attached.purge(&snapshot, &control, |_| Ok(Vec::new()))?;
                drop(purged);
                Ok::<_, RetainedTransportError<TransientCertificateFailure>>(())
            }));
            assert_eq!(drops.get(), 1);
            let stopped = matches!(
                result,
                Ok(Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
                )))
            );
            if unwind {
                assert!(result.is_err());
            }
            (polls.get(), stopped)
        }
        let (polls, _) = run(None, false);
        assert!(polls > 10);
        for at in 1..polls {
            assert!(run(Some(at), false).1, "poll {at}/{polls}");
        }
        run(None, true);
    }

    #[test]
    fn retained_disabled_storage_transport_preserves_transaction_and_search() {
        let snapshot = snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let mut solver = Solver::new(crate::engine::theory::NoTheory);
        let a = solver.new_var();
        let b = solver.new_var();
        solver.add_clause(&[a.pos(), b.pos()]);
        let values = solver.values.as_ptr();
        let (detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let first = detached.preflight.transaction.clone();
        let attached = detached
            .attach(DisabledCertificateSink, &snapshot, &control)
            .unwrap();
        let purged = attached
            .purge(&snapshot, &control, |_| Ok(Vec::new()))
            .unwrap();
        let (mut solver, activation) = purged.finish_disabled(&snapshot, &control).unwrap();
        assert_eq!(solver.values.as_ptr(), values);
        assert_eq!(solver.solve(&activation, &mut || false), SolveResult::Sat);
        let (detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        assert!(!detached.preflight.transaction.same_transaction(&first));
        let attached = detached
            .attach(DisabledCertificateSink, &snapshot, &control)
            .unwrap();
        let purged = attached
            .purge(&snapshot, &control, |_| Ok(Vec::new()))
            .unwrap();
        assert_eq!(
            purged.solver.retained_query_for_test(),
            Some(activation.last().unwrap().var())
        );
        let (mut solver, activation) = purged.finish_disabled(&snapshot, &control).unwrap();
        assert_eq!(solver.solve(&activation, &mut || false), SolveResult::Sat);
    }
}
