use super::lrat::ClauseIds;
pub(crate) use super::lrat::{NoLrat, ProofIds};
use super::{propagate::Conflict, SolveUnknown, Solver, Step};
use crate::certify::{
    SatLiteral, TransientCertificateFailure, TransientCertificateSink, TransientEvidence,
    TransientPayload, TransientSite,
};
use crate::engine::artifact::ArtifactError;
use crate::engine::lit::Lit;
use crate::engine::theory::{CallbackError, Theory};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConsumptionError<F = TransientCertificateFailure, B = std::convert::Infallible> {
    Artifact(ArtifactError),
    Certificate(F),
    Callback(B),
}

impl<F, B> From<ArtifactError> for ConsumptionError<F, B> {
    fn from(error: ArtifactError) -> Self {
        Self::Artifact(error)
    }
}

impl<F> From<CallbackError> for ConsumptionError<F, CallbackError> {
    fn from(error: CallbackError) -> Self {
        Self::Callback(error)
    }
}

impl<F> From<ConsumptionError<F>> for ConsumptionError<F, CallbackError> {
    fn from(error: ConsumptionError<F>) -> Self {
        match error {
            ConsumptionError::Artifact(error) => Self::Artifact(error),
            ConsumptionError::Certificate(error) => Self::Certificate(error),
            ConsumptionError::Callback(error) => match error {},
        }
    }
}

pub(crate) trait FailureTransport: Sized {
    type ProofClauses: super::lrat::ClauseIds;
    type Error: From<ArtifactError> + Into<ConsumptionError<Self, CallbackError>>;

    fn certificate_error(error: Self) -> Self::Error;
    fn proof_error(error: crate::certify::CertificateError) -> Self::Error;
}

impl FailureTransport for std::convert::Infallible {
    type ProofClauses = super::lrat::NoLrat;
    type Error = ArtifactError;

    fn proof_error(_: crate::certify::CertificateError) -> Self::Error {
        ArtifactError::SuspectLedger
    }

    fn certificate_error(error: Self) -> Self::Error {
        match error {}
    }
}

impl FailureTransport for TransientCertificateFailure {
    type ProofClauses = super::lrat::NoLrat;
    type Error = ConsumptionError<Self>;

    fn proof_error(error: crate::certify::CertificateError) -> Self::Error {
        Self::certificate_error(TransientCertificateFailure::rejected(error))
    }

    fn certificate_error(error: Self) -> Self::Error {
        ConsumptionError::Certificate(error)
    }
}

/// An accepted terminal reached by the native search, never by its old `ok=false` shortcut.
#[allow(dead_code, reason = "Current terminal authority is fenced.")]
#[derive(Debug)]
pub(crate) struct SearchTerminal {
    pub(super) issuer: super::retained::RetainedCheckId,
    pub(super) assumptions: Box<[Lit]>,
    pub(super) raw: Box<[Lit]>,
    pub(super) source: crate::engine::artifact::ArtifactId,
    pub(super) failed_assumption: bool,
}

#[allow(dead_code, reason = "Current terminal authority is fenced.")]
impl SearchTerminal {
    #[cfg(test)]
    pub(crate) fn corrupt_for_test(
        &mut self,
        case: u8,
        local: crate::engine::artifact::ArtifactId,
    ) {
        match case {
            1 => self.issuer.ordinal += 1,
            2 => self.assumptions.reverse(),
            3 => self.raw[0] = !self.raw[0],
            4 => self.source = local,
            9 => self.failed_assumption = false,
            _ => unreachable!(),
        }
    }
    pub(crate) fn is_assumption_failure(&self) -> bool {
        self.failed_assumption
    }
    pub(crate) fn issuer(&self) -> &super::retained::RetainedCheckId {
        &self.issuer
    }
    pub(crate) fn assumptions(&self) -> &[Lit] {
        &self.assumptions
    }
    pub(crate) fn raw(&self) -> &[Lit] {
        &self.raw
    }
    pub(crate) fn source(&self) -> crate::engine::artifact::ArtifactId {
        self.source
    }
}

pub(crate) trait ConsumptionSink: TransientCertificateSink {
    type ProofClauses: super::lrat::ClauseIds;
    type Error: From<ArtifactError> + Into<ConsumptionError<Self::Failure, CallbackError>>;

    /// True when this sink captures root-clause normalization and clause-artifact structure for retained replay.
    const CAPTURE_ROOTS: bool = false;
    fn record_storage_mutation(&mut self) {}
    fn has_transient_store(
        &self,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) -> bool {
        false
    }

    fn record_search_terminal(&mut self, _event: SearchTerminal) {}
    fn search_terminal(&self) -> Option<&SearchTerminal> {
        None
    }

    /// Whether the current checking stream has accepted retained replay clauses.
    fn has_replayed_clauses(&self) -> bool {
        false
    }
    /// Capture the retained artifact backing a clause, failing the capture on an unreadable ledger.
    fn capture_clause_artifact(
        &mut self,
        _artifact: crate::engine::artifact::ArtifactId,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Record a root-clause normalization event for retained replay.
    fn capture_normalization(
        &mut self,
        _event: RootNormalization,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Link a stored transient clause to the accepted submission records that introduced it,
    /// capturing the stored artifact the way clause insertions do.
    fn capture_transient_link(
        &mut self,
        _store: TransientStore,
        _artifact: crate::engine::artifact::ArtifactId,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Record the local context id under which the current check's clauses are inserted.
    fn record_local_context(&mut self, _id: crate::engine::artifact::ArtifactId) {}
    /// Tell the capture a stored transient clause left the database, so its records can be retired.
    /// The body is the clause's raw literals; the artifact the store linked them to.
    fn transient_clause_deleted(
        &mut self,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) {
    }
    /// Clear the pending transient-submission list when the check finishes or the owner is reset.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_recorded(
        &mut self,
        _literal: Lit,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) {
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_retired(&mut self, _literal: Lit) {}
    fn clear_transient_pending(&mut self) {}
    /// At the end of solve, append the surviving search-time records to the capture's introductions
    /// in creation order and assign the record each of their links names.
    fn promote_transient(&mut self) {}

    fn check_theory_witness_record(
        &mut self,
        record: &crate::engine::theory::TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), Self::Error> {
        let _ = (record, clause);
        Err(Self::proof_error(
            crate::certify::CertificateError::InvalidTheoryLemma,
        ))
    }

    fn certificate_error(error: Self::Failure) -> Self::Error;
    fn proof_error(error: crate::certify::CertificateError) -> Self::Error;
}

/// Without certify or proofs a sink reads two parts of its proof policy: its clause identity
/// storage, which a sink that checks learned clauses by reverse unit propagation needs, and its
/// theory witness record check, which refuses every record unless the sink checks them.
#[cfg(not(any(test, feature = "certify", feature = "proofs")))]
impl<C: TransientCertificateSink + ProofPolicy> ConsumptionSink for C
where
    C::Failure: FailureTransport,
{
    type ProofClauses = <C as ProofPolicy>::ProofClauses;
    type Error = <C::Failure as FailureTransport>::Error;

    fn check_theory_witness_record(
        &mut self,
        record: &crate::engine::theory::TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), Self::Error> {
        <C as ProofPolicy>::check_theory_witness_record(self, record, clause)
            .map_err(<Self as ConsumptionSink>::proof_error)
    }

    fn certificate_error(error: Self::Failure) -> Self::Error {
        C::Failure::certificate_error(error)
    }

    fn proof_error(error: crate::certify::CertificateError) -> Self::Error {
        C::Failure::proof_error(error)
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
impl<C: TransientCertificateSink + ProofPolicy> ConsumptionSink for C
where
    C::Failure: FailureTransport,
{
    const CAPTURE_ROOTS: bool = <C as ProofPolicy>::CAPTURE_ROOTS;
    fn record_storage_mutation(&mut self) {
        <C as ProofPolicy>::record_storage_mutation(self)
    }
    fn has_transient_store(
        &self,
        body: &[Lit],
        artifact: crate::engine::artifact::ArtifactId,
    ) -> bool {
        <C as ProofPolicy>::has_transient_store(self, body, artifact)
    }

    fn record_search_terminal(&mut self, event: SearchTerminal) {
        <C as ProofPolicy>::record_search_terminal(self, event)
    }
    fn search_terminal(&self) -> Option<&SearchTerminal> {
        <C as ProofPolicy>::search_terminal(self)
    }

    fn has_replayed_clauses(&self) -> bool {
        <C as ProofPolicy>::has_replayed_clauses(self)
    }
    fn capture_clause_artifact(
        &mut self,
        artifact: crate::engine::artifact::ArtifactId,
        registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        <C as ProofPolicy>::capture_clause_artifact(self, artifact, registry)
    }
    fn capture_normalization(
        &mut self,
        event: RootNormalization,
        registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        <C as ProofPolicy>::capture_normalization(self, event, registry)
    }
    fn capture_transient_link(
        &mut self,
        store: TransientStore,
        artifact: crate::engine::artifact::ArtifactId,
        registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        <C as ProofPolicy>::capture_transient_link(self, store, artifact, registry)
    }
    fn record_local_context(&mut self, id: crate::engine::artifact::ArtifactId) {
        <C as ProofPolicy>::record_local_context(self, id)
    }
    fn transient_clause_deleted(
        &mut self,
        body: &[Lit],
        artifact: crate::engine::artifact::ArtifactId,
    ) {
        <C as ProofPolicy>::transient_clause_deleted(self, body, artifact)
    }
    fn root_source_recorded(
        &mut self,
        literal: Lit,
        body: &[Lit],
        artifact: crate::engine::artifact::ArtifactId,
    ) {
        <C as ProofPolicy>::root_source_recorded(self, literal, body, artifact)
    }
    fn root_source_retired(&mut self, literal: Lit) {
        <C as ProofPolicy>::root_source_retired(self, literal)
    }
    fn clear_transient_pending(&mut self) {
        <C as ProofPolicy>::clear_transient_pending(self)
    }
    fn promote_transient(&mut self) {
        <C as ProofPolicy>::promote_transient(self)
    }
    fn check_theory_witness_record(
        &mut self,
        record: &crate::engine::theory::TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), Self::Error> {
        <C as ProofPolicy>::check_theory_witness_record(self, record, clause)
            .map_err(<Self as ConsumptionSink>::proof_error)
    }
    type ProofClauses = <C as ProofPolicy>::ProofClauses;
    type Error = <C::Failure as FailureTransport>::Error;

    fn certificate_error(error: Self::Failure) -> Self::Error {
        C::Failure::certificate_error(error)
    }

    fn proof_error(error: crate::certify::CertificateError) -> Self::Error {
        C::Failure::proof_error(error)
    }
}

pub(crate) trait AttachmentTheory: Theory {
    fn reset_certificate_bindings(&mut self);
}

impl AttachmentTheory for crate::engine::theory::NoTheory {
    fn reset_certificate_bindings(&mut self) {}
}

pub(crate) trait AttachmentSink: ConsumptionSink {
    fn revoke_retained_authority(&mut self);

    #[cfg(any(test, feature = "certify"))]
    fn select_retained_disposal(&mut self, _deferred: bool) {}

    fn preflight_replay_policy(
        &self,
    ) -> Result<(), crate::engine::retained::ReplayIncompatibility> {
        Ok(())
    }

    fn audit_structural_capture(
        &self,
        _snapshot: &crate::query::QuerySnapshot,
        _control: &crate::check_control::CheckControl,
    ) -> Result<(), crate::engine::retained::RetainedPreparationError> {
        Ok(())
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    fn replay_capture(
        &self,
    ) -> Option<&crate::engine::encode::structural_capture::StructuralCapture> {
        None
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    fn compatibility_sink_unused(&self) -> bool {
        false
    }

    fn bind_retained_map(
        &mut self,
        _view: super::retained::CheckedSelectorView,
    ) -> Result<(), Self::Error> {
        Err(ArtifactError::InvalidRetainedContext.into())
    }
    fn refresh_retained_map(
        &mut self,
        _view: super::retained::CheckedSelectorView,
    ) -> Result<(), Self::Error> {
        Err(ArtifactError::InvalidRetainedContext.into())
    }
    /// Returns the dense index of this variable's accepted Atom introduction.
    fn schedule_retained_variable(
        &mut self,
        _variable: crate::engine::lit::Var,
    ) -> Result<u32, Self::Error> {
        Err(ArtifactError::InvalidRetainedContext.into())
    }
    fn check_retained_raw(
        &mut self,
        _view: &super::retained::CheckedSelectorView,
        raw: &[SatLiteral],
        semantic: &[SatLiteral],
    ) -> Result<(), Self::Error> {
        if Self::CHECK_TRANSIENT {
            return Err(ArtifactError::InvalidRetainedContext.into());
        }
        self.check_raw_clause(raw, semantic)
            .map_err(Self::certificate_error)
    }

    fn check_retained_replay(
        &mut self,
        _receipt: &crate::engine::encode::replay_approval::ReplayReceipt,
        _view: &super::retained::CheckedSelectorView,
        _raw: &[SatLiteral],
        _semantic: &[SatLiteral],
    ) -> Result<(), Self::Error> {
        Err(ArtifactError::InvalidRetainedContext.into())
    }

    fn checked_replay_stamp(
        &self,
        _view: &super::retained::CheckedSelectorView,
    ) -> Option<super::retained::CheckedReplayStamp> {
        None
    }

    fn attachment_failure(&self) -> Option<Self::Failure>;

    /// Map a failed attachment to the replay incompatibility that explains it, when the capture has recorded one.
    fn attachment_replay_failure(
        &self,
        _failure: Self::Failure,
    ) -> Option<crate::engine::retained::ReplayIncompatibility> {
        None
    }

    fn attachment_latched_failure(&self) -> Option<Self::Failure> {
        self.attachment_failure()
    }
    fn attachment_stop(&self) -> Option<crate::check_control::StopReason> {
        None
    }
    fn attachment_matches(
        &self,
        snapshot: &crate::query::QuerySnapshot,
        control: &crate::check_control::CheckControl,
    ) -> bool;
    /// Seal this certificate's owned capture graph under the transaction the
    /// detached owner is being stored for; disabled sinks own nothing.
    fn seal_structural_capture(
        &mut self,
        _stamp: crate::engine::sat::retained::RetainedCheckId,
    ) -> Option<crate::engine::encode::structural_transfer::CaptureCarrier> {
        None
    }
}

impl AttachmentSink for crate::certify::DisabledCertificateSink {
    fn revoke_retained_authority(&mut self) {}

    fn attachment_failure(&self) -> Option<Self::Failure> {
        None
    }
    fn attachment_matches(
        &self,
        _: &crate::query::QuerySnapshot,
        _: &crate::check_control::CheckControl,
    ) -> bool {
        true
    }
}

pub(crate) struct RebuildCertificate<C: ConsumptionSink> {
    pub(super) consumer: C,
    pub(super) proof_clauses: C::ProofClauses,
}

impl<C: ConsumptionSink> RebuildCertificate<C> {
    pub(crate) fn into_consumer(self) -> C {
        self.consumer
    }
}

pub(crate) trait CertificateSource<C: ConsumptionSink> {
    fn into_certificate(self) -> (C, C::ProofClauses);
}

impl<C: ConsumptionSink> CertificateSource<C> for C {
    fn into_certificate(self) -> (C, C::ProofClauses) {
        (self, C::ProofClauses::default())
    }
}

impl<C: ConsumptionSink> CertificateSource<C> for RebuildCertificate<C> {
    fn into_certificate(self) -> (C, C::ProofClauses) {
        (self.consumer, self.proof_clauses)
    }
}

#[inline]
pub(super) fn check_transient<C: ConsumptionSink>(
    sink: &mut C,
    site: TransientSite,
    clause: impl IntoIterator<Item = Lit>,
    payload: impl FnOnce() -> TransientPayload,
) -> Result<(), C::Error> {
    if C::CHECK_TRANSIENT {
        sink.check_transient(TransientEvidence {
            site,
            clause: clause
                .into_iter()
                .map(|lit| SatLiteral {
                    variable: lit.var().0,
                    positive: !lit.is_negated(),
                })
                .collect(),
            payload: payload(),
        })
        .map_err(C::certificate_error)?;
    }
    Ok(())
}

#[inline]
pub(super) fn check_theory<C: ConsumptionSink, T: Theory>(
    sink: &mut C,
    issuer: impl FnOnce() -> Option<super::retained::RetainedCheckId>,
    theory: &T,
    site: TransientSite,
    clause: impl IntoIterator<Item = Lit>,
) -> Result<(), C::Error> {
    if C::CHECK_TRANSIENT {
        let clause: Vec<_> = clause.into_iter().collect();
        let checked = check_theory_clause(sink, issuer, theory, site, &clause);
        #[cfg(test)]
        if checked.is_ok() {
            super::observe::theory_clause_accepted(&clause);
        }
        return checked;
    }
    Ok(())
}

#[inline]
fn check_theory_clause<C: ConsumptionSink, T: Theory>(
    sink: &mut C,
    issuer: impl FnOnce() -> Option<super::retained::RetainedCheckId>,
    theory: &T,
    site: TransientSite,
    clause: &[Lit],
) -> Result<(), C::Error> {
    if let Some(record) = theory.theory_witness_record(clause) {
        return sink.check_theory_witness_record(&record, clause);
    }
    if !sink.has_clause_projection() {
        return check_transient(sink, site, clause.iter().copied(), || {
            TransientPayload::Theory(theory.certificate_payload(clause))
        });
    }
    sink.check_projection_issuer(issuer().as_ref())
        .map_err(C::certificate_error)?;
    let mut next = 0u32;
    let positions = clause
        .iter()
        .map(|&lit| {
            let mapped = sink
                .project_literal(lit.into())
                .map_err(C::certificate_error)?;
            Ok(mapped.map(|_| {
                let position = next;
                next += 1;
                position
            }))
        })
        .collect::<Result<Vec<_>, C::Error>>()?;
    check_transient(sink, site, clause.iter().copied(), || {
        TransientPayload::Theory(theory.certificate_payload_bound(clause, &positions))
    })
}

#[inline(always)]
pub(super) fn bind_clause<C: ConsumptionSink>(
    sink: &C,
    proofs: &mut C::ProofClauses,
    id: <C::ProofClauses as super::lrat::ClauseIds>::Id,
    clause: impl FnOnce() -> Vec<Lit>,
) {
    use super::lrat::ClauseIds;
    proofs.bind(id, || {
        if !C::CHECK_TRANSIENT || !sink.wants_rup() {
            return None;
        }
        let clause: Vec<_> = clause().into_iter().map(SatLiteral::from).collect();
        sink.accepted_clause(&clause)
    });
}

fn flush_deletions<C: ConsumptionSink>(
    sink: &mut C,
    proofs: &mut C::ProofClauses,
) -> Result<(), C::Error> {
    use super::lrat::ClauseIds;
    let clauses = proofs.enabled().unwrap().deletions();
    if !clauses.is_empty() {
        check_transient(sink, TransientSite::LearnedClause, [], || {
            TransientPayload::Delete { clauses }
        })?;
    }
    Ok(())
}

#[inline(always)]
pub(super) fn check_root_propagation<C: ConsumptionSink>(
    sink: &mut C,
    proofs: &mut C::ProofClauses,
    lit: Lit,
    source: impl FnOnce() -> Vec<Lit>,
    variables: usize,
) -> Result<(), C::Error> {
    if !C::CHECK_TRANSIENT || !sink.wants_rup() {
        return Ok(());
    }
    use super::lrat::ClauseIds;
    use crate::certify::CertificateError;
    flush_deletions(sink, proofs)?;
    let mut source = source();
    source.sort_unstable();
    source.dedup();
    let proofs = proofs.enabled().unwrap();
    let mut candidates = Vec::with_capacity(source.len());
    for &other in &source {
        if other == lit {
            continue;
        }
        let unit = !other;
        let root = proofs
            .roots
            .get(&unit)
            .copied()
            .and_then(|id| proofs.accepted_id(id));
        let id = if let Some(id) = root {
            id
        } else {
            let accepted = sink
                .accepted_clause(&[SatLiteral::from(unit)])
                .ok_or_else(|| C::proof_error(CertificateError::RupHintMissing))?;
            proofs
                .premise(vec![unit], accepted)
                .map_err(C::proof_error)?
        };
        candidates.push(id);
    }
    let id = if let Some(id) = proofs.known_premise(&source) {
        id
    } else {
        let sat: Vec<_> = source.iter().copied().map(SatLiteral::from).collect();
        let accepted = sink
            .accepted_clause(&sat)
            .ok_or_else(|| C::proof_error(CertificateError::RupHintMissing))?;
        proofs.premise(source, accepted).map_err(C::proof_error)?
    };
    candidates.push(id);
    let hints = proofs
        .schedule(&[lit], &candidates, variables)
        .map_err(C::proof_error)?;
    check_transient(sink, TransientSite::RootExplanation, [lit], || {
        TransientPayload::Rup { hints }
    })
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(super) fn check_conflict(
        &mut self,
        conflict: Conflict,
        site: TransientSite,
    ) -> Result<(), C::Error> {
        if !C::CHECK_TRANSIENT {
            return Ok(());
        }
        if let Conflict::Lits(_) = conflict {
            check_theory(
                &mut self.certificate,
                || {
                    self.retained
                        .as_deref()
                        .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
                },
                &self.theory,
                site,
                self.conflict_lits.iter().copied(),
            )?;
        }
        if self.certificate.wants_rup() {
            self.check_rup(&[], site, |solver| solver.conflict_clause(conflict))
        } else {
            let clause = self.conflict_clause(conflict);
            if matches!(conflict, Conflict::Lits(_)) {
                Ok(())
            } else {
                check_transient(&mut self.certificate, site, clause, || {
                    TransientPayload::TrustedLearnedClause
                })
            }
        }
    }

    pub(super) fn check_failed_conflict(&mut self) -> Result<(), C::Error> {
        if C::CHECK_TRANSIENT && self.certificate.wants_rup() {
            self.check_rup(&[], TransientSite::TerminalConflict, |solver| {
                vec![solver.failed[0]]
            })
        } else {
            let projected = C::CHECK_TRANSIENT && self.certificate.has_clause_projection();
            check_transient(
                &mut self.certificate,
                TransientSite::TerminalConflict,
                self.failed
                    .iter()
                    .map(|&lit| if projected { !lit } else { lit }),
                || TransientPayload::TrustedLearnedClause,
            )
        }
    }

    pub(super) fn conflict_clause(&self, conflict: Conflict) -> Vec<Lit> {
        match conflict {
            Conflict::Clause(cref, _) => self.arena.lits(cref).to_vec(),
            Conflict::Binary(a, b, _) => vec![a, b],
            Conflict::Lits(_) => self.conflict_lits.clone(),
        }
    }

    #[inline(always)]
    pub(super) fn check_rup(
        &mut self,
        clause: &[Lit],
        site: TransientSite,
        source: impl FnOnce(&Self) -> Vec<Lit>,
    ) -> Result<(), C::Error> {
        if !C::CHECK_TRANSIENT || !self.certificate.wants_rup() {
            return check_transient(&mut self.certificate, site, clause.iter().copied(), || {
                TransientPayload::TrustedLearnedClause
            });
        }
        flush_deletions(&mut self.certificate, &mut self.proof_clauses)?;
        use super::lrat::ClauseIds;
        use super::ReasonKind;
        let mut candidates = Vec::new();
        self.proof_clauses
            .enabled()
            .unwrap()
            .begin_traversal(self.levels.len(), clause);
        let first = self.proof_premise(source(self))?;
        let mut pending = vec![first];
        while let Some(id) = pending.pop() {
            candidates.push(id);
            let width = self.proof_clauses.enabled().unwrap().clauses[id.index()]
                .canonical
                .len();
            for index in 0..width {
                let proofs = self.proof_clauses.enabled().unwrap();
                let false_lit = proofs.clauses[id.index()].canonical[index];
                if proofs.excludes(false_lit) || !self.value(false_lit).is_false() {
                    continue;
                }
                let v = false_lit.var().index();
                if !self.proof_clauses.enabled().unwrap().visit(v) {
                    continue;
                }
                let reason = match self.reasons[v].kind() {
                    ReasonKind::Clause(cref) => {
                        let proofs = self.proof_clauses.enabled().unwrap();
                        let stored = proofs
                            .stored
                            .get(&cref)
                            .copied()
                            .and_then(|id| proofs.accepted_id(id));
                        if let Some(id) = stored {
                            id
                        } else {
                            self.proof_premise(self.arena.lits(cref).to_vec())?
                        }
                    }
                    ReasonKind::Binary(other) => self.proof_premise(vec![!false_lit, other])?,
                    ReasonKind::Unit | ReasonKind::Decision => {
                        let proofs = self.proof_clauses.enabled().unwrap();
                        let root = proofs
                            .roots
                            .get(&!false_lit)
                            .copied()
                            .and_then(|id| proofs.accepted_id(id));
                        if let Some(id) = root {
                            id
                        } else {
                            self.proof_premise(vec![!false_lit])?
                        }
                    }
                    ReasonKind::Theory => {
                        if let Some(id) = self
                            .proof_clauses
                            .enabled()
                            .unwrap()
                            .theory_reason_id(!false_lit)
                        {
                            id
                        } else {
                            let reason = self.proof_theory_reason(!false_lit)?;
                            self.proof_premise(reason)?
                        }
                    }
                };
                pending.push(reason);
            }
        }
        let variables = self.levels.len();
        let hints = self
            .proof_clauses
            .enabled()
            .unwrap()
            .schedule(clause, &candidates, variables)
            .map_err(C::proof_error)?;
        check_transient(&mut self.certificate, site, clause.iter().copied(), || {
            TransientPayload::Rup { hints }
        })
    }

    fn proof_premise(
        &mut self,
        mut premise: Vec<Lit>,
    ) -> Result<super::lrat::ProofClauseId, C::Error> {
        use super::lrat::ClauseIds;
        use crate::certify::CertificateError;
        premise.sort_unstable();
        premise.dedup();
        let proofs = self.proof_clauses.enabled().unwrap();
        if let Some(id) = proofs.known_premise(&premise) {
            return Ok(id);
        }
        let sat: Vec<_> = premise.iter().copied().map(SatLiteral::from).collect();
        let accepted = self
            .certificate
            .accepted_clause(&sat)
            .ok_or_else(|| C::proof_error(CertificateError::RupHintMissing))?;
        proofs.premise(premise, accepted).map_err(C::proof_error)
    }

    pub(super) fn proof_theory_reason(&mut self, lit: Lit) -> Result<Vec<Lit>, C::Error> {
        use super::lrat::ClauseIds;
        if self.certificate.wants_rup() {
            if let Some(clause) = self.proof_clauses.enabled().unwrap().theory_reason(lit) {
                return Ok(clause.to_vec());
            }
        }
        let mut antecedents = Vec::new();
        self.theory.explain(lit, &mut antecedents);
        let clause: Vec<_> = std::iter::once(lit)
            .chain(antecedents.iter().map(|&other| !other))
            .collect();
        check_theory(
            &mut self.certificate,
            || {
                self.retained
                    .as_deref()
                    .and_then(super::retained::RetainedContext::consuming_issuer::<C>)
            },
            &self.theory,
            TransientSite::UncachedExplanation,
            clause.iter().copied(),
        )?;
        for antecedent in antecedents {
            self.check_lit(antecedent);
            debug_assert!(self.value(antecedent).is_true());
            debug_assert!(self.level(antecedent) <= self.level(lit));
        }
        if self.certificate.wants_rup() {
            let id = self.proof_clauses.insert(|| {
                (
                    clause.clone(),
                    super::clause::Kind::Explanation,
                    self.reasons[lit.var().index()].artifact(),
                )
            });
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || {
                clause.clone()
            });
            self.proof_clauses.cache_theory_reason(lit, id);
        }
        Ok(clause)
    }

    #[inline(always)]
    pub(super) fn abort_consumption<E: Into<ConsumptionError<C::Failure, CallbackError>>>(
        &mut self,
        error: E,
    ) -> SolveUnknown<T::IncompleteReason, C::Failure> {
        match error.into() {
            ConsumptionError::Artifact(error) => {
                self.artifacts.quarantine(error);
                SolveUnknown::Artifact(error)
            }
            ConsumptionError::Certificate(error) => SolveUnknown::Certificate(error),
            ConsumptionError::Callback(error) => {
                if let Some(extension) = self.extensions.as_mut() {
                    extension.rejected = Some(error);
                }
                SolveUnknown::NoProgress
            }
        }
    }

    #[inline(always)]
    pub(super) fn abort_step<E: Into<ConsumptionError<C::Failure, CallbackError>>>(
        &mut self,
        error: E,
    ) -> Step<C::Failure> {
        match self.abort_consumption(error) {
            SolveUnknown::Certificate(error) => Step::Certificate(error),
            _ => Step::Artifact,
        }
    }

    #[inline]
    pub(super) fn pending_certificate_abort(&self) -> Result<(), C::Error> {
        if C::CHECK_TRANSIENT {
            if let Some(SolveUnknown::Certificate(error)) = self.unknown {
                return Err(C::certificate_error(error));
            }
        }
        Ok(())
    }
}

impl From<std::convert::Infallible> for CallbackError {
    fn from(error: std::convert::Infallible) -> Self {
        match error {}
    }
}

#[cfg_attr(
    not(any(test, feature = "certify", feature = "proofs")),
    allow(
        dead_code,
        reason = "Without certify or proofs the consumption sink reads only the policy's clause identities and witness record check."
    )
)]
pub(crate) trait ProofPolicy {
    fn check_theory_witness_record(
        &mut self,
        record: &crate::engine::theory::TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), crate::certify::CertificateError> {
        let _ = (record, clause);
        Err(crate::certify::CertificateError::InvalidTheoryLemma)
    }

    type ProofClauses: super::lrat::ClauseIds;
    const ENABLED: bool = Self::ProofClauses::ENABLED;

    /// True when this policy's solver captures root-clause normalization and clause-artifact structure.
    const CAPTURE_ROOTS: bool = false;
    fn root_source_recorded(
        &mut self,
        _literal: Lit,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) {
    }
    fn root_source_retired(&mut self, _literal: Lit) {}
    fn record_storage_mutation(&mut self) {}
    fn has_transient_store(
        &self,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) -> bool {
        false
    }

    fn record_search_terminal(&mut self, _event: SearchTerminal) {}
    fn search_terminal(&self) -> Option<&SearchTerminal> {
        None
    }

    /// Whether the current checking stream has accepted retained replay clauses.
    fn has_replayed_clauses(&self) -> bool {
        false
    }
    /// Capture the retained artifact backing a clause, failing the capture on an unreadable ledger.
    fn capture_clause_artifact(
        &mut self,
        _artifact: crate::engine::artifact::ArtifactId,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Record a root-clause normalization event for retained replay.
    fn capture_normalization(
        &mut self,
        _event: RootNormalization,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Link a stored transient clause to the accepted submission records that introduced it,
    /// capturing the stored artifact the way clause insertions do.
    fn capture_transient_link(
        &mut self,
        _store: TransientStore,
        _artifact: crate::engine::artifact::ArtifactId,
        _registry: &crate::engine::artifact::ArtifactRegistry,
    ) -> Result<(), ArtifactError> {
        Ok(())
    }
    /// Record the local context id under which the current check's clauses are inserted.
    fn record_local_context(&mut self, _id: crate::engine::artifact::ArtifactId) {}
    /// Tell the capture a stored transient clause left the database, so its records can be retired.
    fn transient_clause_deleted(
        &mut self,
        _body: &[Lit],
        _artifact: crate::engine::artifact::ArtifactId,
    ) {
    }
    /// Clear the pending transient-submission list when the check finishes or the owner is reset.
    fn clear_transient_pending(&mut self) {}
    /// At the end of solve, append the surviving search-time records to the capture's introductions
    /// in creation order and assign the record each of their links names.
    fn promote_transient(&mut self) {}
}

/// The outcome of normalizing a root clause.
#[derive(Debug, Eq, PartialEq, Hash)]
pub(crate) enum RootNormalizationOutcome {
    Simplified(crate::engine::artifact::ArtifactId),
    Tautology,
    Satisfied(Lit),
}

/// A root-clause normalization event captured for retained replay: source artifact and clause, output clause, outcome, and reason artifacts.
#[derive(Debug, Eq, PartialEq, Hash)]
pub(crate) struct RootNormalization {
    pub(crate) source_artifact: crate::engine::artifact::ArtifactId,
    pub(crate) source: Box<[Lit]>,
    pub(crate) output: Box<[Lit]>,
    pub(crate) outcome: RootNormalizationOutcome,
    pub(crate) reasons: Box<[(Lit, crate::engine::artifact::ArtifactId)]>,
}

/// A transient clause the SAT core stored after accepted submissions, in the form the store keeps.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum TransientStore {
    /// The raw literals of the stored clause.
    Clause(Box<[Lit]>),
    /// The raw literals of the submitted theory clause and the stored root unit's literal.
    RootUnit { clause: Box<[Lit]>, unit: Lit },
}

impl ProofPolicy for crate::certify::DisabledCertificateSink {
    type ProofClauses = super::lrat::NoLrat;
}

/// Disabled certificate sink whose solver records artifact joins as antecedent lists.
#[derive(Default)]
pub(crate) struct DeferredJoinSink;

impl TransientCertificateSink for DeferredJoinSink {
    type Failure = std::convert::Infallible;

    const CHECK_TRANSIENT: bool = false;
    const DEFERS_ARTIFACT_JOINS: bool = true;
    /// The certify build searches with it only beside its placed search; other builds search with it alone.
    const PLACED_PROPAGATION: bool = !cfg!(feature = "certify");

    fn check_transient(&mut self, _evidence: TransientEvidence) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl ProofPolicy for DeferredJoinSink {
    type ProofClauses = super::lrat::NoLrat;
}

/// Disabled certificate sink whose solver propagates through the unplaced copy, so the section `hot-text.ld` places
/// keeps the one search it is for.
#[derive(Default)]
pub(crate) struct UnplacedSink;

impl TransientCertificateSink for UnplacedSink {
    type Failure = std::convert::Infallible;

    const CHECK_TRANSIENT: bool = false;
    const PLACED_PROPAGATION: bool = false;

    fn check_transient(&mut self, _evidence: TransientEvidence) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl ProofPolicy for UnplacedSink {
    type ProofClauses = super::lrat::NoLrat;
}

impl ProofPolicy for NoLrat {
    type ProofClauses = Self;
}

impl ProofPolicy for ProofIds {
    type ProofClauses = Self;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::CertificateError;
    use std::cell::Cell;

    struct EventPayloadSink {
        accepted: usize,
        requested: Cell<usize>,
        reject_projection: bool,
    }

    impl TransientCertificateSink for EventPayloadSink {
        type Failure = TransientCertificateFailure;
        const CHECK_TRANSIENT: bool = true;

        fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
            self.accepted += 1;
            Ok(())
        }

        fn has_clause_projection(&self) -> bool {
            true
        }

        fn check_projection_issuer(
            &self,
            _: Option<&crate::certify::RetainedCertificateIssuer>,
        ) -> Result<(), Self::Failure> {
            if self.reject_projection {
                self.requested.set(self.requested.get() + 1);
                Err(TransientCertificateFailure::rejected(
                    CertificateError::InvalidDefinition,
                ))
            } else {
                Ok(())
            }
        }
    }

    impl ProofPolicy for EventPayloadSink {
        type ProofClauses = NoLrat;
    }

    struct EventPayloadTheory(bool);

    impl Theory for EventPayloadTheory {
        type IncompleteReason = std::convert::Infallible;
        fn push_level(&mut self) {}
        fn pop_levels(&mut self, _: u32) {}
        fn assert_lits(&mut self, _: &[Lit], _: &mut crate::engine::theory::TheoryCtx<'_>) {}
        fn final_check(
            &mut self,
            _: &mut crate::engine::theory::TheoryCtx<'_>,
        ) -> crate::engine::theory::FinalCheck<Self::IncompleteReason> {
            crate::engine::theory::FinalCheck::Done
        }
        fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {}
        fn certificate_payload_bound(
            &self,
            _: &[Lit],
            _: &[Option<u32>],
        ) -> Option<crate::certify::TheoryPayload> {
            self.0
                .then_some(crate::certify::TheoryPayload::QfUfOrderedConflict {
                    literals: Box::new([]),
                    steps: Box::new([]),
                })
        }
    }

    #[test]
    fn projection_failure_preserves_first_error() {
        for produced in [false, true] {
            let mut sink = EventPayloadSink {
                accepted: 0,
                requested: Cell::new(0),
                reject_projection: produced,
            };
            let result = check_theory(
                &mut sink,
                || None,
                &EventPayloadTheory(produced),
                TransientSite::RequestConflict,
                [],
            );
            if produced {
                assert_eq!(
                    result,
                    Err(ConsumptionError::Certificate(
                        TransientCertificateFailure::rejected(CertificateError::InvalidDefinition)
                    ))
                );
                assert_eq!(sink.accepted, 0);
                assert_eq!(sink.requested.get(), 1);
            } else {
                assert_eq!(result, Ok(()));
                assert_eq!(sink.accepted, 1);
                assert_eq!(sink.requested.get(), 0);
            }
        }
    }

    struct ProjectionSink {
        projected: bool,
        accepted: usize,
    }

    impl TransientCertificateSink for ProjectionSink {
        type Failure = TransientCertificateFailure;
        const CHECK_TRANSIENT: bool = true;

        fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
            self.accepted += 1;
            Ok(())
        }

        fn has_clause_projection(&self) -> bool {
            self.projected
        }

        fn check_projection_issuer(
            &self,
            issuer: Option<&crate::certify::RetainedCertificateIssuer>,
        ) -> Result<(), Self::Failure> {
            assert!(issuer.is_none());
            Err(TransientCertificateFailure::rejected(
                CertificateError::InvalidDefinition,
            ))
        }
    }

    impl ProofPolicy for ProjectionSink {
        type ProofClauses = NoLrat;
    }

    #[test]
    fn theory_issuer_lookup_requires_bound_projection() {
        for projected in [false, true] {
            let calls = Cell::new(0);
            let mut sink = ProjectionSink {
                projected,
                accepted: 0,
            };
            let result = check_theory(
                &mut sink,
                || {
                    calls.set(calls.get() + 1);
                    None
                },
                &crate::engine::theory::NoTheory,
                TransientSite::RequestConflict,
                [],
            );
            if projected {
                assert_eq!(
                    result,
                    Err(ConsumptionError::Certificate(
                        TransientCertificateFailure::rejected(CertificateError::InvalidDefinition,),
                    )),
                );
                assert_eq!(calls.get(), 1);
                assert_eq!(sink.accepted, 0);
            } else {
                assert_eq!(result, Ok(()));
                assert_eq!(calls.get(), 0);
                assert_eq!(sink.accepted, 1);
            }
        }
    }

    // The disabled sinks map to the disabled proof policy; a wrong mapping (e.g. to
    // ProofIds) fails to compile at the trait bound and the const below.
    trait IsNoLrat {}
    impl IsNoLrat for NoLrat {}

    fn assert_disabled_policy<C: ProofPolicy>()
    where
        <C as ProofPolicy>::ProofClauses: IsNoLrat,
    {
    }

    #[test]
    fn disabled_sinks_map_to_the_nolrat_policy() {
        assert_disabled_policy::<crate::certify::DisabledCertificateSink>();
        assert_disabled_policy::<DeferredJoinSink>();
        const _: () = assert!(
            !<crate::certify::DisabledCertificateSink as ProofPolicy>::ENABLED
                && !<DeferredJoinSink as ProofPolicy>::ENABLED
        );
    }
}
