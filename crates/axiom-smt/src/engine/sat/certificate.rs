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

pub(crate) trait ConsumptionSink: TransientCertificateSink {
    type ProofClauses: super::lrat::ClauseIds;
    type Error: From<ArtifactError> + Into<ConsumptionError<Self::Failure, CallbackError>>;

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
    theory: &T,
    site: TransientSite,
    clause: impl IntoIterator<Item = Lit>,
) -> Result<(), C::Error> {
    if C::CHECK_TRANSIENT {
        let clause: Vec<_> = clause.into_iter().collect();
        let checked = check_theory_clause(sink, theory, site, &clause);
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
    theory: &T,
    site: TransientSite,
    clause: &[Lit],
) -> Result<(), C::Error> {
    if let Some(record) = theory.theory_witness_record(clause) {
        return sink.check_theory_witness_record(&record, clause);
    }
    check_transient(sink, site, clause.iter().copied(), || {
        TransientPayload::Theory(theory.certificate_payload(clause))
    })
}

#[inline(always)]
pub(super) fn bind_clause<C: ConsumptionSink, L: AsRef<[Lit]>>(
    sink: &C,
    proofs: &mut C::ProofClauses,
    id: <C::ProofClauses as super::lrat::ClauseIds>::Id,
    clause: impl FnOnce() -> L,
) {
    use super::lrat::ClauseIds;
    proofs.bind(id, || {
        if !C::CHECK_TRANSIENT || !sink.wants_rup() {
            return None;
        }
        let input = clause();
        let lits = input.as_ref();
        let mut short = [SatLiteral::from(Lit(0)); 4];
        if lits.len() <= short.len() {
            for (slot, &lit) in short.iter_mut().zip(lits) {
                *slot = SatLiteral::from(lit);
            }
            sink.accepted_clause(&short[..lits.len()])
        } else {
            let translated: Vec<_> = lits.iter().copied().map(SatLiteral::from).collect();
            sink.accepted_clause(&translated)
        }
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
            check_transient(
                &mut self.certificate,
                TransientSite::TerminalConflict,
                self.failed.iter().copied(),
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
            bind_clause(&self.certificate, &mut self.proof_clauses, id, || &clause);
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
    const PLACED_PROPAGATION: bool = false;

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
