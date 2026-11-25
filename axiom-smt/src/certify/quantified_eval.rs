use crate::check_control::{CheckControl, StopReason};
use crate::query::QuerySnapshot;
use crate::term::{Sort, Term};

pub(crate) mod bit_vector;

use super::candidate::{
    CandidateEnvelope, CertifiedCandidate, CompletedCandidate, DomainCoverage, ExactValue,
};
use super::qf_uf::{self, CheckedCandidate, Poller};
use super::schema::InputOccurrence;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertifierIncomplete {
    ObservedDomains,
    UnresolvedNonFiniteDomains,
    Ground(qf_uf::CertifierIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CandidateError {
    Ground(qf_uf::CandidateError),
    UnsortedDomain(Sort),
}

impl From<qf_uf::CandidateError> for CandidateError {
    fn from(error: qf_uf::CandidateError) -> Self {
        Self::Ground(error)
    }
}

#[derive(Debug)]
pub(crate) enum Certification {
    Certified(CertifiedCandidate),
    Incomplete(CertifierIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertifierFailure {
    Rejected(CandidateError),
    Stopped(StopReason),
}

impl From<CandidateError> for CertifierFailure {
    fn from(error: CandidateError) -> Self {
        Self::Rejected(error)
    }
}

impl From<qf_uf::CandidateError> for CertifierFailure {
    fn from(error: qf_uf::CandidateError) -> Self {
        Self::Rejected(error.into())
    }
}

impl From<qf_uf::CertifierFailure> for CertifierFailure {
    fn from(error: qf_uf::CertifierFailure) -> Self {
        match error {
            qf_uf::CertifierFailure::Rejected(error) => error.into(),
            qf_uf::CertifierFailure::Stopped(reason) => Self::Stopped(reason),
        }
    }
}

pub(super) enum CandidateStructure<'a> {
    Complete(CheckedCandidate<'a>),
    Partial(CertifierIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FalseExplanation {
    GroundOriginal(Term),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ObligationResult {
    Satisfied,
    False {
        occurrence: InputOccurrence,
        explanation: FalseExplanation,
    },
    Unresolved(CertifierIncomplete),
}

impl ObligationResult {
    fn false_ground(occurrence: InputOccurrence, root: Term) -> Self {
        Self::False {
            occurrence,
            explanation: FalseExplanation::GroundOriginal(root),
        }
    }

    fn require_satisfied(self) -> Result<Option<CertifierIncomplete>, CertifierFailure> {
        match self {
            Self::Satisfied => Ok(None),
            Self::False { occurrence, .. } => Err(match occurrence {
                InputOccurrence::Assertion(id) => qf_uf::CandidateError::FalseAssertion(id),
                InputOccurrence::Assumption(ordinal) => {
                    qf_uf::CandidateError::FalseAssumption(ordinal as usize)
                }
            }
            .into()),
            Self::Unresolved(reason) => Ok(Some(reason)),
        }
    }
}

pub(super) fn validate_structure<'a>(
    snapshot: &QuerySnapshot,
    envelope: &'a CandidateEnvelope,
    poller: &mut Poller<'_>,
) -> Result<CandidateStructure<'a>, CertifierFailure> {
    poller.visit()?;
    let candidate = envelope.candidate();
    if !candidate.binding().matches_snapshot(snapshot) {
        return Err(qf_uf::CandidateError::WrongCapture.into());
    }
    validate_coverage(snapshot, envelope, poller)
}

#[inline(always)]
fn validate_coverage<'a>(
    snapshot: &QuerySnapshot,
    envelope: &'a CandidateEnvelope,
    poller: &mut Poller<'_>,
) -> Result<CandidateStructure<'a>, CertifierFailure> {
    let candidate = envelope.candidate();
    match envelope.coverage() {
        DomainCoverage::Observed => {
            return Ok(CandidateStructure::Partial(
                CertifierIncomplete::ObservedDomains,
            ));
        }
        DomainCoverage::UnresolvedNonFinite => {
            return Ok(CandidateStructure::Partial(
                CertifierIncomplete::UnresolvedNonFiniteDomains,
            ));
        }
        DomainCoverage::FiniteUniverse => {}
    }
    let checked = qf_uf::validate_candidate(snapshot, candidate, poller)?;
    // Bool's intrinsic universe is fixed, even when no original term uses both values.
    qf_uf::boolean_value(&checked, false)?;
    qf_uf::boolean_value(&checked, true)?;
    for domain in candidate.domains() {
        if domain.sort == snapshot.bool_sort() || !qf_uf::supported_sort(snapshot, domain.sort) {
            return Err(qf_uf::CandidateError::UnknownValueSort(domain.sort).into());
        }
        let mut previous = None;
        for &member in &domain.members {
            poller.visit()?;
            let Some(ExactValue::Uninterpreted { ordinal, .. }) = candidate.exact_value(member)
            else {
                unreachable!("structural validation checked every domain member's sort")
            };
            if previous.is_some_and(|previous| previous > *ordinal) {
                return Err(CandidateError::UnsortedDomain(domain.sort).into());
            }
            previous = Some(*ordinal);
        }
    }
    Ok(CandidateStructure::Complete(checked))
}

fn evaluate_ground_originals(
    snapshot: &QuerySnapshot,
    candidate: &CompletedCandidate,
    checked: &CheckedCandidate<'_>,
    poller: &mut Poller<'_>,
) -> Result<ObligationResult, CertifierFailure> {
    if let Some(reason) = qf_uf::unsupported_reason(snapshot, poller)? {
        return Ok(ObligationResult::Unresolved(CertifierIncomplete::Ground(
            reason,
        )));
    }
    // Success covers every assertion occurrence and every ordered assumption in the shared kernel.
    match qf_uf::evaluate(snapshot, candidate, checked, poller) {
        Ok(()) => Ok(ObligationResult::Satisfied),
        Err(qf_uf::CertifierFailure::Rejected(qf_uf::CandidateError::FalseAssertion(id))) => {
            let root = snapshot
                .assertions()
                .iter()
                .find(|assertion| assertion.id == id)
                .expect("the ground kernel reports a captured assertion")
                .term;
            Ok(ObligationResult::false_ground(
                InputOccurrence::Assertion(id),
                root,
            ))
        }
        Err(qf_uf::CertifierFailure::Rejected(qf_uf::CandidateError::FalseAssumption(ordinal))) => {
            let root = snapshot.assumptions()[ordinal].term;
            let ordinal =
                u32::try_from(ordinal).expect("candidate binding checked assumption ordinals");
            Ok(ObligationResult::false_ground(
                InputOccurrence::Assumption(ordinal),
                root,
            ))
        }
        Err(error) => Err(error.into()),
    }
}

pub(crate) fn check_finite_ground(
    snapshot: &QuerySnapshot,
    candidate: CandidateEnvelope,
    control: &CheckControl,
) -> Result<Certification, CertifierFailure> {
    let mut poller = Poller::new(control);
    let result = match validate_structure(snapshot, &candidate, &mut poller)? {
        CandidateStructure::Complete(checked) => {
            evaluate_ground_originals(snapshot, candidate.candidate(), &checked, &mut poller)?
        }
        CandidateStructure::Partial(reason) => ObligationResult::Unresolved(reason),
    };
    if let Some(reason) = result.require_satisfied()? {
        return Ok(Certification::Incomplete(reason));
    }
    Ok(Certification::Certified(CertifiedCandidate::new(
        candidate.into_candidate(),
    )))
}

#[cfg(test)]
#[path = "quantified_eval_tests.rs"]
mod tests;

#[cfg(any(test, feature = "certify"))]
pub(crate) mod finite;

#[cfg(any(test, feature = "certify"))]
pub(crate) mod handoff;
