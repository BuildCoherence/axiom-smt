use crate::check_control::CheckControl;
use crate::query::quantified::OriginalLookupError;
use crate::query::QuerySnapshot;

use super::super::candidate::{CandidateEnvelope, CompletedCandidate};
use super::finite::{
    evaluate_finite, EvaluationBudget, EvaluationFailure, EvaluationOutcome, FiniteEvaluation,
    RootEvaluation,
};
use super::CertifierIncomplete;

#[derive(Debug)]
pub(crate) struct CertifiedFiniteCandidate {
    envelope: CandidateEnvelope,
    evaluation: FiniteEvaluation,
}

#[derive(Debug)]
pub(crate) enum FiniteCertification {
    Certified(CertifiedFiniteCandidate),
    False {
        envelope: CandidateEnvelope,
        obligation: RootEvaluation,
        evaluation: FiniteEvaluation,
    },
    Incomplete(CertifierIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PublicationRefusal {
    Originals(OriginalLookupError),
    WrongCandidate,
}

impl CertifiedFiniteCandidate {
    pub(crate) fn candidate(&self) -> &CompletedCandidate {
        self.envelope.candidate()
    }

    pub(crate) fn envelope(&self) -> &CandidateEnvelope {
        &self.envelope
    }

    pub(crate) fn evaluation(&self) -> &FiniteEvaluation {
        &self.evaluation
    }

    pub(crate) fn authorize(
        &self,
        snapshot: &QuerySnapshot,
        candidate: &CompletedCandidate,
    ) -> Result<(), PublicationRefusal> {
        self.candidate()
            .binding()
            .originals(snapshot)
            .map_err(PublicationRefusal::Originals)?;
        if !std::ptr::eq(self.candidate(), candidate) {
            return Err(PublicationRefusal::WrongCandidate);
        }
        Ok(())
    }
}

pub(crate) fn certify_finite(
    snapshot: &QuerySnapshot,
    envelope: CandidateEnvelope,
    control: &CheckControl,
    budget: EvaluationBudget,
) -> Result<FiniteCertification, EvaluationFailure> {
    Ok(
        match evaluate_finite(snapshot, &envelope, control, budget)? {
            EvaluationOutcome::Satisfied(evaluation) => {
                FiniteCertification::Certified(CertifiedFiniteCandidate {
                    envelope,
                    evaluation,
                })
            }
            EvaluationOutcome::False {
                obligation,
                evaluation,
            } => FiniteCertification::False {
                envelope,
                obligation,
                evaluation,
            },
            EvaluationOutcome::Unresolved(reason) => FiniteCertification::Incomplete(reason),
        },
    )
}

#[cfg(test)]
#[path = "handoff_tests.rs"]
mod tests;
