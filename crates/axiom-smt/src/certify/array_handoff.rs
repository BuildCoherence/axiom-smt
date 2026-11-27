//! The finalizer seam over the independent array evaluator: one verdict becomes exactly one
//! publication decision. The captured original assertions and the temporary assumptions are the
//! terms of one query; the role table and the candidate array model are the producer's. Out
//! comes the accepted model handle, a veto naming the first false original, or the evaluator's
//! own refusal, stop, or incompletion, unchanged. A veto carries no part of the candidate: the
//! model artifact lives only in the accepted handle.

use crate::check_control::{CheckControl, StopReason};
use crate::term::{Context, Term};

use super::array_eval::{
    ArrayEvaluator, ArrayModel, EvaluationBudget, Incomplete, ModelEntry, Refusal, RoleTable,
    Verdict,
};

/// The first original that a model makes false: an assertion or an assumption, by position and
/// term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalseOriginal {
    /// The first false original assertion.
    Assertion { position: usize, term: Term },
    /// The first false temporary assumption.
    Assumption { position: usize, term: Term },
}

/// The publication decision over one candidate array model. Exactly one: the accepted handle,
/// the veto naming the first false original, or the evaluator's own non-verdict outcome,
/// unchanged.
#[derive(Debug)]
pub enum ArrayCertification {
    /// Every original assertion and every temporary assumption is true in the model.
    Accepted(CertifiedArrayCandidate),
    /// The first false original; no part of the candidate model is carried.
    Veto { obligation: FalseOriginal },
    /// The evaluator refused the input; the refusal is passed through unchanged.
    Refused(Refusal),
    /// The check was stopped; the reason is passed through unchanged.
    Stopped(StopReason),
    /// The node budget was exhausted; the bound and the frontier are passed through unchanged.
    Incomplete(Incomplete),
}

/// The handle of one accepted array model: the only holder of the model artifact and the only
/// path to it.
#[derive(Debug)]
pub struct CertifiedArrayCandidate {
    entries: Vec<ModelEntry>,
    model: ArrayModel,
}

impl CertifiedArrayCandidate {
    /// The accepted model: the value of every constant the producer named.
    pub fn entries(&self) -> &[ModelEntry] {
        &self.entries
    }

    pub(crate) fn model(&self) -> &ArrayModel {
        &self.model
    }

    /// Publishes only the model this handle was certified for: the same artifact, whole. A part
    /// of it starts at the same address and is a different model.
    pub fn authorize(&self, entries: &[ModelEntry]) -> Result<(), ArrayPublicationRefusal> {
        if !std::ptr::eq(self.entries.as_slice(), entries) {
            return Err(ArrayPublicationRefusal::WrongModel);
        }
        Ok(())
    }
}

/// Refusal to publish an artifact for a model the handle was not certified on.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArrayPublicationRefusal {
    WrongModel,
}

/// Recomputes every captured original under the candidate model and decides publication.
///
/// `entries` are the values of every constant: the producer's array model. The decision is
/// exactly one: accepted, a veto naming the first false original (an assertion or an
/// assumption), or the evaluator's own refusal, stop, or incompletion, unchanged. A veto never
/// carries the model: the artifact is obtainable only from the accepted handle.
pub fn certify_array(
    context: &Context,
    assertions: &[Term],
    assumptions: &[Term],
    roles: RoleTable,
    entries: Vec<ModelEntry>,
    budget: EvaluationBudget,
    control: &CheckControl,
) -> ArrayCertification {
    // The kernel takes the model by value; the artifact keeps the producer's.
    let artifact = entries.clone();
    let evaluator = ArrayEvaluator::new(context, roles, ArrayModel::new(entries));
    match evaluator.evaluate(assertions, assumptions, budget, control) {
        Verdict::Valid => ArrayCertification::Accepted(CertifiedArrayCandidate {
            entries: artifact,
            model: evaluator.into_model(),
        }),
        Verdict::FalseAssertion { position } => ArrayCertification::Veto {
            obligation: FalseOriginal::Assertion {
                position,
                term: assertions
                    .get(position)
                    .copied()
                    .expect("the kernel reports a position among the assertions"),
            },
        },
        Verdict::FalseAssumption { position } => ArrayCertification::Veto {
            obligation: FalseOriginal::Assumption {
                position,
                term: assumptions
                    .get(position)
                    .copied()
                    .expect("the kernel reports a position among the assumptions"),
            },
        },
        Verdict::Incomplete(incomplete) => ArrayCertification::Incomplete(incomplete),
        Verdict::Stopped(reason) => ArrayCertification::Stopped(reason),
        Verdict::Refused(refusal) => ArrayCertification::Refused(refusal),
    }
}

#[cfg(test)]
#[path = "array_handoff_tests.rs"]
mod tests;
