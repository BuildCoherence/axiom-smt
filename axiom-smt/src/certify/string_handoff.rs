//! The finalizer seam over the independent string evaluator: one
//! verdict becomes exactly one publication decision. The captured
//! original assertions and the temporary assumptions, and the model,
//! are the producer's. Out comes the accepted model handle, a veto
//! naming the first false original, or the evaluator's own refusal,
//! stop, or incompletion, unchanged. A veto carries no part of the
//! candidate: the model artifact lives only in the accepted handle,
//! obtainable only from the accepted handle, and the handle authorizes
//! only the whole artifact it was certified on, the address and the
//! length, never a part.
use crate::certify::string_eval::{
    evaluate, StrIncompleteReason, StrRefusalReason, StrValue, WorkBudget,
};
use crate::check_control::{CheckControl, StopReason};

/// The first original that a model makes false: an assertion or an
/// assumption, by position and by term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FalseOriginal {
    /// The first false original assertion.
    Assertion { position: usize, node: u32 },
    /// The first false temporary assumption.
    Assumption { position: usize, node: u32 },
}

/// The publication decision over one candidate string model. Exactly
/// one: the accepted handle, the veto naming the first false original,
/// or the evaluator's own refusal, stop, or incompletion, unchanged.
#[derive(Debug)]
pub(crate) enum StringCertification {
    /// The model passed the independent evaluation; the handle is the
    /// only holder of the model artifact.
    Accepted(CertifiedStringCandidate),
    /// The first false original vetoes the answer and the model.
    Veto { obligation: FalseOriginal },
    /// The evaluator's refusal, unchanged.
    Refused { node: u32, reason: StrRefusalReason },
    /// The evaluator's stop, unchanged.
    Stopped(StopReason),
    /// The evaluator's incompletion, unchanged.
    Incomplete {
        node: u32,
        reason: StrIncompleteReason,
    },
}

/// The handle of one accepted string model. The model artifact lives
/// only in the handle, and the decision is the caller's: exactly one
/// of accepted, veto, or the evaluator's own refusal, stop, or
/// incompletion. A veto never carries the model: the artifact is
/// obtainable only from the accepted handle.
#[derive(Debug)]
pub(crate) struct CertifiedStringCandidate {
    model: Vec<Option<StrValue>>,
}

/// A refusal to publish a string model that the handle did not
/// certify.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringPublicationRefusal {
    /// The model slice is not the whole artifact the handle was
    /// certified on.
    WrongModel,
}

impl CertifiedStringCandidate {
    /// The model artifact: a value for every constant node of the
    /// table the handle was certified on, in table order.
    pub(crate) fn model(&self) -> &[Option<StrValue>] {
        &self.model
    }

    /// Authorizes the publication of a model slice: only the whole
    /// artifact the handle was certified on, by address and length;
    /// every proper prefix and suffix is refused.
    pub(crate) fn authorize(
        &self,
        model: &[Option<StrValue>],
    ) -> Result<(), StringPublicationRefusal> {
        if std::ptr::eq(self.model.as_ptr(), model.as_ptr()) && self.model.len() == model.len() {
            Ok(())
        } else {
            Err(StringPublicationRefusal::WrongModel)
        }
    }
}

/// The seam: one evaluation of the original problem over the model,
/// one publication decision. The model is moved into the handle on
/// acceptance; on a veto it is dropped, the veto carrying the first
/// false original only. The evaluator's own refusal, stop, and
/// incompletion pass through unchanged.
pub(crate) fn certify_strings(
    table: &[crate::certify::string_eval::StrNode],
    model: Vec<Option<StrValue>>,
    assertions: &[u32],
    assumptions: &[u32],
    control: &CheckControl,
    budget: WorkBudget,
) -> StringCertification {
    match evaluate(table, &model, assertions, assumptions, control, budget) {
        crate::certify::string_eval::StrEvalResult::Valid => {
            StringCertification::Accepted(CertifiedStringCandidate { model })
        }
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position } => {
            StringCertification::Veto {
                obligation: FalseOriginal::Assertion {
                    position,
                    node: assertions
                        .get(position)
                        .copied()
                        .expect("the kernel reports a position among the assertions"),
                },
            }
        }
        crate::certify::string_eval::StrEvalResult::FalseAssumption { position } => {
            StringCertification::Veto {
                obligation: FalseOriginal::Assumption {
                    position,
                    node: assumptions
                        .get(position)
                        .copied()
                        .expect("the kernel reports a position among the assumptions"),
                },
            }
        }
        crate::certify::string_eval::StrEvalResult::Refused { node, reason } => {
            StringCertification::Refused { node, reason }
        }
        crate::certify::string_eval::StrEvalResult::Stopped(reason) => {
            StringCertification::Stopped(reason)
        }
        crate::certify::string_eval::StrEvalResult::Incomplete { node, reason } => {
            StringCertification::Incomplete { node, reason }
        }
    }
}
