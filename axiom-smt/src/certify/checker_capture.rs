//! Which query a checker certified, for a caller that holds the query and not the checker's
//! construction.

use super::*;

/// The checker's accepted final step, with the binding and level it was accepted under.
#[derive(Clone, Debug)]
pub(crate) struct AcceptedFinal {
    binding: CheckBinding,
    step: AcceptedStepId,
    level: UnsatEvidenceLevel,
}

impl AcceptedFinal {
    /// Whether this final step refutes exactly `snapshot` at `level` or a stronger one.
    pub(crate) fn matches(&self, snapshot: &QuerySnapshot, level: UnsatEvidenceLevel) -> bool {
        self.step.stream() != 0
            && self.binding.matches_snapshot(snapshot)
            && self.level.satisfies(level)
    }
}

impl CertificateChecker<'_> {
    /// The accepted final step of a finalized stream; `None` before finalization.
    pub(crate) fn accepted_final(&self) -> Option<AcceptedFinal> {
        if !matches!(self.state, StreamState::Finalized) {
            return None;
        }
        Some(AcceptedFinal {
            binding: self.binding.clone(),
            step: self.final_step?,
            level: self.certified?,
        })
    }
    /// Whether this checker certified an UNSAT of exactly `snapshot` at `level` or a stronger
    /// one: its capture, and the assertions and assumptions the checker was bound to. A copy of
    /// a snapshot shares its capture, so the capture alone does not name the query.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn certifies(&self, snapshot: &QuerySnapshot, level: UnsatEvidenceLevel) -> bool {
        self.snapshot.capture_identity().same_capture(snapshot)
            && self.binding.matches_snapshot(snapshot)
            && self
                .certified
                .is_some_and(|certified| certified.satisfies(level))
    }
}
