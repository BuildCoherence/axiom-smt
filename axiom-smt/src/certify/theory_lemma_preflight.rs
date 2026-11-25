//! The verdict on a theory lemma that is not submitted.

use super::*;

impl CertificateChecker<'_> {
    /// Runs the checks a submitted theory lemma of the full scope must pass and leaves the stream
    /// as it is: a refused lemma costs its caller no later step, where a rejected submission ends
    /// the stream.
    pub(crate) fn preflight_theory_lemma(
        &mut self,
        clause: &Clause,
        payload: &TheoryPayload,
    ) -> Result<(), CertificateError> {
        if !self.valid_clause(clause) {
            return Err(CertificateError::InvalidTheoryLemma);
        }
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        self.check_qf_uf_ordered(clause, literals, steps)
    }
}
