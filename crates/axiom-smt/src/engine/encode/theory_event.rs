macro_rules! theory_event_hooks {
    () => {
        fn begin_theory_event(&mut self) {
            self.end_theory_event();
            if self.current_map.is_some() && !self.wants_rup() {
                self.checker.begin_theory_event();
            }
        }

        fn end_theory_event(&mut self) {
            self.checker.end_theory_event();
        }
    };
}

#[cfg(test)]
impl<'a, P: sat::certificate::ProofPolicy, R: CapturePolicy> CheckingCertificate<'a, P, R> {
    fn theory_event_payload(
        &self,
        clause: &[SatLiteral],
    ) -> Result<Option<crate::certify::TransientPayload>, crate::certify::TransientCertificateFailure>
    {
        if !self.checker.theory_event_has_witness() {
            return Ok(None);
        }
        let clause = clause
            .iter()
            .filter_map(|lit| match self.project_literal(*lit) {
                Ok(Some(_)) => Some(Ok(lit)),
                Ok(None) => None,
                Err(error) => Some(Err(error)),
            })
            .map(|lit| {
                let lit = lit?;
                let &(term, positive) = self
                    .sat_terms
                    .get(lit.variable as usize)
                    .and_then(Option::as_ref)
                    .ok_or(crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)?;
                Ok(crate::certify::Literal {
                    atom: crate::certify::AtomRef::Term(term),
                    positive: lit.positive == positive,
                })
            })
            .collect::<Result<crate::certify::Clause, crate::certify::TransientCertificateFailure>>(
            )?;
        Ok(self
            .checker
            .theory_event_payload(&clause)
            .map(|payload| crate::certify::TransientPayload::Theory(Some(payload))))
    }
}
