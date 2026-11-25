use super::*;

impl CertificateChecker<'_> {
    pub(super) fn sat_clauses_reference(
        &self,
        clauses: &[SatClause],
        pending: &[(u32, TermRef, ScopeId)],
    ) -> Result<Box<[Clause]>, CertificateError> {
        clauses
            .iter()
            .map(|clause| {
                clause
                    .iter()
                    .map(|literal| {
                        let _term = pending
                            .iter()
                            .find(|(variable, _, _)| *variable == literal.variable)
                            .map(|(_, term, _)| *term)
                            .or_else(|| {
                                self.sat_bindings
                                    .get(literal.variable as usize)
                                    .map(|(term, _)| *term)
                            })
                            .ok_or(CertificateError::InvalidDefinition)?;
                        Ok(Literal {
                            atom: AtomRef::SatVariable(literal.variable),
                            positive: literal.positive,
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()
                    .map(Vec::into_boxed_slice)
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Vec::into_boxed_slice)
    }
}
