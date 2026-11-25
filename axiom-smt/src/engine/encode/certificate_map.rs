use super::*;
use crate::certify::{CertificateError, CertificateRule, SatLiteral};
use crate::engine::sat::retained::CheckedSelectorView;

#[cfg(test)]
pub(super) type MapEntriesForTest = (usize, usize, usize, bool, bool);

pub(super) struct CurrentCertificateMap {
    view: CheckedSelectorView,
    issuer: super::super::sat::retained::RetainedCheckId,
    stream: std::sync::Arc<()>,
    variables: FxHashMap<Var, u32>,
    physical: Vec<Var>,
    introducing: Vec<AcceptedStepId>,
    bound: u32,
}

pub(super) struct AtomProposal {
    physical: Var,
    dense: u32,
}

impl AtomProposal {
    pub(super) fn translate(&self, rule: &mut CertificateRule) -> Result<(), CertificateError> {
        match rule {
            CertificateRule::SatAtom { variable, .. } if *variable == self.physical.0 => {
                *variable = self.dense;
                Ok(())
            }
            _ => Err(CertificateError::InvalidDefinition),
        }
    }
}

impl CurrentCertificateMap {
    #[cfg(test)]
    pub(super) fn accepted_count_for_test(&self) -> usize {
        self.physical.len()
    }

    #[cfg(test)]
    pub(super) fn damage_first_inverse_for_test(&mut self) {
        assert!(!self.physical.is_empty());
        self.physical[0] = Var(u32::MAX);
    }

    #[cfg(test)]
    pub(super) fn damage_inverse_for_test(&mut self, variable: Var) {
        let mapped = self.variables[&variable];
        self.physical[mapped as usize] = Var(u32::MAX);
    }

    #[cfg(test)]
    pub(super) fn entries_for_test(&self, variable: Var) -> MapEntriesForTest {
        (
            self.variables.len(),
            self.physical.len(),
            self.introducing.len(),
            self.variables.contains_key(&variable),
            self.physical.contains(&variable),
        )
    }

    pub(super) fn stream(&self) -> &std::sync::Arc<()> {
        &self.stream
    }

    pub(super) fn activation(&self) -> &[Lit] {
        self.view.activation()
    }

    pub(super) fn transaction(&self) -> &super::super::sat::retained::RetainedCheckId {
        self.view.transaction()
    }
    /// The issuing view matches when both belong to the same retained check: selector
    /// and activation content is fixed by the check's transaction, and only the variable
    /// bound grows within it.
    pub(super) fn matches_issuer(&self, view: &CheckedSelectorView) -> bool {
        self.view.same_transaction(view) && self.view.limit() <= view.limit()
    }

    pub(super) fn new(view: CheckedSelectorView) -> Self {
        Self {
            issuer: view.transaction().clone(),
            stream: std::sync::Arc::new(()),
            bound: view.limit(),
            view,
            variables: FxHashMap::default(),
            physical: Vec::new(),
            introducing: Vec::new(),
        }
    }

    #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
    pub(super) fn refresh(&mut self, view: CheckedSelectorView) -> Result<(), CertificateError> {
        if !self.view.same_transaction(&view)
            || view.limit() < self.view.limit()
            || view
                .selector_variables()
                .any(|var| self.variables.contains_key(&var))
        {
            return Err(CertificateError::InvalidDefinition);
        }
        self.bound = self.bound.max(view.limit());
        self.view = view;
        Ok(())
    }

    /// Raises the live variable bound to a new introduction frontier; the bound only grows.
    pub(super) fn advance_bound(&mut self, bound: u32) {
        self.bound = self.bound.max(bound);
    }

    pub(super) fn check_bounds(&self, variable: Var) -> Result<(), CertificateError> {
        if !self
            .view
            .transaction()
            .matches_consuming_issuer(&self.issuer)
            || variable.0 >= self.bound
            || self.view.is_selector(variable)
        {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(())
    }

    pub(super) fn accepted_variable(
        &self,
        variable: Var,
        stream: &std::sync::Arc<()>,
    ) -> Result<u32, CertificateError> {
        self.check_bounds(variable)?;
        if !std::sync::Arc::ptr_eq(&self.stream, stream) {
            return Err(CertificateError::InvalidDefinition);
        }
        let &mapped = self
            .variables
            .get(&variable)
            .ok_or(CertificateError::InvalidDefinition)?;
        if self.physical.get(mapped as usize) != Some(&variable)
            || self.introducing.get(mapped as usize).is_none()
        {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(mapped)
    }

    pub(super) fn propose_atom(
        &mut self,
        rule: &CertificateRule,
    ) -> Result<Option<AtomProposal>, CertificateError> {
        let CertificateRule::SatAtom { variable, .. } = rule else {
            return Ok(None);
        };
        let physical = Var(*variable);
        self.check_bounds(physical)?;
        if self.variables.contains_key(&physical) {
            return Err(CertificateError::InvalidDefinition);
        }
        let dense =
            u32::try_from(self.physical.len()).map_err(|_| CertificateError::InvalidDefinition)?;
        self.variables
            .try_reserve(1)
            .map_err(|_| CertificateError::InvalidDefinition)?;
        self.physical
            .try_reserve(1)
            .map_err(|_| CertificateError::InvalidDefinition)?;
        self.introducing
            .try_reserve(1)
            .map_err(|_| CertificateError::InvalidDefinition)?;
        Ok(Some(AtomProposal { physical, dense }))
    }

    pub(super) fn commit_atom(&mut self, proposal: AtomProposal, handle: AcceptedStepId) {
        self.physical.push(proposal.physical);
        self.variables.insert(proposal.physical, proposal.dense);
        self.introducing.push(handle);
    }

    fn variable(&self, variable: u32) -> Result<u32, CertificateError> {
        self.accepted_variable(Var(variable), &self.stream)
    }

    pub(super) fn project(
        &self,
        literal: SatLiteral,
    ) -> Result<Option<SatLiteral>, CertificateError> {
        let physical = Var(literal.variable).lit(!literal.positive);
        if self.view.is_selector(physical.var()) {
            return if self.view.active_guard(physical) {
                Ok(None)
            } else {
                Err(CertificateError::InvalidDefinition)
            };
        }
        Ok(Some(SatLiteral {
            variable: self.variable(literal.variable)?,
            positive: literal.positive,
        }))
    }

    fn literal(&self, literal: &mut SatLiteral) -> Result<(), CertificateError> {
        *literal = self
            .project(*literal)?
            .ok_or(CertificateError::InvalidDefinition)?;
        Ok(())
    }

    fn clause(&self, clause: &mut SatClause) -> Result<(), CertificateError> {
        for literal in clause {
            self.literal(literal)?;
        }
        Ok(())
    }

    fn clauses(&self, clauses: &mut [SatClause]) -> Result<(), CertificateError> {
        for clause in clauses {
            self.clause(clause)?;
        }
        Ok(())
    }

    pub(super) fn rule(&self, rule: &mut CertificateRule) -> Result<(), CertificateError> {
        use crate::certify::AtomRef;
        match rule {
            CertificateRule::SatAtom { variable, .. }
            | CertificateRule::SatEqualityAtom { variable, .. } => {
                *variable = self.variable(*variable)?;
            }
            CertificateRule::SatDefinition {
                variable,
                auxiliaries,
                clauses,
                ..
            } => {
                *variable = self.variable(*variable)?;
                for (variable, _) in auxiliaries {
                    *variable = self.variable(*variable)?;
                }
                self.clauses(clauses)?;
            }
            CertificateRule::SatDefaultEncoding {
                literal,
                auxiliaries,
                clauses,
                ..
            } => {
                self.literal(literal)?;
                for (variable, _) in auxiliaries {
                    *variable = self.variable(*variable)?;
                }
                self.clauses(clauses)?;
            }
            CertificateRule::SatProxy {
                variable,
                source,
                clauses,
                ..
            } => {
                *variable = self.variable(*variable)?;
                self.literal(source)?;
                self.clauses(clauses)?;
            }
            CertificateRule::SatRoot { clause, .. }
            | CertificateRule::SatImpliedEquality { clause, .. } => self.clause(clause)?,
            CertificateRule::SatRootLowering { clauses, .. }
            | CertificateRule::SatTermIte { clauses, .. } => self.clauses(clauses)?,
            CertificateRule::SatLiteralAlias { literal, .. }
            | CertificateRule::SatReflexiveEquality { literal, .. }
            | CertificateRule::SatEqualityAlias { literal, .. } => self.literal(literal)?,
            CertificateRule::TheoryLemma { clause, .. }
            | CertificateRule::TrustedLearnedClause { clause, .. }
            | CertificateRule::Rup { clause, .. } => {
                for literal in clause {
                    if let AtomRef::SatVariable(variable) = &mut literal.atom {
                        *variable = self.variable(*variable)?;
                    }
                }
            }
            CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } => {
                for literal in &mut restriction.clause {
                    if let AtomRef::SatVariable(variable) = &mut literal.atom {
                        *variable = self.variable(*variable)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    include!("certificate_map_tests.rs");
}
