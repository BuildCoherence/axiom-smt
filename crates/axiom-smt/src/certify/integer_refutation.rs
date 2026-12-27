use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::check_control::CheckControl;

use super::lrat::{ClauseValidity, LratChecker, PreparedClauses};
use super::real_arithmetic::{
    RealArithmeticContext, RealArithmeticEvidence, RealArithmeticRefusal, RealBooleanStep,
};
use super::schema::{
    AcceptedClauseId, AcceptedStepId, AtomRef, CertificateError, Clause, SatLiteral, ScopeId,
    StepId,
};

type ClauseKey = Vec<(u32, bool)>;

struct Parents {
    hints: Box<[AcceptedClauseId]>,
    root: Option<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct IntegerReceipt {
    binding: Rc<()>,
    support: Box<[usize]>,
}

impl IntegerReceipt {
    pub(crate) fn verifies(&self, binding: &Rc<()>, control: &CheckControl) -> bool {
        Rc::ptr_eq(&self.binding, binding) && control.poll().is_ok()
    }

    pub(crate) fn support(&self) -> &[usize] {
        &self.support
    }
}

pub(crate) struct IntegerRefutation {
    context: RealArithmeticContext,
    binding: Rc<()>,
    control: Rc<CheckControl>,
    stream: u64,
    lrat: LratChecker,
    parents: Vec<Parents>,
    live: BTreeMap<ClauseKey, Vec<AcceptedClauseId>>,
    keys: BTreeMap<AcceptedClauseId, ClauseKey>,
    atoms: BTreeSet<u32>,
    next_original: usize,
    semantic_refusal: Option<RealArithmeticRefusal>,
    poisoned: bool,
    finalized: bool,
}

impl IntegerRefutation {
    pub(crate) fn new(
        context: RealArithmeticContext,
        binding: Rc<()>,
        control: Rc<CheckControl>,
    ) -> Self {
        let stream = super::checker::new_stream();
        Self {
            context,
            binding,
            control,
            stream,
            lrat: LratChecker::new(stream),
            parents: Vec::new(),
            live: BTreeMap::new(),
            keys: BTreeMap::new(),
            atoms: BTreeSet::new(),
            next_original: 0,
            semantic_refusal: None,
            poisoned: false,
            finalized: false,
        }
    }

    pub(crate) fn context_mut(&mut self) -> &mut RealArithmeticContext {
        &mut self.context
    }

    pub(crate) fn semantic_refusal(&self) -> Option<&RealArithmeticRefusal> {
        self.semantic_refusal.as_ref()
    }

    fn guard(&self) -> Result<(), CertificateError> {
        if self.poisoned {
            return Err(CertificateError::StreamPoisoned);
        }
        if self.finalized {
            return Err(CertificateError::AlreadyFinalized);
        }
        self.control
            .poll()
            .map_err(|_| CertificateError::CheckMismatch)
    }

    fn reject<T>(&mut self, error: CertificateError) -> Result<T, CertificateError> {
        self.poisoned = true;
        Err(error)
    }

    fn next_step(&self) -> Result<StepId, CertificateError> {
        u32::try_from(self.parents.len())
            .ok()
            .filter(|&index| index < u32::MAX)
            .map(StepId::new)
            .ok_or(CertificateError::StepIdentityExhausted)
    }

    fn key(clause: &Clause) -> Result<ClauseKey, CertificateError> {
        let mut key = Vec::with_capacity(clause.len());
        for literal in clause {
            let AtomRef::SatVariable(variable) = literal.atom else {
                return Err(CertificateError::InvalidRupClause);
            };
            key.push((variable, literal.positive));
        }
        key.sort_unstable();
        key.dedup();
        Ok(key)
    }

    fn register(
        &mut self,
        clauses: &[Clause],
        prepared: PreparedClauses,
        hints: Box<[AcceptedClauseId]>,
        root: Option<usize>,
    ) -> Result<(), CertificateError> {
        let step = self.next_step()?;
        let keys = clauses
            .iter()
            .map(Self::key)
            .collect::<Result<Vec<_>, _>>()?;
        if keys.len() > u32::MAX as usize {
            return Err(CertificateError::StepIdentityExhausted);
        }
        self.control
            .poll()
            .map_err(|_| CertificateError::CheckMismatch)?;
        self.lrat
            .register_step(step, prepared, ClauseValidity::Scope(ScopeId::FULL));
        self.parents.push(Parents { hints, root });
        for (index, key) in keys.into_iter().enumerate() {
            let accepted =
                AcceptedClauseId::new(AcceptedStepId::new(self.stream, step), index as u32);
            self.atoms.extend(key.iter().map(|&(variable, _)| variable));
            self.live.entry(key.clone()).or_default().push(accepted);
            self.keys.insert(accepted, key);
        }
        Ok(())
    }

    pub(crate) fn boolean(&mut self, step: &RealBooleanStep) -> Result<(), CertificateError> {
        self.guard()?;
        if matches!(
            step,
            RealBooleanStep::Lemma { .. } | RealBooleanStep::Assumption { .. }
        ) {
            return self.reject(CertificateError::InvalidOriginalRoot);
        }
        let root = match step {
            RealBooleanStep::Assertion { position, .. } if *position != self.next_original => {
                return self.reject(CertificateError::InvalidOriginalRoot);
            }
            RealBooleanStep::Assertion { position, .. } => Some(*position),
            _ => None,
        };
        let result = (|| {
            let clauses = self.context.check_boolean_step(step).map_err(|reason| {
                self.semantic_refusal = Some(reason);
                CertificateError::InvalidTheoryLemma
            })?;
            let prepared = self.lrat.prepare_clauses(&clauses)?;
            self.register(&clauses, prepared, Box::new([]), root)?;
            if root.is_some() {
                self.next_original += 1;
            }
            Ok(())
        })();
        result.or_else(|error| self.reject(error))
    }

    pub(crate) fn arithmetic(
        &mut self,
        evidence: &RealArithmeticEvidence,
        clause: &Clause,
    ) -> Result<(), CertificateError> {
        self.guard()?;
        let result = (|| {
            self.context.check(evidence, clause).map_err(|reason| {
                self.semantic_refusal = Some(reason);
                CertificateError::InvalidTheoryLemma
            })?;
            if self.live.contains_key(&Self::key(clause)?) {
                return self.guard();
            }
            let clauses = std::slice::from_ref(clause);
            let prepared = self.lrat.prepare_clauses(clauses)?;
            self.register(clauses, prepared, Box::new([]), None)
        })();
        result.or_else(|error| self.reject(error))
    }

    pub(crate) fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        if self.guard().is_err() {
            return None;
        }
        let mut key: ClauseKey = clause
            .iter()
            .map(|literal| (literal.variable, literal.positive))
            .collect();
        key.sort_unstable();
        key.dedup();
        self.live.get(&key)?.last().copied()
    }

    /// The arithmetic checker derives the exclusion clause from original
    /// roots. The Boolean proof must still have every premise as a live
    /// unit and derive the empty clause by ordered RUP.
    pub(crate) fn refute_assertions(&mut self) -> Result<bool, CertificateError> {
        self.guard()?;
        let Some(units) = self.context.conflict_premises() else {
            return Ok(false);
        };
        let mut hints = Vec::new();
        let mut negated = Vec::new();
        let mut seen = BTreeSet::new();
        for unit in units {
            if !seen.insert(unit.variable) {
                return Ok(false);
            }
            let Some(id) = self.accepted_clause(&[unit]) else {
                return Ok(false);
            };
            hints.push(id);
            negated.push(SatLiteral {
                positive: !unit.positive,
                ..unit
            });
        }
        if self.accepted_clause(&negated).is_none() {
            let conflict: Clause = negated
                .iter()
                .map(|lit| super::Literal {
                    atom: AtomRef::SatVariable(lit.variable),
                    positive: lit.positive,
                })
                .collect();
            let clauses = std::slice::from_ref(&conflict);
            let prepared = self.lrat.prepare_clauses(clauses)?;
            self.register(clauses, prepared, Box::new([]), None)?;
        }
        hints.push(
            self.accepted_clause(&negated)
                .ok_or(CertificateError::InvalidTheoryLemma)?,
        );
        self.rup(&Box::default(), &hints)?;
        Ok(true)
    }

    pub(crate) fn rup(
        &mut self,
        clause: &Clause,
        hints: &[AcceptedClauseId],
    ) -> Result<(), CertificateError> {
        self.guard()?;
        let result = (|| {
            let key = Self::key(clause)?;
            if key
                .iter()
                .any(|&(variable, _)| !self.atoms.contains(&variable))
            {
                return Err(CertificateError::InvalidRupClause);
            }
            let current = self.next_step()?;
            for &hint in hints {
                let validity = self.lrat.hint_validity(hint, current)?;
                if !matches!(validity, ClauseValidity::Scope(ScopeId::FULL)) {
                    return Err(CertificateError::RupHintScopeMismatch);
                }
            }
            let prepared = self.lrat.check_rup(current, clause, hints)?;
            self.register(std::slice::from_ref(clause), prepared, hints.into(), None)
        })();
        result.or_else(|error| self.reject(error))
    }

    pub(crate) fn delete(&mut self, clauses: &[AcceptedClauseId]) -> Result<(), CertificateError> {
        self.guard()?;
        let result = (|| {
            let current = self.next_step()?;
            let mut unique = BTreeSet::new();
            for &clause in clauses {
                self.lrat.hint_validity(clause, current)?;
                if !unique.insert(clause) {
                    return Err(CertificateError::DuplicateDeletion);
                }
            }
            self.lrat.delete_clauses(clauses);
            for clause in clauses {
                if let Some(key) = self.keys.remove(clause) {
                    if let Some(ids) = self.live.get_mut(&key) {
                        ids.retain(|id| id != clause);
                        if ids.is_empty() {
                            self.live.remove(&key);
                        }
                    }
                }
            }
            Ok(())
        })();
        result.or_else(|error| self.reject(error))
    }

    pub(crate) fn finish(&mut self) -> Result<IntegerReceipt, CertificateError> {
        self.guard()?;
        let result = (|| {
            let final_clause = self
                .live
                .get(&Vec::new())
                .and_then(|ids| ids.last())
                .copied()
                .ok_or(CertificateError::FinalConflictExpected)?;
            if !matches!(
                self.lrat
                    .empty_clause_validity(final_clause, self.next_step()?)?,
                ClauseValidity::Scope(ScopeId::FULL)
            ) {
                return Err(CertificateError::FinalConflictExpected);
            }
            let mut support = BTreeSet::new();
            let mut visited = BTreeSet::new();
            let mut pending = vec![final_clause];
            while let Some(clause) = pending.pop() {
                self.control
                    .poll()
                    .map_err(|_| CertificateError::CheckMismatch)?;
                let step = clause.premise.step().index() as usize;
                if visited.insert(step) {
                    let parents = &self.parents[step];
                    support.extend(parents.root);
                    pending.extend_from_slice(&parents.hints);
                }
            }
            self.control
                .poll()
                .map_err(|_| CertificateError::CheckMismatch)?;
            self.finalized = true;
            Ok(IntegerReceipt {
                binding: self.binding.clone(),
                support: support.into_iter().collect(),
            })
        })();
        result.or_else(|error| self.reject(error))
    }
}

#[cfg(test)]
#[path = "integer_refutation_tests.rs"]
mod tests;
