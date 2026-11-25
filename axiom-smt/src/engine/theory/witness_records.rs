use std::rc::Rc;

use crate::certify::real_arithmetic::RealArithmeticEvidence;
use crate::engine::datatype::check::Witness;
use crate::engine::hash::FxHashMap;
use crate::engine::lit::Lit;

use super::causal::Binding;
use super::plugin::{ExplanationKey, PluginId};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TheoryWitnessRecord {
    pub(crate) owner: PluginId,
    pub(crate) explanation: Option<ExplanationKey>,
    pub(crate) emitted_clause: Vec<Lit>,
    pub(crate) clause: Vec<Lit>,
    pub(crate) permutation: Vec<usize>,
    pub(crate) evidence: TheoryWitnessEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TheoryWitnessEvidence {
    Arithmetic(Box<RealArithmeticEvidence>),
    ArithmeticPropagation {
        evidence: Box<RealArithmeticEvidence>,
        binding: Rc<Binding>,
        target: Lit,
    },
    /// A datatype schema witness over the consumed clause, with the
    /// explanation key the hub captured when the clause was explained.
    Datatype {
        witness: Box<Witness>,
        binding: Rc<Binding>,
    },
}

impl TheoryWitnessEvidence {
    pub(crate) fn arithmetic(&self) -> Option<&RealArithmeticEvidence> {
        match self {
            Self::Arithmetic(evidence) | Self::ArithmeticPropagation { evidence, .. } => {
                Some(evidence)
            }
            Self::Datatype { .. } => None,
        }
    }
}

impl TheoryWitnessRecord {
    /// Binds a datatype witness, stored over `emitted`, to the clause SAT
    /// consumes: the witness is restated over the consumed literal order.
    pub(crate) fn datatype(
        owner: PluginId,
        binding: Rc<Binding>,
        emitted: Vec<Lit>,
        mut witness: Witness,
        clause: &[Lit],
    ) -> Option<Self> {
        let permutation = consumption_permutation(&emitted, clause)?;
        witness.clause = clause.to_vec();
        let record = Self {
            owner,
            explanation: Some(binding.reason),
            emitted_clause: emitted,
            clause: clause.to_vec(),
            permutation,
            evidence: TheoryWitnessEvidence::Datatype {
                witness: Box::new(witness),
                binding,
            },
        };
        record.is_bound_to(owner, clause).then_some(record)
    }

    pub(crate) fn is_bound_to(&self, owner: PluginId, clause: &[Lit]) -> bool {
        if self.owner != owner
            || self.clause != clause
            || self.clause.len() != self.emitted_clause.len()
            || self.permutation.len() != self.clause.len()
        {
            return false;
        }
        let mut seen = vec![false; self.emitted_clause.len()];
        for (actual, &original) in self.clause.iter().zip(&self.permutation) {
            let Some(used) = seen.get_mut(original) else {
                return false;
            };
            if *used || self.emitted_clause[original] != *actual {
                return false;
            }
            *used = true;
        }
        match &self.evidence {
            TheoryWitnessEvidence::Arithmetic(evidence) => match evidence.as_ref() {
                RealArithmeticEvidence::Conflict { .. } => self.explanation.is_some(),
                RealArithmeticEvidence::Split { .. } => {
                    self.explanation.is_none()
                        && self
                            .permutation
                            .iter()
                            .enumerate()
                            .all(|(index, &original)| index == original)
                }
            },
            TheoryWitnessEvidence::ArithmeticPropagation {
                evidence,
                binding,
                target,
            } => {
                matches!(evidence.as_ref(), RealArithmeticEvidence::Conflict { .. })
                    && self.explanation == Some(binding.reason)
                    && self.emitted_clause.first() == Some(target)
                    && binding.matches(self.owner, binding.reason, &self.emitted_clause)
            }
            TheoryWitnessEvidence::Datatype { witness, binding } => {
                self.explanation == Some(binding.reason)
                    && witness.clause == self.clause
                    && binding.matches(self.owner, binding.reason, &self.clause)
            }
        }
    }

    pub(crate) fn for_consumption(&self, clause: &[Lit]) -> Option<Self> {
        if !self.is_bound_to(self.owner, &self.clause) || self.clause != self.emitted_clause {
            return None;
        }
        let evidence = self.evidence.arithmetic()?;
        if matches!(evidence, RealArithmeticEvidence::Split { .. }) {
            return (self.clause == clause).then(|| self.clone());
        }
        if clause.len() != self.emitted_clause.len() {
            return None;
        }
        let permutation = consumption_permutation(&self.emitted_clause, clause)?;
        let mut record = self.clone();
        record.clause = clause.to_vec();
        record.permutation = permutation;
        let evidence = match &mut record.evidence {
            TheoryWitnessEvidence::Arithmetic(evidence)
            | TheoryWitnessEvidence::ArithmeticPropagation { evidence, .. } => evidence,
            TheoryWitnessEvidence::Datatype { .. } => return None,
        };
        let RealArithmeticEvidence::Conflict {
            clause: carried, ..
        } = evidence.as_mut()
        else {
            return None;
        };
        *carried = clause
            .iter()
            .map(|literal| crate::certify::Literal {
                atom: crate::certify::AtomRef::SatVariable(literal.var().0),
                positive: !literal.is_negated(),
            })
            .collect();
        record.is_bound_to(record.owner, clause).then_some(record)
    }
}

/// Maps each consumed literal to its position in the emitted clause.
fn consumption_permutation(emitted: &[Lit], clause: &[Lit]) -> Option<Vec<usize>> {
    if clause.len() != emitted.len() {
        return None;
    }
    // Index the emitted clause by literal: each consumed literal is
    // looked up directly instead of scanning the whole emitted clause,
    // and repeated literals take their occurrences in order.
    let mut positions: FxHashMap<Lit, Vec<usize>> =
        FxHashMap::with_capacity_and_hasher(emitted.len(), Default::default());
    for (index, &original) in emitted.iter().enumerate() {
        positions.entry(original).or_default().push(index);
    }
    let mut permutation = Vec::with_capacity(clause.len());
    for &actual in clause {
        let held = positions.get_mut(&actual)?;
        let &source = held.first()?;
        held.remove(0);
        permutation.push(source);
    }
    Some(permutation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::{AtomRef, Literal};
    use crate::engine::lit::Var;

    fn record() -> TheoryWitnessRecord {
        TheoryWitnessRecord {
            owner: PluginId::new(1),
            explanation: Some(ExplanationKey(7)),
            emitted_clause: vec![Var(1).neg(), Var(2).pos()],
            clause: vec![Var(1).neg(), Var(2).pos()],
            permutation: vec![0, 1],
            evidence: TheoryWitnessEvidence::Arithmetic(Box::new(
                RealArithmeticEvidence::Conflict {
                    clause: vec![
                        Literal::negative(AtomRef::SatVariable(1)),
                        Literal::positive(AtomRef::SatVariable(2)),
                    ]
                    .into_boxed_slice(),
                    rows: Box::new([]),
                    bounds: Box::new([]),
                    premises: Box::new([]),
                },
            )),
        }
    }

    #[test]
    fn witness_record_keeps_exact_owner_and_clause() {
        let record = record();
        assert!(record.is_bound_to(PluginId::new(1), &record.clause));
        assert!(!record.is_bound_to(PluginId::new(2), &record.clause));
    }

    #[test]
    fn witness_record_rejects_reordered_clause() {
        let record = record();
        let mut reordered = record.clause.clone();
        reordered.reverse();
        assert!(!record.is_bound_to(record.owner, &reordered));
    }

    #[test]
    fn witness_record_rejects_changed_clause_sign() {
        let record = record();
        let mut changed = record.clause.clone();
        changed[0] = !changed[0];
        assert!(!record.is_bound_to(record.owner, &changed));
    }

    #[test]
    fn witness_record_rejects_changed_clause_multiplicity() {
        let record = record();
        let mut changed = record.clause.clone();
        changed.push(changed[0]);
        assert!(!record.is_bound_to(record.owner, &changed));
    }

    #[test]
    fn conflict_witness_requires_explanation_key() {
        let mut record = record();
        record.explanation = None;
        assert!(!record.is_bound_to(record.owner, &record.clause));
    }

    #[test]
    fn witness_consumption_reorder_checks_every_signed_occurrence() {
        let original = record();
        let actual = [Var(2).pos(), Var(1).neg()];
        let consumed = original.for_consumption(&actual).unwrap();
        assert_eq!(consumed.emitted_clause, original.clause);
        assert_eq!(consumed.clause, actual);
        assert_eq!(consumed.permutation, [1, 0]);
        assert!(consumed.is_bound_to(original.owner, &actual));
        let TheoryWitnessEvidence::Arithmetic(evidence) = &consumed.evidence else {
            unreachable!()
        };
        let RealArithmeticEvidence::Conflict { clause, .. } = evidence.as_ref() else {
            unreachable!()
        };
        assert_eq!(
            clause.as_ref(),
            [
                Literal::positive(AtomRef::SatVariable(2)),
                Literal::negative(AtomRef::SatVariable(1)),
            ]
        );
    }

    #[test]
    fn witness_consumption_rejects_dropped_occurrence() {
        let original = record();
        assert!(original.for_consumption(&[original.clause[0]]).is_none());
    }

    #[test]
    fn witness_consumption_rejects_duplicate_occurrence() {
        let original = record();
        assert!(original
            .for_consumption(&[original.clause[0], original.clause[0]])
            .is_none());
    }

    #[test]
    fn witness_consumption_rejects_changed_sign() {
        let original = record();
        assert!(original
            .for_consumption(&[!original.clause[0], original.clause[1]])
            .is_none());
    }

    #[test]
    fn witness_consumption_rejects_non_bijective_permutation() {
        let mut consumed = record();
        consumed.permutation = vec![0, 0];
        assert!(!consumed.is_bound_to(consumed.owner, &consumed.clause));
    }

    #[test]
    fn witness_record_rejects_reused_emitted_literal_permutation() {
        let mut record = record();
        // The consumed clause repeats emitted literal 0 in place of literal 1:
        // permutation position 1 cannot be bound to emitted position 0 again.
        record.clause = vec![Var(1).neg(), Var(1).neg()];
        record.permutation = vec![0, 0];
        assert!(!record.is_bound_to(record.owner, &record.clause));
    }

    #[test]
    fn witness_consumption_takes_repeated_literal_occurrences_in_order() {
        let mut original = record();
        original.emitted_clause = vec![Var(1).neg(), Var(1).neg()];
        original.clause = vec![Var(1).neg(), Var(1).neg()];
        let consumed = original
            .for_consumption(&[Var(1).neg(), Var(1).neg()])
            .unwrap();
        assert_eq!(consumed.permutation, [0, 1]);
        assert!(consumed.is_bound_to(original.owner, &consumed.clause));
    }
}
