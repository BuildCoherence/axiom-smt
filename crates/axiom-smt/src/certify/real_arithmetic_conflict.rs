use std::collections::{BTreeMap, BTreeSet};

use super::{
    Clause, RealArithmeticContext, RealArithmeticEvidence, RealArithmeticRefusal, RealBound,
    RealPremise, RealRow,
};
use crate::certify::lra_farkas;
use crate::certify::lra_farkas::{LraBound, LraFarkasOutcome, LraPremise, LraRow, LraRowTerm};

impl RealArithmeticContext {
    pub(crate) fn check(
        &self,
        evidence: &RealArithmeticEvidence,
        clause: &Clause,
    ) -> Result<(), RealArithmeticRefusal> {
        self.control
            .poll()
            .map_err(RealArithmeticRefusal::Stopped)?;
        match evidence {
            RealArithmeticEvidence::Conflict {
                clause: bound_clause,
                rows,
                bounds,
                premises,
            } => {
                if bound_clause != clause {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                }
                self.check_conflict(rows, bounds, premises, clause)
            }
            RealArithmeticEvidence::Split {
                clause: bound_clause,
                sources,
                literals,
            } => {
                if bound_clause != clause {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                }
                if self.integer_split(sources, literals) {
                    if Self::sat_clause(clause)? != **literals {
                        return Err(RealArithmeticRefusal::ClauseMismatch);
                    }
                    return self.check_integer_split(sources, literals);
                }
                if clause.len() != 3 || sources.len() != 3 {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                }
                let mut shape = None;
                for ((&source, &literal), expected_relation) in sources.iter().zip(literals).zip([
                    super::RealRelation::Less,
                    super::RealRelation::Greater,
                    super::RealRelation::Equal,
                ]) {
                    self.source_earned(source)?;
                    let next = self.bound_canonical(source, literal)?;
                    if next.relation != expected_relation
                        || shape.as_ref().is_some_and(|old: &super::Canonical| {
                            old.terms != next.terms || old.value != next.value
                        })
                    {
                        return Err(RealArithmeticRefusal::SplitMismatch);
                    }
                    shape = Some(next);
                }
                let actual = Self::sat_clause(clause)?;
                if actual != **literals {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                }
                Ok(())
            }
        }
    }

    fn sat_clause(clause: &Clause) -> Result<Vec<super::SatLiteral>, RealArithmeticRefusal> {
        let mut seen = BTreeSet::new();
        clause
            .iter()
            .map(|literal| {
                let super::AtomRef::SatVariable(variable) = literal.atom else {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                };
                let literal = super::SatLiteral {
                    variable,
                    positive: literal.positive,
                };
                if !seen.insert((variable, literal.positive)) {
                    return Err(RealArithmeticRefusal::ClauseMultiplicity);
                }
                Ok(literal)
            })
            .collect()
    }

    fn check_conflict(
        &self,
        rows: &[RealRow],
        bounds: &[RealBound],
        premises: &[RealPremise],
        clause: &Clause,
    ) -> Result<(), RealArithmeticRefusal> {
        let mut row_index = BTreeMap::new();
        for row in rows {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            if row.slack < self.problem_variables
                || row_index.insert(row.slack, &row.terms).is_some()
                || self
                    .rows
                    .get(&row.slack)
                    .is_none_or(|terms| *terms != row.terms)
            {
                return Err(RealArithmeticRefusal::RowMismatch);
            }
        }
        let mut bound_index = BTreeMap::new();
        for bound in bounds {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            let held = self
                .checked_bounds
                .get(&bound.tag)
                .ok_or(RealArithmeticRefusal::UnknownCheckedBound(bound.tag))?;
            if held != bound {
                return Err(RealArithmeticRefusal::BoundChanged(bound.tag));
            }
            self.source_earned(bound.source)?;
            if bound_index.insert(bound.tag, bound).is_some() {
                return Err(RealArithmeticRefusal::BoundChanged(bound.tag));
            }
            if let Some(variable) = bound.variable {
                if variable >= self.problem_variables
                    && row_index
                        .get(&variable)
                        .is_none_or(|terms| **terms != bound.terms)
                {
                    return Err(RealArithmeticRefusal::RowMismatch);
                }
            }
        }
        let mut expected = BTreeSet::new();
        for premise in premises {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            let bound = bound_index
                .get(&premise.tag)
                .ok_or(RealArithmeticRefusal::UnknownCheckedBound(premise.tag))?;
            expected.insert((bound.literal.variable, !bound.literal.positive));
        }
        let actual = Self::sat_clause(clause)?;
        if expected
            != actual
                .iter()
                .map(|literal| (literal.variable, literal.positive))
                .collect()
        {
            return Err(RealArithmeticRefusal::ClauseMismatch);
        }
        let mut checker_rows: Vec<_> = Vec::with_capacity(rows.len());
        for row in rows {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            checker_rows.push(LraRow {
                slack: row.slack,
                terms: row
                    .terms
                    .iter()
                    .map(|(variable, coefficient)| LraRowTerm {
                        variable: *variable,
                        coefficient: coefficient.clone(),
                    })
                    .collect(),
            });
        }
        let mut next_constant = rows
            .iter()
            .map(|row| row.slack)
            .chain(bounds.iter().filter_map(|bound| bound.variable))
            .max()
            .unwrap_or(self.problem_variables)
            .max(self.problem_variables)
            .checked_add(1)
            .ok_or(RealArithmeticRefusal::SourceTable)?;
        let mut checker_bounds = Vec::with_capacity(bounds.len());
        for bound in bounds {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            let variable = if let Some(variable) = bound.variable {
                variable
            } else {
                let variable = next_constant;
                next_constant = next_constant
                    .checked_add(1)
                    .ok_or(RealArithmeticRefusal::SourceTable)?;
                checker_rows.push(LraRow {
                    slack: variable,
                    terms: Vec::new(),
                });
                variable
            };
            checker_bounds.push(LraBound {
                tag: bound.tag,
                variable,
                side: bound.side,
                value: bound.value.clone(),
                strict: bound.strict,
            });
        }
        let mut checker_premises: Vec<_> = Vec::with_capacity(premises.len());
        for premise in premises {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            checker_premises.push(LraPremise {
                tag: premise.tag,
                multiplier: premise.multiplier.clone(),
            });
        }
        match lra_farkas::check(
            &checker_rows,
            &checker_bounds,
            &checker_premises,
            &self.control,
            self.budget,
        ) {
            LraFarkasOutcome::Accepted => Ok(()),
            LraFarkasOutcome::Refused(reason) => Err(RealArithmeticRefusal::Farkas(reason)),
            LraFarkasOutcome::Stopped(reason) => Err(RealArithmeticRefusal::Stopped(reason)),
            LraFarkasOutcome::Incomplete => Err(RealArithmeticRefusal::Incomplete),
        }
    }
}
