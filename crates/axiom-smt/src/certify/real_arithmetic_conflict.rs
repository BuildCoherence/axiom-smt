use std::collections::{BTreeMap, BTreeSet};

use super::{
    Clause, RealArithmeticContext, RealArithmeticEvidence, RealArithmeticRefusal, RealBound,
    RealCut, RealPremise, RealRow,
};
use crate::certify::lra_farkas;
use crate::certify::lra_farkas::LraSide;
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
                self.check_conflict(rows, bounds, &[], premises, clause)
            }
            RealArithmeticEvidence::CutConflict {
                clause: bound_clause,
                rows,
                bounds,
                cuts,
                premises,
            } => {
                if bound_clause != clause {
                    return Err(RealArithmeticRefusal::ClauseMismatch);
                }
                if cuts.is_empty() {
                    return Err(RealArithmeticRefusal::CutMismatch);
                }
                self.check_conflict(rows, bounds, cuts, premises, clause)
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
        cuts: &[RealCut],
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
        let mut cut_tags = BTreeSet::new();
        // The cuts accepted so far, which later cuts may combine; their own premises are expected already.
        let mut accepted = BTreeMap::new();
        for cut in cuts {
            if bound_index.contains_key(&cut.tag) || !cut_tags.insert(cut.tag) {
                return Err(RealArithmeticRefusal::CutMismatch);
            }
            for premise in cut.combination.iter() {
                if accepted.contains_key(&premise.tag) {
                    continue;
                }
                let bound = bound_index
                    .get(&premise.tag)
                    .ok_or(RealArithmeticRefusal::UnknownCheckedBound(premise.tag))?;
                expected.insert((bound.literal.variable, !bound.literal.positive));
            }
            self.check_cut(cut, &bound_index, &accepted)?;
            accepted.insert(cut.tag, cut);
        }
        for premise in premises {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            if cut_tags.contains(&premise.tag) {
                continue;
            }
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
        for cut in cuts {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            let variable = next_constant;
            next_constant = next_constant
                .checked_add(1)
                .ok_or(RealArithmeticRefusal::SourceTable)?;
            checker_rows.push(LraRow {
                slack: variable,
                terms: cut
                    .terms
                    .iter()
                    .map(|(variable, coefficient)| LraRowTerm {
                        variable: *variable,
                        coefficient: coefficient.clone(),
                    })
                    .collect(),
            });
            checker_bounds.push(LraBound {
                tag: cut.tag,
                variable,
                side: cut.side,
                value: cut.value.clone(),
                strict: false,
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

    /// Accepts `cut` when it states, up to a positive factor, the integer rounding of its combination of
    /// checked non-strict bounds and cuts accepted before it: the combination's coefficients are integers
    /// over integer variables, and dividing `c.x <= d` by the gcd `g` of `c` gives `(c/g).x <= floor(d/g)`.
    fn check_cut(
        &self,
        cut: &RealCut,
        bound_index: &BTreeMap<u32, &RealBound>,
        accepted: &BTreeMap<u32, &RealCut>,
    ) -> Result<(), RealArithmeticRefusal> {
        if cut.combination.is_empty() {
            return Err(RealArithmeticRefusal::CutMismatch);
        }
        let mut coefficients: BTreeMap<u32, rug::Rational> = BTreeMap::new();
        let mut constant = rug::Rational::new();
        for premise in cut.combination.iter() {
            self.control
                .poll()
                .map_err(RealArithmeticRefusal::Stopped)?;
            let (terms, side, value, strict) = if let Some(earlier) = accepted.get(&premise.tag) {
                (&earlier.terms, earlier.side, &earlier.value, false)
            } else {
                let bound = bound_index
                    .get(&premise.tag)
                    .ok_or(RealArithmeticRefusal::UnknownCheckedBound(premise.tag))?;
                (&bound.terms, bound.side, &bound.value, bound.strict)
            };
            let multiplier = premise.multiplier.to_rug();
            if strict || multiplier <= 0 {
                return Err(RealArithmeticRefusal::CutMismatch);
            }
            let signed = match side {
                LraSide::Upper => multiplier,
                LraSide::Lower => -multiplier,
            };
            for (variable, coefficient) in terms.iter() {
                *coefficients.entry(*variable).or_default() += coefficient.to_rug() * &signed;
            }
            constant += value.to_rug() * &signed;
        }
        coefficients.retain(|_, coefficient| *coefficient != 0);
        let mut divisor = rug::Integer::new();
        for (variable, coefficient) in &coefficients {
            if *variable >= self.problem_variables || !self.integer_variables.contains(variable) {
                return Err(RealArithmeticRefusal::IntegerVariable);
            }
            if *coefficient.denom() != 1 {
                return Err(RealArithmeticRefusal::IntegerRounding);
            }
            divisor.gcd_mut(coefficient.numer());
        }
        if divisor == 0 {
            return Err(RealArithmeticRefusal::CutMismatch);
        }
        let rounded = (constant / &divisor).floor();
        // The stated bound as `u.x <= w`, which must be a positive multiple of the rounded cut.
        let sign = match cut.side {
            LraSide::Upper => rug::Rational::from(1),
            LraSide::Lower => rug::Rational::from(-1),
        };
        if cut.terms.len() != coefficients.len() {
            return Err(RealArithmeticRefusal::CutMismatch);
        }
        let mut factor: Option<rug::Rational> = None;
        for ((variable, stated), (expected_variable, coefficient)) in
            cut.terms.iter().zip(&coefficients)
        {
            if variable != expected_variable {
                return Err(RealArithmeticRefusal::CutMismatch);
            }
            let ratio = stated.to_rug() * &sign * &divisor / coefficient;
            if ratio <= 0 || factor.as_ref().is_some_and(|held| *held != ratio) {
                return Err(RealArithmeticRefusal::CutMismatch);
            }
            factor = Some(ratio);
        }
        let factor = factor.ok_or(RealArithmeticRefusal::CutMismatch)?;
        if cut.value.to_rug() * &sign != factor * rounded {
            return Err(RealArithmeticRefusal::CutMismatch);
        }
        Ok(())
    }
}
