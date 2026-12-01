use std::collections::{BTreeMap, BTreeSet};

use crate::check_control::{CheckControl, StopReason};
use crate::engine::lra::atoms::Relation;
use crate::exact::{ExactInteger, ExactRational};

use super::super::lia::{form_branch_cut, IntegerAtom};

const MAX_VARIABLES: usize = 64;
const MAX_ROWS: usize = 64;
const MAX_RECORDS: usize = 512;
const MAX_SPLITS: usize = 32;
const MAX_BITS: u64 = 2048;

#[derive(Clone)]
struct Row {
    coefficients: Vec<ExactInteger>,
    value: ExactRational,
}

fn rational(value: ExactInteger) -> ExactRational {
    ExactRational::from_integer(value)
}

impl Row {
    fn primitive(&mut self, control: &CheckControl) -> Result<bool, StopReason> {
        if self.value.significant_bits() > MAX_BITS {
            return Ok(false);
        }
        let mut gcd = ExactInteger::from(0);
        for coefficient in &self.coefficients {
            control.poll()?;
            if coefficient.significant_bits() > MAX_BITS {
                return Ok(false);
            }
            gcd = gcd.gcd(coefficient);
        }
        let Some(first) = self.coefficients.iter().find(|value| !value.is_zero()) else {
            return Ok(false);
        };
        if first.is_negative() {
            gcd = gcd.neg();
        }
        for coefficient in &mut self.coefficients {
            control.poll()?;
            *coefficient = coefficient.div_exact(&gcd).expect("coefficient gcd");
        }
        self.value = self.value.div(&rational(gcd)).expect("nonzero row gcd");
        Ok(self.value.significant_bits() <= MAX_BITS)
    }

    fn eliminate(
        &self,
        pivot: &Self,
        column: usize,
        control: &CheckControl,
    ) -> Result<Option<Self>, StopReason> {
        let gcd = self.coefficients[column].gcd(&pivot.coefficients[column]);
        let left = pivot.coefficients[column].div_exact(&gcd).unwrap();
        let right = self.coefficients[column].div_exact(&gcd).unwrap();
        let mut coefficients = Vec::with_capacity(self.coefficients.len());
        for (coefficient, pivot_coefficient) in self.coefficients.iter().zip(&pivot.coefficients) {
            control.poll()?;
            coefficients.push(coefficient.mul(&left).sub(&pivot_coefficient.mul(&right)));
        }
        let mut row = Self {
            coefficients,
            value: self
                .value
                .mul(&rational(left))
                .sub(&pivot.value.mul(&rational(right))),
        };
        Ok(row.primitive(control)?.then_some(row))
    }

    fn terms(&self) -> Vec<(u32, ExactRational)> {
        self.coefficients
            .iter()
            .enumerate()
            .filter(|(_, coefficient)| !coefficient.is_zero())
            .map(|(variable, coefficient)| {
                (
                    u32::try_from(variable).unwrap(),
                    rational(coefficient.clone()),
                )
            })
            .collect()
    }
}

fn rows(
    records: &BTreeMap<u32, IntegerAtom>,
    variables: usize,
    control: &CheckControl,
) -> Result<Vec<Row>, StopReason> {
    let mut rows = Vec::new();
    for atom in records.values() {
        control.poll()?;
        let IntegerAtom::Atom {
            terms,
            value,
            relation: Relation::Equal,
        } = atom
        else {
            continue;
        };
        if rows.len() == MAX_ROWS {
            return Ok(Vec::new());
        }
        let mut coefficients = vec![ExactInteger::from(0); variables];
        for (variable, coefficient) in terms {
            control.poll()?;
            if coefficient.denominator() != ExactInteger::from(1) {
                return Ok(Vec::new());
            }
            coefficients[usize::try_from(*variable).unwrap()] = coefficient.numerator();
        }
        let mut row = Row {
            coefficients,
            value: value.clone(),
        };
        if row.primitive(control)? {
            rows.push(row);
        }
    }
    Ok(rows)
}

fn parallel_form(
    terms: &[(u32, ExactRational)],
    control: &CheckControl,
) -> Result<Option<Vec<(u32, ExactRational)>>, StopReason> {
    if terms.len() != 2
        || terms.iter().any(|(_, coefficient)| {
            coefficient.significant_bits() > MAX_BITS
                || coefficient.denominator() != ExactInteger::from(1)
        })
    {
        return Ok(None);
    }
    let mut first = terms[0].1.numerator();
    let mut second = terms[1].1.numerator();
    if first.is_zero() || second.is_zero() {
        return Ok(None);
    }
    if first.is_negative() {
        first = first.neg();
        second = second.neg();
    }
    let negative = second.is_negative();
    let original_numerator = second.abs();
    let limit = first.clone().max(original_numerator.clone());
    let (mut numerator, mut denominator) = (original_numerator.clone(), first.clone());
    let (mut previous_numerator, mut current_numerator) =
        (ExactInteger::from(0), ExactInteger::from(1));
    let (mut previous_denominator, mut current_denominator) =
        (ExactInteger::from(1), ExactInteger::from(0));
    let mut best = None;
    while !denominator.is_zero() {
        control.poll()?;
        let quotient = ExactInteger::from_rug(numerator.to_rug() / denominator.to_rug());
        let remainder = numerator.sub(&quotient.mul(&denominator));
        let next_numerator = quotient.mul(&current_numerator).add(&previous_numerator);
        let next_denominator = quotient
            .mul(&current_denominator)
            .add(&previous_denominator);
        let size = next_numerator.clone().max(next_denominator.clone());
        if size.mul(&size) >= limit {
            break;
        }
        let residual = original_numerator
            .mul(&next_denominator)
            .sub(&first.mul(&next_numerator))
            .abs();
        if !next_numerator.is_zero()
            && residual.mul(&next_denominator).mul(&ExactInteger::from(2)) < first
        {
            best = Some((
                next_denominator.clone(),
                if negative {
                    next_numerator.neg()
                } else {
                    next_numerator.clone()
                },
            ));
        }
        previous_numerator = current_numerator;
        current_numerator = next_numerator;
        previous_denominator = current_denominator;
        current_denominator = next_denominator;
        numerator = denominator;
        denominator = remainder;
    }
    Ok(best.map(|(first, second)| {
        vec![
            (terms[0].0, rational(first)),
            (terms[1].0, rational(second)),
        ]
    }))
}

fn approximate_candidates(
    records: &BTreeMap<u32, IntegerAtom>,
    control: &CheckControl,
) -> Result<Vec<(IntegerAtom, IntegerAtom)>, StopReason> {
    let mut sources = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut splits = Vec::new();
    for atom in records.values() {
        control.poll()?;
        let IntegerAtom::Atom {
            terms, relation, ..
        } = atom
        else {
            continue;
        };
        if matches!(relation, Relation::Equal | Relation::Distinct)
            || terms.len() != 2
            || !sources.insert(terms.clone())
        {
            continue;
        }
        if sources.len() > MAX_ROWS {
            break;
        }
        if let Some(terms) = parallel_form(terms, control)? {
            if seen.insert(terms.clone()) {
                splits.push(form_branch_cut(terms, &rational(ExactInteger::from(0))));
                if splits.len() == MAX_SPLITS {
                    break;
                }
            }
        }
    }
    Ok(splits)
}

/// Integer forms choose split directions; their generation asserts no equation.
pub(super) fn candidates(
    records: &BTreeMap<u32, IntegerAtom>,
    variables: usize,
    control: &CheckControl,
) -> Result<Vec<(IntegerAtom, IntegerAtom)>, StopReason> {
    if variables == 0 || variables > MAX_VARIABLES || records.len() > MAX_RECORDS {
        return Ok(Vec::new());
    }
    let mut rows = rows(records, variables, control)?;
    if rows.len() < 2 {
        return approximate_candidates(records, control);
    }
    let mut splits = Vec::new();
    let mut seen = BTreeSet::new();
    let mut next = 0;
    for column in 0..variables {
        control.poll()?;
        let mut selected = None;
        for (index, row) in rows.iter().enumerate().skip(next) {
            control.poll()?;
            let coefficient = &row.coefficients[column];
            if !coefficient.is_zero()
                && selected.is_none_or(|held: usize| {
                    coefficient.abs() < rows[held].coefficients[column].abs()
                })
            {
                selected = Some(index);
            }
        }
        let Some(selected) = selected else {
            continue;
        };
        rows.swap(next, selected);
        let pivot = rows[next].clone();
        for (index, row) in rows.iter_mut().enumerate() {
            control.poll()?;
            if index == next || row.coefficients[column].is_zero() {
                continue;
            }
            let Some(reduced) = row.eliminate(&pivot, column, control)? else {
                row.coefficients.fill(ExactInteger::from(0));
                continue;
            };
            *row = reduced;
            let pair = form_branch_cut(row.terms(), &row.value);
            let IntegerAtom::Atom { terms, .. } = &pair.0 else {
                unreachable!("a form split has an upper bound")
            };
            if seen.insert(terms.clone()) {
                splits.push(pair);
                if splits.len() == MAX_SPLITS {
                    return Ok(splits);
                }
            }
        }
        next += 1;
        if next == rows.len() {
            break;
        }
    }
    if splits.is_empty() {
        approximate_candidates(records, control)
    } else {
        Ok(splits)
    }
}

#[cfg(test)]
pub(super) mod tests;
