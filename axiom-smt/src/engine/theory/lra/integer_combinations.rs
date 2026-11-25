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

/// Row equations choose split directions; no derived equation becomes an assertion.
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
        return Ok(Vec::new());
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
    Ok(splits)
}

#[cfg(test)]
pub(super) mod tests;
