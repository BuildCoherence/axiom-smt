//! Independent checker for a linear-arithmetic simplex Farkas conflict.
//!
//! A certificate is a conflict: premises, each naming one bound by tag and carrying a
//! strictly positive multiplier. The checker rewrites every premise's bound as an
//! inequality over problem variables only (a slack is replaced by its row; a lower bound is
//! negated), then accepts exactly when the multiplier-weighted left sides carry coefficient
//! zero on every problem variable and the weighted right side is negative, or zero with a
//! strict premise. It does its own exact arithmetic and shares nothing with the simplex that
//! produced the certificate, so a certificate the simplex mis-derives is refused here.

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::check_control::{CheckControl, StopReason};
use crate::exact::{ExactInteger, ExactRational};

/// The direction a bound is asserted in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LraSide {
    /// `variable >= value`.
    Lower,
    /// `variable <= value`.
    Upper,
}

/// One term of a row: `coefficient * variable`, where `variable` is a problem variable.
#[derive(Clone, Debug)]
pub(crate) struct LraRowTerm {
    pub(crate) variable: u32,
    pub(crate) coefficient: ExactRational,
}

/// A row defining one slack variable as a sum over problem variables: `slack = sum terms`.
#[derive(Clone, Debug)]
pub(crate) struct LraRow {
    pub(crate) slack: u32,
    pub(crate) terms: Vec<LraRowTerm>,
}

/// A bound on one variable (a problem variable or a slack).
#[derive(Clone, Debug)]
pub(crate) struct LraBound {
    pub(crate) tag: u32,
    pub(crate) variable: u32,
    pub(crate) side: LraSide,
    pub(crate) value: ExactRational,
    pub(crate) strict: bool,
}

/// A premise: the bound named by `tag`, weighted by `multiplier`.
#[derive(Clone, Debug)]
pub(crate) struct LraPremise {
    pub(crate) tag: u32,
    pub(crate) multiplier: ExactRational,
}

/// The typed reason a certificate is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LraFarkasRefusal {
    /// The conflict has no premises.
    EmptyConflict,
    /// A premise's multiplier is zero or negative.
    NonPositiveMultiplier { tag: u32 },
    /// A premise's tag names no bound in the list.
    UnknownTag { tag: u32 },
    /// One tag names two bounds.
    AmbiguousTag { tag: u32 },
    /// One tag is used by two premises.
    DuplicateTag { tag: u32 },
    /// A slack is defined by two rows.
    DuplicateSlack { slack: u32 },
    /// A row's term names a slack variable.
    SlackInRow { slack: u32 },
    /// A problem variable is left with a nonzero weighted coefficient.
    ResidualCoefficient {
        variable: u32,
        coefficient: ExactRational,
    },
    /// The weighted right side is positive.
    RightSidePositive { value: ExactRational },
    /// The weighted right side is zero and no premise is strict.
    RightSideZeroNoStrict,
}

/// The verdict of a certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LraFarkasOutcome {
    Accepted,
    Refused(LraFarkasRefusal),
    Stopped(StopReason),
    Incomplete,
}

fn rational_zero() -> ExactRational {
    ExactRational::new(ExactInteger::from(0i64), ExactInteger::from(1i64))
        .expect("0/1 is well formed")
}

fn rational_one() -> ExactRational {
    ExactRational::new(ExactInteger::from(1i64), ExactInteger::from(1i64))
        .expect("1/1 is well formed")
}

fn sign(value: &ExactRational) -> i8 {
    match value.cmp(&rational_zero()) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

/// `multiplier * (polarity * base)`, where `polarity` is +1 for an upper bound and -1 for a
/// lower bound; the base is negated for the lower case before the multiplier is applied.
fn weighted(base: &ExactRational, polarity: i8, multiplier: &ExactRational) -> ExactRational {
    let signed = if polarity < 0 {
        base.neg()
    } else {
        base.clone()
    };
    signed.mul(multiplier)
}

pub(crate) fn check(
    rows: &[LraRow],
    bounds: &[LraBound],
    conflict: &[LraPremise],
    control: &CheckControl,
    budget: usize,
) -> LraFarkasOutcome {
    if conflict.is_empty() {
        return LraFarkasOutcome::Refused(LraFarkasRefusal::EmptyConflict);
    }
    for premise in conflict {
        if sign(&premise.multiplier) <= 0 {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::NonPositiveMultiplier {
                tag: premise.tag,
            });
        }
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
    }

    // Sorted (tag, bound index) pairs; one poll per bound, as before.
    let mut tag_pairs: Vec<(u32, usize)> = Vec::with_capacity(bounds.len());
    for (index, bound) in bounds.iter().enumerate() {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        tag_pairs.push((bound.tag, index));
    }
    tag_pairs.sort_unstable_by_key(|&(tag, _)| tag);
    for (i, &(tag, _)) in tag_pairs.iter().enumerate() {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        if tag_pairs.get(i + 1).is_some_and(|next| next.0 == tag) {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::AmbiguousTag { tag });
        }
    }

    let mut premise_index: Vec<usize> = Vec::with_capacity(conflict.len());
    let mut seen_tags: HashSet<u32> = HashSet::new();
    for premise in conflict {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        let Ok(found) = tag_pairs.binary_search_by_key(&premise.tag, |&(tag, _)| tag) else {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::UnknownTag { tag: premise.tag });
        };
        if !seen_tags.insert(premise.tag) {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateTag { tag: premise.tag });
        }
        premise_index.push(tag_pairs[found].1);
    }

    // Sorted (slack, row index) pairs; one poll per row, as before.
    let mut slack_pairs: Vec<(u32, usize)> = Vec::with_capacity(rows.len());
    for (index, row) in rows.iter().enumerate() {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        slack_pairs.push((row.slack, index));
    }
    slack_pairs.sort_unstable_by_key(|&(slack, _)| slack);
    for (i, &(slack, _)) in slack_pairs.iter().enumerate() {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        if slack_pairs.get(i + 1).is_some_and(|next| next.0 == slack) {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::DuplicateSlack { slack });
        }
    }

    let mut slack_row: HashMap<u32, usize> = HashMap::with_capacity(slack_pairs.len());
    for (slack, index) in slack_pairs {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        slack_row.insert(slack, index);
    }
    let mut row_names_slack: Option<u32> = None;
    for row in rows {
        if let Err(reason) = control.poll() {
            return LraFarkasOutcome::Stopped(reason);
        }
        for term in &row.terms {
            if slack_row.contains_key(&term.variable)
                && row_names_slack
                    .map(|cur| term.variable < cur)
                    .unwrap_or(true)
            {
                row_names_slack = Some(term.variable);
            }
        }
    }
    if let Some(slack) = row_names_slack {
        return LraFarkasOutcome::Refused(LraFarkasRefusal::SlackInRow { slack });
    }

    let one = rational_one();
    let mut coeff: BTreeMap<u32, ExactRational> = BTreeMap::new();
    let mut right: ExactRational = rational_zero();
    let mut any_strict = false;
    let mut visited: usize = 0;

    if let Err(reason) = control.poll() {
        return LraFarkasOutcome::Stopped(reason);
    }
    for (premise, bound_index) in conflict.iter().zip(premise_index.iter()) {
        let bound = &bounds[*bound_index];
        let polarity: i8 = if bound.side == LraSide::Upper { 1 } else { -1 };
        let left_terms: Vec<(u32, &ExactRational)> = match slack_row.get(&bound.variable) {
            Some(row_index) => rows[*row_index]
                .terms
                .iter()
                .map(|term| (term.variable, &term.coefficient))
                .collect(),
            None => vec![(bound.variable, &one)],
        };
        for (variable, base) in left_terms {
            visited += 1;
            if visited > budget {
                return LraFarkasOutcome::Incomplete;
            }
            if let Err(reason) = control.poll() {
                return LraFarkasOutcome::Stopped(reason);
            }
            let contribution = weighted(base, polarity, &premise.multiplier);
            match coeff.get_mut(&variable) {
                Some(existing) => *existing = existing.add(&contribution),
                None => {
                    coeff.insert(variable, contribution);
                }
            }
        }
        right = right.add(&weighted(&bound.value, polarity, &premise.multiplier));
        any_strict = any_strict || bound.strict;
    }

    for (variable, value) in &coeff {
        if sign(value) != 0 {
            return LraFarkasOutcome::Refused(LraFarkasRefusal::ResidualCoefficient {
                variable: *variable,
                coefficient: value.clone(),
            });
        }
    }

    match sign(&right) {
        -1 => LraFarkasOutcome::Accepted,
        0 => {
            if any_strict {
                LraFarkasOutcome::Accepted
            } else {
                LraFarkasOutcome::Refused(LraFarkasRefusal::RightSideZeroNoStrict)
            }
        }
        _ => LraFarkasOutcome::Refused(LraFarkasRefusal::RightSidePositive { value: right }),
    }
}

#[cfg(test)]
#[path = "lra_farkas_stop_tests.rs"]
mod stop_tests;
#[cfg(test)]
#[path = "lra_farkas_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "lra_farkas_table_tests.rs"]
mod table_tests;
