//! Finite closure checking over independently interpreted original membership languages.

use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::{NfaBudget, NfaError};

use super::stab::System;
use super::stab_cert_format::{Certificate, Tuple};
use super::stab_cert_terms::{Id, Theory};
use super::RegExpr;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Payload,
    Source,
    Initial,
    Accepting,
    Successor,
    Budget {
        operation: crate::engine::nfa::NfaOperation,
        bound: crate::engine::nfa::NfaBound,
    },
}

#[derive(Debug)]
pub(super) enum Error {
    Refused(Failure),
    Construction(NfaError),
}
impl From<Failure> for Error {
    fn from(f: Failure) -> Self {
        Self::Refused(f)
    }
}
impl From<NfaError> for Error {
    fn from(e: NfaError) -> Self {
        Self::Construction(e)
    }
}

#[derive(Clone, Debug)]
/// An accepted closure and the local membership context it refutes.
pub(crate) struct Checked {
    certificate: Certificate,
    variable: u32,
    memberships: Vec<super::stab::Membership>,
    pub(super) work: u64,
    /// The letter-chain rewrite the memberships were derived from, when they
    /// are not the system's own.
    rewrite: Option<super::stab_letter_cert::LetterRewrite>,
}

impl Checked {
    pub(crate) fn member_count(&self) -> usize {
        self.certificate.members.len()
    }

    /// Records the rewrite whose derived memberships this closure refutes.
    pub(super) fn with_rewrite(self, rewrite: super::stab_letter_cert::LetterRewrite) -> Self {
        Self {
            rewrite: Some(rewrite),
            ..self
        }
    }

    pub(crate) fn rewrite(&self) -> Option<&super::stab_letter_cert::LetterRewrite> {
        self.rewrite.as_ref()
    }

    /// The memberships the closure refutes, at their positions in the
    /// system the kernel read.
    pub(crate) fn memberships(&self) -> &[super::stab::Membership] {
        &self.memberships
    }
}

/// The supplied original memberships determine every initial component, including its polarity.
fn original_roots(
    roots: &[(&RegExpr, bool)],
    theory: &mut Theory<'_>,
) -> Result<Vec<(Vec<Id>, bool)>, Error> {
    let mut out = Vec::new();
    for &(expr, sign) in roots {
        let mut stack = vec![(expr, sign)];
        while let Some((expr, sign)) = stack.pop() {
            theory.charge(1)?;
            match expr {
                RegExpr::Comp(x) => stack.push((x, !sign)),
                RegExpr::Inter { e0, e1 } if sign => {
                    stack.push((e0, true));
                    stack.push((e1, true));
                }
                RegExpr::Union { e0, e1 } if !sign => {
                    stack.push((e0, false));
                    stack.push((e1, false));
                }
                RegExpr::Diff { e0, e1 } if sign => {
                    stack.push((e0, true));
                    stack.push((e1, false));
                }
                _ => out.push((vec![theory.original(expr)?], sign)),
            }
        }
    }
    out.sort_unstable();
    Ok(out)
}

#[cfg(test)]
fn originals(
    system: &System,
    variable: u32,
    theory: &mut Theory<'_>,
) -> Result<Vec<(Vec<Id>, bool)>, Error> {
    let roots: Vec<_> = system
        .memberships
        .iter()
        .filter(|m| m.var == variable)
        .map(|m| (&m.expr, m.positive))
        .collect();
    original_roots(&roots, theory)
}

/// Remaps syntax IDs and checks every forbidden component's dimension.
fn translate(
    raw: &Tuple,
    ids: &[Id],
    negatives: usize,
    theory: &mut Theory<'_>,
) -> Result<Tuple, Error> {
    if raw.negative.len() != negatives {
        return Err(Failure::Payload.into());
    }
    let mut convert = |xs: &[usize]| -> Result<Vec<Id>, Error> {
        theory.charge(xs.len())?;
        let mut out = xs
            .iter()
            .map(|&x| ids.get(x).copied().ok_or(Error::Refused(Failure::Payload)))
            .collect::<Result<Vec<_>, _>>()?;
        out.sort_unstable();
        out.dedup();
        Ok(out)
    };
    Ok(Tuple {
        positive: convert(&raw.positive)?,
        negative: raw
            .negative
            .iter()
            .map(|xs| convert(xs))
            .collect::<Result<_, _>>()?,
    })
}

#[derive(Default)]
struct Cover {
    rows: Vec<Tuple>,
    index: FxHashMap<Vec<Id>, Vec<usize>>,
}

impl Cover {
    /// Buckets equal positive components while retaining the exact negative-set comparison.
    fn new(rows: Vec<Tuple>, theory: &mut Theory<'_>) -> Result<Self, Error> {
        let mut index: FxHashMap<Vec<Id>, Vec<usize>> = FxHashMap::default();
        for (position, row) in rows.iter().enumerate() {
            theory.charge(row.positive.len())?;
            index
                .entry(row.positive.clone())
                .or_default()
                .push(position);
        }
        Ok(Self { rows, index })
    }
}

/// A member with fewer forbidden residuals contains the successor's language.
fn covered(target: &Tuple, members: &Cover, theory: &mut Theory<'_>) -> Result<bool, Error> {
    for positive in &target.positive {
        for forbidden in &target.negative {
            theory.charge(1)?;
            if forbidden.binary_search(positive).is_ok() {
                return Ok(true);
            }
        }
    }
    theory.charge(target.positive.len())?;
    for &position in members.index.get(&target.positive).into_iter().flatten() {
        let member = &members.rows[position];
        theory.charge(member.positive.len())?;
        if member.positive != target.positive {
            continue;
        }
        let mut smaller = true;
        for (left, right) in member.negative.iter().zip(&target.negative) {
            for x in left {
                theory.charge(1)?;
                if right.binary_search(x).is_err() {
                    smaller = false;
                    break;
                }
            }
            if !smaller {
                break;
            }
        }
        if smaller {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Closure is checked for every positive derivative choice on every local alphabet minterm.
fn successors(tuple: &Tuple, members: &Cover, theory: &mut Theory<'_>) -> Result<(), Error> {
    let roots: Vec<_> = tuple
        .positive
        .iter()
        .chain(tuple.negative.iter().flatten())
        .copied()
        .collect();
    let bounds = theory.partition(&roots)?;
    for interval in bounds.windows(2) {
        let point = interval[0];
        let mut positive = vec![Vec::new()];
        for &root in &tuple.positive {
            let derivatives = theory.step(root, point)?;
            let mut next = Vec::new();
            for row in positive {
                for &derivative in &derivatives {
                    theory.charge(row.len() + 1)?;
                    let mut row = row.clone();
                    row.push(derivative);
                    next.push(row);
                }
            }
            positive = next;
            if positive.is_empty() {
                break;
            }
        }
        if positive.is_empty() {
            continue;
        }
        let mut negative = Vec::new();
        for roots in &tuple.negative {
            let mut out = Vec::new();
            for &root in roots {
                out.extend(theory.step(root, point)?);
            }
            out.sort_unstable();
            out.dedup();
            negative.push(out);
        }
        for mut row in positive {
            theory.edge()?;
            row.sort_unstable();
            row.dedup();
            theory.charge(negative.iter().map(Vec::len).sum())?;
            let target = Tuple {
                positive: row,
                negative: negative.clone(),
            };
            if !covered(&target, members, theory)? {
                return Err(Failure::Successor.into());
            }
        }
    }
    Ok(())
}

/// Acceptance and coverage are recomputed without invoking the search or its residual operations.
pub(super) fn verify(
    system: &System,
    variable: u32,
    cert: Certificate,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Checked, Error> {
    verify_with_allowance(system, variable, cert, budget, control, None)
}

/// A producer-funded work limit leaves source binding and all closure obligations unchanged.
pub(super) fn verify_with_allowance(
    system: &System,
    variable: u32,
    cert: Certificate,
    budget: NfaBudget,
    control: &CheckControl,
    allowance: Option<u64>,
) -> Result<Checked, Error> {
    let roots: Vec<_> = system
        .memberships
        .iter()
        .filter(|m| m.var == variable)
        .map(|m| (&m.expr, m.positive))
        .collect();
    let work = verify_roots_with_allowance(&roots, &cert, budget, control, allowance)?;
    let memberships = system
        .memberships
        .iter()
        .filter(|m| m.var == variable)
        .cloned()
        .collect();
    Ok(Checked {
        certificate: cert,
        variable,
        memberships,
        work,
        rewrite: None,
    })
}

/// Signed roots supplied by the checker fix the complete closure obligation.
pub(super) fn verify_roots_with_allowance(
    roots: &[(&RegExpr, bool)],
    cert: &Certificate,
    budget: NfaBudget,
    control: &CheckControl,
    allowance: Option<u64>,
) -> Result<u64, Error> {
    let mut theory = Theory::with_allowance(budget, control, allowance)?;
    let ids = theory.payload(cert)?;
    let expected = original_roots(roots, &mut theory)?;
    let negatives = cert.components.iter().filter(|(_, sign)| !sign).count();
    let mut actual = Vec::new();
    for (roots, sign) in &cert.components {
        theory.charge(roots.len())?;
        // A regex membership has exactly one original root before derivative choices.
        if roots.len() != 1 {
            return Err(Failure::Source.into());
        }
        let id = ids
            .get(roots[0])
            .copied()
            .ok_or(Error::Refused(Failure::Payload))?;
        actual.push((vec![id], *sign));
    }
    actual.sort_unstable();
    if actual != expected {
        return Err(Failure::Source.into());
    }
    let mut members = Vec::new();
    for raw in &cert.members {
        theory.member()?;
        members.push(translate(raw, &ids, negatives, &mut theory)?);
    }
    let raw_initial = Tuple {
        positive: cert
            .components
            .iter()
            .filter(|(_, sign)| *sign)
            .flat_map(|(xs, _)| xs)
            .copied()
            .collect(),
        negative: cert
            .components
            .iter()
            .filter(|(_, sign)| !sign)
            .map(|(xs, _)| xs.clone())
            .collect(),
    };
    let initial = translate(&raw_initial, &ids, negatives, &mut theory)?;
    let members = Cover::new(members, &mut theory)?;
    if !covered(&initial, &members, &mut theory)? {
        return Err(Failure::Initial.into());
    }
    for tuple in &members.rows {
        theory.charge(tuple.positive.len() + tuple.negative.iter().map(Vec::len).sum::<usize>())?;
        let accepting = tuple.positive.iter().all(|&id| theory.epsilon[id])
            && tuple
                .negative
                .iter()
                .flatten()
                .all(|&id| !theory.epsilon[id]);
        if accepting {
            return Err(Failure::Accepting.into());
        }
        successors(tuple, &members, &mut theory)?;
    }
    theory.charge(1)?;
    Ok(theory.work)
}

#[cfg(test)]
#[path = "stab_cert_tests.rs"]
mod tests;
