use super::checked_roots::View;
use crate::certify::bv_algebra::{self, Error, Group, Prover, Work};
use crate::certify::bv_roots::Root;
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashSet;
use crate::engine::ir::{BvKind, BvProblem, IrKind};
use crate::term::Operator;

// Optional normalization must leave search an allowance on large inputs.
const MAX_WORK: usize = 1_000_000;

pub(super) enum Target<'a> {
    Unfolded(&'a BvProblem),
    Folded(CheckedTarget<'a>),
}

pub(super) struct CheckedTarget<'a> {
    source: &'a BvProblem,
    problem: BvProblem,
}

impl Target<'_> {
    pub(super) fn source(&self) -> &BvProblem {
        match self {
            Self::Unfolded(source) => source,
            Self::Folded(accepted) => accepted.source,
        }
    }

    pub(super) fn problem(&self) -> &BvProblem {
        match self {
            Self::Unfolded(source) => source,
            Self::Folded(accepted) => &accepted.problem,
        }
    }
}

fn attempt<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Option<CheckedTarget<'a>>, Error> {
    let mut work = Work::new(control, limit);
    work.charge(0)?;
    let mut has_identity_candidate = false;
    let (mut remainder, mut mask) = (false, false);
    for node in source.nodes() {
        work.charge(1)?;
        remainder |= matches!(node.kind, IrKind::BitVector(BvKind::Urem));
        mask |= matches!(node.kind, IrKind::BitVector(BvKind::And));
        if matches!(
            node.kind,
            IrKind::BitVector(BvKind::Multiply | BvKind::Negate | BvKind::Shl)
        ) || (remainder && mask)
        {
            has_identity_candidate = true;
            break;
        }
    }
    if !has_identity_candidate {
        return Ok(None);
    }
    work.charge(source.roots().len())?;
    let mut roots = Vec::new();
    roots
        .try_reserve_exact(source.roots().len())
        .map_err(|_| Error::Allocation)?;
    roots.extend(source.roots().iter().map(|root| Root {
        ordinal: root.ordinal,
        node: root.node,
    }));
    let mut group = Group {
        epoch: source.epoch(),
        roots,
        equalities: Vec::new(),
    };
    let mut selected = FxHashSet::default();
    let mut prover = Prover::new(View(source), &mut work)?;
    for node in source.nodes() {
        work.charge(1)?;
        if node.kind == IrKind::Ground(Operator::Equal) && prover.equality(node.id, &mut work)? {
            group
                .equalities
                .try_reserve(1)
                .map_err(|_| Error::Allocation)?;
            group.equalities.push(node.id);
            selected.try_reserve(1).map_err(|_| Error::Allocation)?;
            selected.insert(node.id);
        }
    }
    if group.equalities.is_empty() {
        return Ok(None);
    }
    drop(prover);
    let target =
        source.with_true_equalities(&selected, control, &mut |count| work.charge(count))?;
    bv_algebra::check(
        View(source),
        View(&target),
        &group,
        &mut Work::new(control, limit),
    )?;
    Ok(Some(CheckedTarget {
        source,
        problem: target,
    }))
}

pub(super) fn fold<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Target<'a>, crate::check_control::StopReason> {
    match attempt(source, control, limit.min(MAX_WORK)) {
        Ok(Some(accepted)) => Ok(Target::Folded(accepted)),
        Err(Error::Stopped(reason)) => Err(reason),
        Ok(None) | Err(_) => Ok(Target::Unfolded(source)),
    }
}

#[cfg(test)]
pub(super) fn diagnostic_fold<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Target<'a>, Error> {
    Ok(match attempt(source, control, limit.min(MAX_WORK))? {
        Some(target) => Target::Folded(target),
        None => Target::Unfolded(source),
    })
}

#[cfg(test)]
#[path = "algebra_tests.rs"]
pub(super) mod tests;
