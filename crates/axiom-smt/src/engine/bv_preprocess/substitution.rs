use super::{algebra, checked_roots::View};
use crate::certify::bv_algebra::{Error, Work};
use crate::certify::bv_rewrite::{self, SubstitutionDefinition, SubstitutionGroup};
use crate::certify::bv_roots::Root;
use crate::check_control::CheckControl;
use crate::engine::bv_compose::{BvOutcome, Candidate, ComposeError, DecodedNode, Metrics};
use crate::engine::encode::bv_terminal::{BveRemains, Reason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{BvKind, BvProblem, IrId, IrKind};
use crate::term::Operator;

const MAX_WORK: usize = 1_000_000;

pub(super) struct Checked<'a> {
    source: &'a BvProblem,
    target: BvProblem,
    image: Vec<usize>,
    remaining_work: usize,
    lift_limit: usize,
    #[cfg(test)]
    definitions: usize,
    #[cfg(test)]
    proof_roots: Vec<Root<IrId>>,
    #[cfg(test)]
    proof_steps: Vec<SubstitutionDefinition<IrId>>,
    #[cfg(test)]
    producer_work: usize,
}

fn reserve<T>(values: &mut Vec<T>, count: usize) -> Result<(), Error> {
    values.try_reserve(count).map_err(|_| Error::Allocation)
}

fn positions(source: &BvProblem, work: &mut Work<'_>) -> Result<FxHashMap<IrId, usize>, Error> {
    work.charge(source.nodes().len())?;
    let mut result = FxHashMap::default();
    result
        .try_reserve(source.nodes().len())
        .map_err(|_| Error::Allocation)?;
    for (position, node) in source.nodes().iter().enumerate() {
        work.charge(0)?;
        if result.insert(node.id, position).is_some() {
            return Err(Error::Invalid);
        }
    }
    Ok(result)
}

fn lift_allowance(
    source: &BvProblem,
    target: &BvProblem,
    work: &mut Work<'_>,
) -> Result<usize, Error> {
    let mut total = 0usize;
    for problem in [source, target] {
        for node in problem.nodes() {
            let bits = usize::try_from(node.width.map_or(1, |width| width.get()))
                .map_err(|_| Error::Limit)?;
            let count = bits.checked_add(4).ok_or(Error::Limit)?;
            work.charge(count)?;
            total = total.checked_add(count).ok_or(Error::Limit)?;
        }
    }
    Ok(total)
}

fn attempt<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Option<Checked<'a>>, Error> {
    let mut work = Work::new(control, limit);
    work.charge(0)?;
    let mut has_product = false;
    for node in source.nodes() {
        work.charge(1)?;
        if matches!(
            node.kind,
            IrKind::BitVector(BvKind::Multiply | BvKind::Negate | BvKind::Shl)
        ) {
            has_product = true;
            break;
        }
    }
    if !has_product {
        return Ok(None);
    }
    let positions = positions(source, &mut work)?;
    let mut definitions = Vec::new();
    let mut roots = Vec::new();
    work.charge(source.roots().len())?;
    reserve(&mut roots, source.roots().len())?;
    let mut redirects = FxHashMap::default();
    let mut dropped = FxHashSet::default();
    for root in source.roots() {
        work.charge(1)?;
        let premise = Root {
            ordinal: root.ordinal,
            node: root.node,
        };
        roots.push(premise);
        let node = source
            .nodes()
            .get(*positions.get(&root.node).ok_or(Error::Invalid)?)
            .ok_or(Error::Invalid)?;
        let [left, right] = node.arguments.as_ref() else {
            continue;
        };
        if node.kind != IrKind::Ground(Operator::Equal)
            || node.sort != source.bool_sort()
            || node.width.is_some()
            || node.constant.is_some()
        {
            continue;
        }
        for (variable, rhs) in [(*left, *right), (*right, *left)] {
            work.charge(1)?;
            let x = source
                .nodes()
                .get(*positions.get(&variable).ok_or(Error::Invalid)?)
                .ok_or(Error::Invalid)?;
            let t = source
                .nodes()
                .get(*positions.get(&rhs).ok_or(Error::Invalid)?)
                .ok_or(Error::Invalid)?;
            if variable == rhs
                || redirects.contains_key(&variable)
                || !matches!(x.kind, IrKind::Ground(Operator::Apply(_)))
                || !x.arguments.is_empty()
                || x.constant.is_some()
                || x.width.is_none()
                || x.width != t.width
                || x.sort != t.sort
            {
                continue;
            }
            reserve(&mut definitions, 1)?;
            redirects.try_reserve(1).map_err(|_| Error::Allocation)?;
            dropped.try_reserve(1).map_err(|_| Error::Allocation)?;
            definitions.push(SubstitutionDefinition {
                premise,
                variable,
                rhs,
            });
            redirects.insert(variable, rhs);
            dropped.insert(root.ordinal);
            break;
        }
    }
    if definitions.is_empty() {
        return Ok(None);
    }
    let (target, image) = source.bounded_substitute(&redirects, &dropped, &mut work)?;
    let lift_limit = lift_allowance(source, &target, &mut work)?;
    let group = SubstitutionGroup {
        epoch: source.epoch(),
        roots: &roots,
        definitions: &definitions,
        image: &image,
    };
    bv_rewrite::check_substitution(View(source), View(&target), &group, control, limit).map_err(
        |error| match error {
            crate::certify::bv_roots::Error::Stopped(reason) => Error::Stopped(reason),
            _ => Error::Invalid,
        },
    )?;
    Ok(Some(Checked {
        source,
        target,
        image,
        remaining_work: work.remaining(),
        lift_limit,
        #[cfg(test)]
        definitions: definitions.len(),
        #[cfg(test)]
        proof_roots: roots,
        #[cfg(test)]
        proof_steps: definitions,
        #[cfg(test)]
        producer_work: limit - work.remaining(),
    }))
}

pub(super) fn prepare<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Option<Checked<'a>>, crate::check_control::StopReason> {
    match attempt(source, control, limit.min(MAX_WORK)) {
        Ok(target) => Ok(target),
        Err(Error::Stopped(reason)) => Err(reason),
        Err(_) => Ok(None),
    }
}

impl Checked<'_> {
    pub(super) fn problem(&self) -> &BvProblem {
        &self.target
    }

    pub(super) fn useful_fold(
        &self,
        folded: &algebra::Target<'_>,
        control: &CheckControl,
        limit: usize,
    ) -> Result<bool, Error> {
        self.fold_work(folded, control, limit)
            .map(|(useful, _)| useful)
    }

    fn fold_work(
        &self,
        folded: &algebra::Target<'_>,
        control: &CheckControl,
        limit: usize,
    ) -> Result<(bool, usize), Error> {
        if !std::ptr::eq(folded.source(), &self.target) {
            return Err(Error::Invalid);
        }
        let allowance = self.remaining_work.min(limit.min(MAX_WORK));
        let mut work = Work::new(control, allowance);
        let useful = reachable_folds(&self.target, folded.problem(), &mut work)? > 0;
        Ok((useful, allowance - work.remaining()))
    }

    fn lift(
        &self,
        folded: &algebra::Target<'_>,
        candidate: &Candidate,
        control: &CheckControl,
        limit: usize,
    ) -> Result<Candidate, Error> {
        if !std::ptr::eq(folded.source(), &self.target) {
            return Err(Error::Invalid);
        }
        let target = folded.problem();
        let mut work = Work::new(control, self.lift_limit.min(limit.min(MAX_WORK)));
        work.charge(0)?;
        if self.image.len() != self.source.nodes().len()
            || candidate.nodes.len() != target.nodes().len()
        {
            return Err(Error::Invalid);
        }
        let mut decoded_positions = FxHashMap::default();
        work.charge(candidate.nodes.len())?;
        decoded_positions
            .try_reserve(candidate.nodes.len())
            .map_err(|_| Error::Allocation)?;
        for (position, node) in candidate.nodes.iter().enumerate() {
            work.charge(1)?;
            if decoded_positions.insert(node.source, position).is_some() {
                return Err(Error::Invalid);
            }
        }
        for node in target.nodes() {
            work.charge(1)?;
            let value = candidate
                .nodes
                .get(*decoded_positions.get(&node.id).ok_or(Error::Invalid)?)
                .ok_or(Error::Invalid)?;
            if value.width != node.width.map(|w| w.get())
                || value.bits.len()
                    != usize::try_from(value.width.unwrap_or(1)).map_err(|_| Error::Invalid)?
            {
                return Err(Error::Invalid);
            }
        }
        let mut nodes = Vec::new();
        reserve(&mut nodes, self.source.nodes().len())?;
        for (position, source) in self.source.nodes().iter().enumerate() {
            work.charge(1)?;
            let mapped = target
                .nodes()
                .get(*self.image.get(position).ok_or(Error::Invalid)?)
                .ok_or(Error::Invalid)?;
            if source.sort != mapped.sort || source.width != mapped.width {
                return Err(Error::Invalid);
            }
            let value = candidate
                .nodes
                .get(*decoded_positions.get(&mapped.id).ok_or(Error::Invalid)?)
                .ok_or(Error::Invalid)?;
            work.charge(value.bits.len())?;
            let mut bits = Vec::new();
            reserve(&mut bits, value.bits.len())?;
            bits.extend_from_slice(&value.bits);
            nodes.push(DecodedNode {
                source: source.id,
                width: source.width.map(|w| w.get()),
                bits,
            });
        }
        Ok(Candidate { nodes })
    }

    pub(super) fn finish<T: Output>(
        &self,
        folded: &algebra::Target<'_>,
        output: T,
        control: &CheckControl,
        limit: usize,
    ) -> Result<T, ComposeError> {
        output.map_candidate(|candidate| self.lift(folded, candidate, control, limit))
    }
}

fn reachable_folds(
    source: &BvProblem,
    target: &BvProblem,
    work: &mut Work<'_>,
) -> Result<usize, Error> {
    if source.nodes().len() != target.nodes().len() {
        return Err(Error::Invalid);
    }
    let positions = positions(source, work)?;
    let mut seen = Vec::new();
    work.charge(source.nodes().len())?;
    reserve(&mut seen, source.nodes().len())?;
    seen.resize(source.nodes().len(), false);
    let mut pending = Vec::new();
    reserve(&mut pending, source.roots().len())?;
    for root in source.roots() {
        work.charge(1)?;
        pending.push(*positions.get(&root.node).ok_or(Error::Invalid)?);
    }
    let mut count = 0usize;
    while let Some(position) = pending.pop() {
        work.charge(1)?;
        let visited = seen.get_mut(position).ok_or(Error::Invalid)?;
        if *visited {
            continue;
        }
        *visited = true;
        let node = source.nodes().get(position).ok_or(Error::Invalid)?;
        let to = target.nodes().get(position).ok_or(Error::Invalid)?;
        if node.kind == IrKind::Ground(Operator::Equal)
            && matches!(node.arguments.as_ref(), [left, right] if left != right)
            && to.kind == IrKind::Ground(Operator::BoolConst(true))
        {
            count += 1;
        }
        work.charge(node.arguments.len())?;
        reserve(&mut pending, node.arguments.len())?;
        for child in &node.arguments {
            pending.push(*positions.get(child).ok_or(Error::Invalid)?);
        }
    }
    Ok(count)
}

pub(super) trait Output: Sized {
    fn map_candidate(
        self,
        lift: impl FnOnce(&Candidate) -> Result<Candidate, Error>,
    ) -> Result<Self, ComposeError>;
}

impl Output for (BvOutcome, Metrics, Option<BveRemains>) {
    fn map_candidate(
        mut self,
        lift: impl FnOnce(&Candidate) -> Result<Candidate, Error>,
    ) -> Result<Self, ComposeError> {
        if let BvOutcome::Satisfiable(candidate) = &self.0 {
            self.0 = match lift(candidate) {
                Ok(candidate) => BvOutcome::Satisfiable(candidate),
                Err(Error::Stopped(reason)) => return Err(ComposeError::Stopped(reason)),
                Err(_) => BvOutcome::CertificateUnknown(Reason::Incomplete),
            };
        }
        Ok(self)
    }
}

impl Output for Option<Candidate> {
    fn map_candidate(
        self,
        lift: impl FnOnce(&Candidate) -> Result<Candidate, Error>,
    ) -> Result<Self, ComposeError> {
        match self {
            Some(candidate) => match lift(&candidate) {
                Ok(candidate) => Ok(Some(candidate)),
                Err(Error::Stopped(reason)) => Err(ComposeError::Stopped(reason)),
                Err(_) => Ok(None),
            },
            None => Ok(None),
        }
    }
}

#[cfg(test)]
impl Output for () {
    fn map_candidate(
        self,
        _: impl FnOnce(&Candidate) -> Result<Candidate, Error>,
    ) -> Result<Self, ComposeError> {
        Ok(())
    }
}

#[cfg(test)]
#[path = "substitution_tests.rs"]
mod tests;
