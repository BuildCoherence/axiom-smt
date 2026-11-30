use super::{algebra, checked_roots::View};
use crate::certify::bv_algebra::{Error, Work};
use crate::certify::bv_rewrite::{self, SubstitutionDefinition, SubstitutionGroup};
use crate::certify::bv_roots::Root;
use crate::check_control::CheckControl;
use crate::engine::bv_compose::{
    BvOutcome, Candidate, CertifiedBvOutcome, ComposeError, DecodedNode, Metrics,
};
use crate::engine::encode::bv_terminal::{BveRemains, Reason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{BvKind, BvProblem, IrId, IrKind};
use crate::term::Operator;

const MAX_WORK: usize = 16_000_000;

pub(super) struct Checked<'a> {
    source: &'a BvProblem,
    target: BvProblem,
    image: Vec<usize>,
    #[cfg(test)]
    remaining_work: usize,
    lift_limit: usize,
    #[cfg(test)]
    definitions: usize,
    #[cfg(test)]
    proof_roots: Vec<Root<IrId>>,
    #[cfg(test)]
    proof_steps: Vec<SubstitutionDefinition<IrId>>,
    #[cfg(test)]
    proof_words: Vec<(IrId, IrId)>,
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

fn literal(
    source: &BvProblem,
    positions: &FxHashMap<IrId, usize>,
    id: IrId,
    value: bool,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    work.charge(1)?;
    let node = &source.nodes()[*positions.get(&id).ok_or(Error::Invalid)?];
    if !matches!(node.kind, IrKind::BitVector(BvKind::Constant(_))) {
        return Ok(false);
    }
    let bits = node.constant.as_ref().ok_or(Error::Invalid)?;
    work.charge(bits.len())?;
    Ok(bits.iter().all(|&bit| bit == value))
}

fn opposites(
    source: &BvProblem,
    positions: &FxHashMap<IrId, usize>,
    left: IrId,
    right: IrId,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    for (negative, positive) in [(left, right), (right, left)] {
        work.charge(1)?;
        let node = &source.nodes()[*positions.get(&negative).ok_or(Error::Invalid)?];
        match (node.kind, node.arguments.as_ref()) {
            (IrKind::BitVector(BvKind::Negate), [argument]) if *argument == positive => {
                return Ok(true)
            }
            (IrKind::BitVector(BvKind::Multiply), [a, b]) => {
                for (constant, argument) in [(*a, *b), (*b, *a)] {
                    if argument == positive && literal(source, positions, constant, true, work)? {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

fn word_reductions(
    source: &BvProblem,
    positions: &FxHashMap<IrId, usize>,
    work: &mut Work<'_>,
) -> Result<Vec<(IrId, IrId)>, Error> {
    let mut zeros = FxHashMap::default();
    for node in source.nodes() {
        work.charge(1)?;
        if literal(source, positions, node.id, false, work)? {
            zeros.try_reserve(1).map_err(|_| Error::Allocation)?;
            zeros.insert(node.sort, node.id);
        }
    }
    let mut reductions = Vec::new();
    for node in source.nodes() {
        work.charge(1)?;
        let (IrKind::BitVector(BvKind::Add), [left, right]) = (node.kind, node.arguments.as_ref())
        else {
            continue;
        };
        let mut replacement = None;
        for (sum, other) in [(*left, *right), (*right, *left)] {
            if literal(source, positions, sum, false, work)? {
                replacement = Some(other);
                break;
            }
            let inner = &source.nodes()[*positions.get(&sum).ok_or(Error::Invalid)?];
            if let (IrKind::BitVector(BvKind::Add), [a, b]) = (inner.kind, inner.arguments.as_ref())
            {
                for (cancel, keep) in [(*a, *b), (*b, *a)] {
                    if opposites(source, positions, cancel, other, work)? {
                        replacement = Some(keep);
                        break;
                    }
                }
            }
            if replacement.is_some() {
                break;
            }
        }
        if replacement.is_none() && opposites(source, positions, *left, *right, work)? {
            replacement = zeros.get(&node.sort).copied();
        }
        if let Some(rhs) = replacement {
            reserve(&mut reductions, 1)?;
            reductions.push((node.id, rhs));
        }
    }
    Ok(reductions)
}

fn retain_acyclic_definitions(
    source: &BvProblem,
    positions: &FxHashMap<IrId, usize>,
    definitions: &mut Vec<SubstitutionDefinition<IrId>>,
    redirects: &mut FxHashMap<IrId, IrId>,
    dropped: &mut FxHashSet<u32>,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    if definitions.is_empty() {
        return Ok(());
    }
    let count = source.nodes().len();
    work.charge(count)?;
    let mut remaining = Vec::new();
    reserve(&mut remaining, count)?;
    remaining.resize(count, 0usize);
    work.charge(count)?;
    let mut dependents = Vec::new();
    reserve(&mut dependents, count)?;
    dependents.resize_with(count, Vec::new);
    work.charge(count)?;
    let mut ready = Vec::new();
    reserve(&mut ready, count)?;
    for (position, node) in source.nodes().iter().enumerate() {
        work.charge(1)?;
        let dependencies = match redirects.get(&node.id) {
            Some(rhs) => std::slice::from_ref(rhs),
            None => node.arguments.as_ref(),
        };
        remaining[position] = dependencies.len();
        for dependency in dependencies {
            work.charge(1)?;
            let dependency = *positions.get(dependency).ok_or(Error::Invalid)?;
            reserve(&mut dependents[dependency], 1)?;
            dependents[dependency].push(position);
        }
        if dependencies.is_empty() {
            ready.push(position);
        }
    }
    while let Some(position) = ready.pop() {
        work.charge(1)?;
        for &dependent in &dependents[position] {
            work.charge(1)?;
            remaining[dependent] = remaining[dependent].checked_sub(1).ok_or(Error::Invalid)?;
            if remaining[dependent] == 0 {
                ready.push(dependent);
            }
        }
    }
    // Cycle dependents also retain their assertions; removing variable redirects only deletes edges.
    let mut retained = 0;
    for index in 0..definitions.len() {
        work.charge(1)?;
        let definition = definitions[index];
        let position = *positions.get(&definition.variable).ok_or(Error::Invalid)?;
        if remaining[position] == 0 {
            definitions[retained] = definition;
            retained += 1;
        } else {
            redirects.remove(&definition.variable);
            dropped.remove(&definition.premise.ordinal);
        }
    }
    definitions.truncate(retained);
    Ok(())
}

fn attempt<'a>(
    source: &'a BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<Option<Checked<'a>>, Error> {
    let mut work = Work::new(control, limit);
    work.charge(0)?;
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
                || (x.width.is_some_and(|width| width.get() == 1)
                    && matches!(t.kind, IrKind::Ground(Operator::Apply(_)))
                    && t.arguments.is_empty())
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
    let word_redirects = word_reductions(source, &positions, &mut work)?;
    for &(expression, rhs) in &word_redirects {
        work.charge(1)?;
        redirects.try_reserve(1).map_err(|_| Error::Allocation)?;
        if redirects.insert(expression, rhs).is_some() {
            return Err(Error::Invalid);
        }
    }
    retain_acyclic_definitions(
        source,
        &positions,
        &mut definitions,
        &mut redirects,
        &mut dropped,
        &mut work,
    )?;
    if definitions.is_empty() && word_redirects.is_empty() {
        return Ok(None);
    }
    let (target, image) = source.bounded_substitute(&redirects, &dropped, &mut work)?;
    let lift_limit = lift_allowance(source, &target, &mut work)?;
    let group = SubstitutionGroup {
        epoch: source.epoch(),
        roots: &roots,
        definitions: &definitions,
        word_redirects: &word_redirects,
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
        #[cfg(test)]
        remaining_work: work.remaining(),
        lift_limit,
        #[cfg(test)]
        definitions: definitions.len(),
        #[cfg(test)]
        proof_roots: roots,
        #[cfg(test)]
        proof_steps: definitions,
        #[cfg(test)]
        proof_words: word_redirects,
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

    #[cfg(test)]
    pub(super) fn useful_fold(
        &self,
        folded: &algebra::Target<'_>,
        control: &CheckControl,
        limit: usize,
    ) -> Result<bool, Error> {
        self.fold_work(folded, control, limit)
            .map(|(useful, _)| useful)
    }

    #[cfg(test)]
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

#[cfg(test)]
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

    fn bind_unsat(self, _: &BvProblem, _: &BvProblem) -> Result<Self, ComposeError> {
        Ok(self)
    }
}

impl Output for (CertifiedBvOutcome, Metrics) {
    fn map_candidate(
        mut self,
        lift: impl FnOnce(&Candidate) -> Result<Candidate, Error>,
    ) -> Result<Self, ComposeError> {
        if let CertifiedBvOutcome::Satisfiable(candidate) = &self.0 {
            self.0 = match lift(candidate) {
                Ok(candidate) => CertifiedBvOutcome::Satisfiable(candidate),
                Err(Error::Stopped(reason)) => return Err(ComposeError::Stopped(reason)),
                Err(_) => CertifiedBvOutcome::CertificateUnknown(Reason::Incomplete),
            };
        }
        Ok(self)
    }

    fn bind_unsat(mut self, source: &BvProblem, target: &BvProblem) -> Result<Self, ComposeError> {
        if let CertifiedBvOutcome::Unsatisfiable(receipt) = self.0 {
            self.0 = CertifiedBvOutcome::Unsatisfiable(Box::new(receipt.through_preprocessing(
                super::CheckedPreprocessing {
                    source: source.clone(),
                    target: target.clone(),
                },
            )?));
        }
        Ok(self)
    }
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
