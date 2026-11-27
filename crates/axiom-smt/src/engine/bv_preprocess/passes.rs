#[cfg(test)]
pub(super) use crate::certify::bv_roots::EXPANDED_PATHS;

use super::*;
use crate::engine::ir::{BvRootOccurrence, BvSourceNode, IrKind};
use crate::term::Operator;

pub(super) fn positions(
    nodes: &[BvSourceNode],
    walk: &mut Walk<'_>,
) -> Result<FxHashMap<IrId, usize>, StopReason> {
    let mut pos = FxHashMap::default();
    for (index, node) in nodes.iter().enumerate() {
        walk.visit()?;
        pos.insert(node.id, index);
    }
    Ok(pos)
}

pub(super) fn flatten_roots(
    problem: &BvProblem,
    walk: &mut Walk<'_>,
) -> Result<Vec<BvRootOccurrence>, StopReason> {
    let nodes = problem.nodes();
    let pos = positions(nodes, walk)?;
    let mut pending = Vec::new();
    for root in problem.roots().iter().rev() {
        walk.visit()?;
        pending.push(root.node);
    }
    let mut roots = Vec::new();
    while let Some(node_id) = pending.pop() {
        walk.visit()?;
        let node = &nodes[pos[&node_id]];
        if let IrKind::Ground(Operator::And) = node.kind {
            for &argument in node.arguments.iter().rev() {
                walk.visit()?;
                pending.push(argument);
            }
        } else {
            roots.push(BvRootOccurrence {
                ordinal: u32::try_from(roots.len()).expect("root ordinals fit u32"),
                node: node_id,
            });
        }
    }
    Ok(roots)
}

pub(super) fn normalize(
    original: &BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<
    (
        Vec<BvRootOccurrence>,
        Vec<crate::certify::bv_roots::Step<IrId>>,
    ),
    crate::certify::bv_roots::Error,
> {
    use crate::certify::bv_roots::{Action, Error, PathBuilder, Root, Rule, Step};
    #[cfg(test)]
    if EXPANDED_PATHS.with(std::cell::Cell::get) {
        return super::expanded_paths::normalize_expanded(original, control, limit);
    }

    let mut spent = 0usize;
    #[cfg(test)]
    let counted_clock = control.origin().is_none();
    let mut visit = |count: usize| {
        // Synthetic clocks count the logical visits represented by a bulk charge.
        #[cfg(test)]
        if counted_clock {
            for _ in 0..count {
                control.poll().map_err(Error::Stopped)?;
                if spent >= limit {
                    return Err(Error::WorkLimit { limit });
                }
                spent += 1;
            }
            return Ok(());
        }
        control.poll().map_err(Error::Stopped)?;
        if count > limit.saturating_sub(spent) {
            return Err(Error::WorkLimit { limit });
        }
        spent += count;
        Ok(())
    };
    let nodes = original.nodes();
    let mut index = FxHashMap::default();
    for (position, node) in nodes.iter().enumerate() {
        visit(1)?;
        if index.insert(node.id, position).is_some() {
            return Err(Error::InvalidOriginal);
        }
    }
    for (position, node) in nodes.iter().enumerate() {
        visit(1)?;
        match node.kind {
            IrKind::Ground(Operator::And)
                if node.sort != original.bool_sort()
                    || node.width.is_some()
                    || node.arguments.len() < 2
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            IrKind::Ground(Operator::BoolConst(_))
                if node.sort != original.bool_sort()
                    || node.width.is_some()
                    || !node.arguments.is_empty()
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            _ => {}
        }
        for argument in &node.arguments {
            visit(1)?;
            let child = *index.get(argument).ok_or(Error::InvalidOriginal)?;
            if child >= position {
                return Err(Error::InvalidOriginal);
            }
            if node.kind == IrKind::Ground(Operator::And) {
                let child = nodes.get(child).ok_or(Error::InvalidOriginal)?;
                if child.sort != original.bool_sort() || child.width.is_some() {
                    return Err(Error::InvalidBoolean);
                }
            }
        }
    }
    let mut ordinals = FxHashSet::default();
    let mut roots = Vec::new();
    let mut records = Vec::new();
    let mut frames = Vec::new();
    let mut path = Vec::new();
    let mut tails = Vec::new();
    let mut builder = PathBuilder::default();
    for source in original.roots() {
        visit(1)?;
        if !ordinals.insert(source.ordinal) {
            return Err(Error::InvalidOriginal);
        }
        let position = *index.get(&source.node).ok_or(Error::InvalidOriginal)?;
        let source_node = nodes.get(position).ok_or(Error::InvalidOriginal)?;
        if source_node.sort != original.bool_sort() || source_node.width.is_some() {
            return Err(Error::InvalidBoolean);
        }
        frames.push((position, 0usize));
        tails.push(None);
        while let Some(&(position, next)) = frames.last() {
            visit(1)?;
            let node = nodes.get(position).ok_or(Error::InvalidOriginal)?;
            if node.kind == IrKind::Ground(Operator::And) && next < node.arguments.len() {
                visit(1)?;
                let child = node.arguments.get(next).ok_or(Error::InvalidOriginal)?;
                let child = *index.get(child).ok_or(Error::InvalidOriginal)?;
                frames.last_mut().ok_or(Error::InvalidOriginal)?.1 =
                    next.checked_add(1).ok_or(Error::InvalidOriginal)?;
                path.push(u32::try_from(next).map_err(|_| Error::InvalidOriginal)?);
                let tail = builder.push(
                    *tails.last().ok_or(Error::InvalidOriginal)?,
                    u32::try_from(next).map_err(|_| Error::InvalidOriginal)?,
                );
                tails.push(Some(tail));
                frames.push((child, 0));
                continue;
            }
            if node.kind != IrKind::Ground(Operator::And) {
                let action = if node.kind == IrKind::Ground(Operator::BoolConst(true)) {
                    Action::DropTrue
                } else {
                    Action::Keep
                };
                if !path.is_empty() {
                    visit(path.len())?;
                }
                visit(1)?;
                records.push((
                    Root {
                        ordinal: source.ordinal,
                        node: source.node,
                    },
                    *tails.last().ok_or(Error::InvalidOriginal)?,
                    node.id,
                    if path.is_empty() {
                        Rule::OriginalRoot
                    } else {
                        Rule::ConjunctElimination
                    },
                    action,
                ));
                if action == Action::Keep {
                    visit(1)?;
                    roots.push(BvRootOccurrence {
                        ordinal: u32::try_from(roots.len()).map_err(|_| Error::InvalidTarget)?,
                        node: node.id,
                    });
                }
            }
            frames.pop();
            tails.pop();
            if !frames.is_empty() {
                path.pop().ok_or(Error::InvalidOriginal)?;
            }
        }
        if !path.is_empty() {
            return Err(Error::InvalidOriginal);
        }
    }
    visit(1)?;
    let paths = builder.finish();
    let mut shared_records = Vec::with_capacity(records.len());
    for (original, tail, leaf, rule, action) in records {
        control.poll().map_err(Error::Stopped)?;
        shared_records.push(Step {
            original,
            path: paths.path(tail),
            leaf,
            rule,
            action,
        });
    }
    Ok((roots, shared_records))
}

pub(super) struct Definition {
    pub(super) ordinal: u32,
    pub(super) variable: IrId,
    pub(super) rhs: IrId,
}

pub(super) fn find_definitions(
    problem: &BvProblem,
    flattened: &[BvRootOccurrence],
    walk: &mut Walk<'_>,
) -> Result<Vec<Definition>, StopReason> {
    let nodes = problem.nodes();
    let pos = positions(nodes, walk)?;
    let mut definitions = Vec::new();
    for root in flattened {
        walk.visit()?;
        let node = &nodes[pos[&root.node]];
        if let IrKind::Ground(Operator::Equal) = node.kind {
            if node.arguments.len() != 2 {
                continue;
            }
            let left = &nodes[pos[&node.arguments[0]]];
            if let IrKind::Ground(Operator::Apply(_)) = left.kind {
                let right = node.arguments[1];
                if left.width == nodes[pos[&right]].width
                    && !occurs(left.id, right, nodes, &pos, walk)?
                {
                    definitions.push(Definition {
                        ordinal: root.ordinal,
                        variable: left.id,
                        rhs: right,
                    });
                }
            }
        }
    }
    Ok(definitions)
}

pub(super) fn occurs(
    needle: IrId,
    root_id: IrId,
    nodes: &[BvSourceNode],
    pos: &FxHashMap<IrId, usize>,
    walk: &mut Walk<'_>,
) -> Result<bool, StopReason> {
    let mut stack = vec![root_id];
    let mut seen = FxHashSet::default();
    while let Some(node_id) = stack.pop() {
        walk.visit()?;
        if node_id == needle {
            return Ok(true);
        }
        if !seen.insert(node_id) {
            continue;
        }
        for &argument in &nodes[pos[&node_id]].arguments {
            walk.visit()?;
            stack.push(argument);
        }
    }
    Ok(false)
}

pub(super) type Selected = (FxHashMap<IrId, IrId>, FxHashSet<u32>, Vec<SubstitutionStep>);

pub(super) fn build_substitution(
    definitions: &[Definition],
    nodes: &[BvSourceNode],
    pos: &FxHashMap<IrId, usize>,
    walk: &mut Walk<'_>,
) -> Result<Selected, StopReason> {
    let mut redirect = FxHashMap::default();
    let mut drop_roots = FxHashSet::default();
    let mut steps = Vec::new();
    for definition in definitions {
        walk.visit()?;
        if redirect.contains_key(&definition.variable) {
            continue;
        }
        if substitutes_into_its_own_definition(
            definition.variable,
            definition.rhs,
            &redirect,
            nodes,
            pos,
            walk,
        )? {
            continue;
        }
        redirect.insert(definition.variable, definition.rhs);
        drop_roots.insert(definition.ordinal);
        steps.push(SubstitutionStep {
            variable: definition.variable,
            right_hand_side: definition.rhs,
            constant: None,
        });
    }
    Ok((redirect, drop_roots, steps))
}

pub(super) fn substitutes_into_its_own_definition(
    variable: IrId,
    rhs: IrId,
    redirect: &FxHashMap<IrId, IrId>,
    nodes: &[BvSourceNode],
    pos: &FxHashMap<IrId, usize>,
    walk: &mut Walk<'_>,
) -> Result<bool, StopReason> {
    let mut stack = vec![rhs];
    let mut seen = FxHashSet::default();
    while let Some(node_id) = stack.pop() {
        walk.visit()?;
        if node_id == variable {
            return Ok(true);
        }
        if !seen.insert(node_id) {
            continue;
        }
        if let Some(&target) = redirect.get(&node_id) {
            stack.push(target);
        } else {
            for &argument in &nodes[pos[&node_id]].arguments {
                walk.visit()?;
                stack.push(argument);
            }
        }
    }
    Ok(false)
}

fn is_boolean_atom(node: &BvSourceNode) -> bool {
    node.width.is_none()
        && matches!(
            node.kind,
            IrKind::Ground(Operator::Apply(_) | Operator::Equal)
                | IrKind::BitVector(crate::engine::ir::BvKind::Compare(_))
        )
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum FoldFailure {
    #[cfg(not(feature = "certify"))]
    Unsat,
    Stopped(StopReason),
}
impl From<StopReason> for FoldFailure {
    fn from(reason: StopReason) -> Self {
        Self::Stopped(reason)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum RootUse {
    Unused,
    One(u32),
    Shared,
}

impl RootUse {
    fn merge(&mut self, other: Self) {
        match (*self, other) {
            (Self::Unused, _) => *self = other,
            (_, Self::Unused) => {}
            (Self::One(first), Self::One(second)) if first == second => {}
            _ => *self = Self::Shared,
        }
    }
}

pub(super) fn find_embedded(
    problem: &BvProblem,
    pos: &FxHashMap<IrId, usize>,
    walk: &mut Walk<'_>,
) -> Result<(FxHashMap<IrId, bool>, Vec<SubstitutionStep>), FoldFailure> {
    let nodes = problem.nodes();
    let mut root_uses = vec![RootUse::Unused; nodes.len()];
    for root in problem.roots() {
        walk.visit()?;
        root_uses[pos[&root.node]].merge(RootUse::One(root.ordinal));
    }
    for (position, node) in nodes.iter().enumerate().rev() {
        walk.visit()?;
        let root_use = root_uses[position];
        if root_use == RootUse::Unused {
            continue;
        }
        for argument in &node.arguments {
            walk.visit()?;
            root_uses[pos[argument]].merge(root_use);
        }
    }
    let mut polarity = FxHashMap::default();
    let mut steps = Vec::new();
    for root in problem.roots() {
        walk.visit()?;
        let node = &nodes[pos[&root.node]];
        let (atom, positive) = if let IrKind::Ground(Operator::Not) = node.kind {
            let inner = &nodes[pos[&node.arguments[0]]];
            if is_boolean_atom(inner) {
                (inner.id, false)
            } else {
                continue;
            }
        } else if is_boolean_atom(node) {
            (node.id, true)
        } else {
            continue;
        };
        if root_uses[pos[&atom]] != RootUse::Shared {
            continue;
        }
        if polarity
            .get(&atom)
            .is_some_and(|existing| *existing != positive)
        {
            #[cfg(not(feature = "certify"))]
            return Err(FoldFailure::Unsat);
            #[cfg(feature = "certify")]
            break;
        }
        polarity.insert(atom, positive);
        steps.push(SubstitutionStep {
            variable: atom,
            right_hand_side: root.node,
            constant: Some(positive),
        });
    }
    Ok((polarity, steps))
}

pub(super) fn apply_embedded(
    problem: &BvProblem,
    polarity: &FxHashMap<IrId, bool>,
    walk: &mut Walk<'_>,
    control: &CheckControl,
) -> Result<(BvProblem, Vec<usize>), FoldFailure> {
    if polarity.is_empty() {
        let folded = fold_boolean_roots(problem, walk)?;
        let mut value_source = Vec::with_capacity(problem.nodes().len());
        for index in 0..problem.nodes().len() {
            walk.visit()?;
            value_source.push(index);
        }
        return Ok((problem.with_roots(folded, control)?, value_source));
    }
    let augmented = problem.with_boolean_constants(control)?;
    let mut true_id = None;
    let mut false_id = None;
    for node in augmented.nodes() {
        walk.visit()?;
        match node.kind {
            IrKind::Ground(Operator::BoolConst(true)) => true_id = Some(node.id),
            IrKind::Ground(Operator::BoolConst(false)) => false_id = Some(node.id),
            _ => {}
        }
    }
    let mut redirect = FxHashMap::default();
    for (&atom, &positive) in polarity {
        walk.visit()?;
        redirect.insert(
            atom,
            if positive {
                true_id.unwrap()
            } else {
                false_id.unwrap()
            },
        );
    }
    let (transformed, value_source) =
        match augmented.substitute(&redirect, &FxHashSet::default(), control) {
            Ok(outcome) => outcome,
            Err(ProducerFailure::Stopped(reason)) => return Err(FoldFailure::Stopped(reason)),
            Err(ProducerFailure::Invalid(_)) => {
                unreachable!("Boolean constants cannot close a cycle")
            }
        };
    let folded = fold_boolean_roots(&transformed, walk)?;
    Ok((transformed.with_roots(folded, control)?, value_source))
}

pub(super) fn fold_boolean_roots(
    problem: &BvProblem,
    walk: &mut Walk<'_>,
) -> Result<Vec<BvRootOccurrence>, FoldFailure> {
    let nodes = problem.nodes();
    let pos = positions(nodes, walk)?;
    let mut folded = Vec::new();
    for root in problem.roots() {
        walk.visit()?;
        match nodes[pos[&root.node]].kind {
            #[cfg(not(feature = "certify"))]
            IrKind::Ground(Operator::BoolConst(false)) => return Err(FoldFailure::Unsat),
            IrKind::Ground(Operator::BoolConst(true)) => {}
            _ => folded.push(BvRootOccurrence {
                ordinal: u32::try_from(folded.len()).expect("root ordinals fit u32"),
                node: root.node,
            }),
        }
    }
    Ok(folded)
}
