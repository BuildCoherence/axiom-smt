#[cfg(test)]
thread_local! {
    pub(crate) static EXPANDED_PATHS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(crate) use super::conjunct::{Path, PathBuilder};
use crate::check_control::{CheckControl, StopReason};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Root<Id> {
    pub(crate) ordinal: u32,
    pub(crate) node: Id,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Rule {
    OriginalRoot,
    ConjunctElimination,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Action {
    Keep,
    DropTrue,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Step<Id> {
    pub(crate) original: Root<Id>,
    pub(crate) path: Path,
    pub(crate) leaf: Id,
    pub(crate) rule: Rule,
    pub(crate) action: Action,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NodeKind<K> {
    And,
    BoolConst(bool),
    Other(K),
}

pub(crate) struct NodeView<'a, Id, K, S> {
    pub(crate) id: Id,
    pub(crate) kind: NodeKind<K>,
    pub(crate) sort: S,
    pub(crate) width: Option<u32>,
    pub(crate) arguments: &'a [Id],
    pub(crate) constant: Option<&'a [bool]>,
}

// Copied views must retain immutable content for the accepted result's lifetime.
pub(crate) trait ProblemView: Copy {
    type Id: Copy + Eq + Hash;
    type Kind: Copy + Eq;
    type Sort: Copy + Eq;
    type Atom: Copy + Eq;

    fn epoch(&self) -> u64;
    fn bool_sort(&self) -> Self::Sort;
    fn node_count(&self) -> usize;
    fn node(&self, index: usize) -> Option<NodeView<'_, Self::Id, Self::Kind, Self::Sort>>;
    fn width_count(&self) -> usize;
    fn width(&self, index: usize) -> Option<(Self::Sort, u32)>;
    fn root_count(&self) -> usize;
    fn root(&self, index: usize) -> Option<Root<Self::Id>>;
    fn atom_count(&self) -> usize;
    fn atom(&self, index: usize) -> Option<Self::Atom>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Table {
    Epoch,
    Nodes,
    Widths,
    Roots,
    Atoms,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Changed(Table),
    InvalidOriginal,
    InvalidBoolean,
    InvalidRecord,
    InvalidTarget,
    Stopped(StopReason),
    WorkLimit { limit: usize },
}

struct Work<'a> {
    control: &'a CheckControl,
    limit: usize,
    spent: usize,
}

impl Work<'_> {
    fn charge(&mut self, count: usize) -> Result<(), Error> {
        #[cfg(test)]
        if self.control.origin().is_none() {
            for _ in 0..count {
                self.visit()?;
            }
            return Ok(());
        }
        self.control.poll().map_err(Error::Stopped)?;
        if count > self.limit.saturating_sub(self.spent) {
            return Err(Error::WorkLimit { limit: self.limit });
        }
        self.spent += count;
        Ok(())
    }

    fn visit(&mut self) -> Result<(), Error> {
        self.control.poll().map_err(Error::Stopped)?;
        if self.spent >= self.limit {
            return Err(Error::WorkLimit { limit: self.limit });
        }
        self.spent += 1;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Accepted<P: ProblemView> {
    original: P,
    target: P,
}

impl<P: ProblemView> Accepted<P> {
    pub(crate) fn bind(
        &self,
        original: P,
        actual_target: P,
        control: &CheckControl,
        work_limit: usize,
    ) -> Result<P, Error> {
        let mut work = Work {
            control,
            limit: work_limit,
            spent: 0,
        };
        // Accepted views borrow immutable originals; each binding has a fresh allowance.
        same_content(self.original, original, true, &mut work)?;
        same_content(self.target, actual_target, true, &mut work)?;
        work.visit()?;
        Ok(actual_target)
    }
}

fn same_content<P: ProblemView>(
    left: P,
    right: P,
    roots: bool,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    work.visit()?;
    if left.epoch() != right.epoch() {
        return Err(Error::Changed(Table::Epoch));
    }
    work.visit()?;
    if left.bool_sort() != right.bool_sort() {
        return Err(Error::Changed(Table::Nodes));
    }
    if left.node_count() != right.node_count() {
        return Err(Error::Changed(Table::Nodes));
    }
    for index in 0..left.node_count() {
        work.visit()?;
        let a = left.node(index).ok_or(Error::InvalidOriginal)?;
        let b = right.node(index).ok_or(Error::InvalidOriginal)?;
        if a.id != b.id
            || a.kind != b.kind
            || a.sort != b.sort
            || a.width != b.width
            || a.arguments.len() != b.arguments.len()
        {
            return Err(Error::Changed(Table::Nodes));
        }
        for (a, b) in a.arguments.iter().zip(b.arguments) {
            work.visit()?;
            if a != b {
                return Err(Error::Changed(Table::Nodes));
            }
        }
        match (a.constant, b.constant) {
            (None, None) => {}
            (Some(a), Some(b)) if a.len() == b.len() => {
                for (a, b) in a.iter().zip(b) {
                    work.visit()?;
                    if a != b {
                        return Err(Error::Changed(Table::Nodes));
                    }
                }
            }
            _ => return Err(Error::Changed(Table::Nodes)),
        }
    }
    if left.width_count() != right.width_count() {
        return Err(Error::Changed(Table::Widths));
    }
    for index in 0..left.width_count() {
        work.visit()?;
        if left.width(index).ok_or(Error::InvalidOriginal)?
            != right.width(index).ok_or(Error::InvalidOriginal)?
        {
            return Err(Error::Changed(Table::Widths));
        }
    }
    if left.atom_count() != right.atom_count() {
        return Err(Error::Changed(Table::Atoms));
    }
    for index in 0..left.atom_count() {
        work.visit()?;
        if left.atom(index).ok_or(Error::InvalidOriginal)?
            != right.atom(index).ok_or(Error::InvalidOriginal)?
        {
            return Err(Error::Changed(Table::Atoms));
        }
    }
    if roots {
        if left.root_count() != right.root_count() {
            return Err(Error::Changed(Table::Roots));
        }
        for index in 0..left.root_count() {
            work.visit()?;
            if left.root(index).ok_or(Error::InvalidOriginal)?
                != right.root(index).ok_or(Error::InvalidOriginal)?
            {
                return Err(Error::Changed(Table::Roots));
            }
        }
    }
    Ok(())
}

fn original_index<P: ProblemView>(
    problem: P,
    work: &mut Work<'_>,
) -> Result<HashMap<P::Id, usize>, Error> {
    let mut index = HashMap::new();
    for position in 0..problem.width_count() {
        work.visit()?;
        if problem.width(position).ok_or(Error::InvalidOriginal)?.1 == 0 {
            return Err(Error::InvalidOriginal);
        }
    }
    for position in 0..problem.node_count() {
        work.visit()?;
        let node = problem.node(position).ok_or(Error::InvalidOriginal)?;
        if index.insert(node.id, position).is_some() {
            return Err(Error::InvalidOriginal);
        }
    }
    for position in 0..problem.node_count() {
        work.visit()?;
        let node = problem.node(position).ok_or(Error::InvalidOriginal)?;
        if node.width == Some(0) {
            return Err(Error::InvalidOriginal);
        }
        match node.kind {
            NodeKind::And
                if node.sort != problem.bool_sort()
                    || node.width.is_some()
                    || node.arguments.len() < 2
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            NodeKind::BoolConst(_)
                if node.sort != problem.bool_sort()
                    || node.width.is_some()
                    || !node.arguments.is_empty()
                    || node.constant.is_some() =>
            {
                return Err(Error::InvalidBoolean);
            }
            _ => {}
        }
        if let Some(bits) = node.constant {
            if node.width.and_then(|width| usize::try_from(width).ok()) != Some(bits.len()) {
                return Err(Error::InvalidOriginal);
            }
        }
        for argument in node.arguments {
            work.visit()?;
            let child_position = *index.get(argument).ok_or(Error::InvalidOriginal)?;
            if child_position >= position {
                return Err(Error::InvalidOriginal);
            }
            if node.kind == NodeKind::And {
                let child = problem.node(child_position).ok_or(Error::InvalidOriginal)?;
                if child.width.is_some() || child.sort != node.sort {
                    return Err(Error::InvalidBoolean);
                }
            }
        }
    }
    let mut ordinals = HashSet::new();
    for position in 0..problem.root_count() {
        work.visit()?;
        let root = problem.root(position).ok_or(Error::InvalidOriginal)?;
        if !ordinals.insert(root.ordinal) {
            return Err(Error::InvalidOriginal);
        }
        let node = problem
            .node(*index.get(&root.node).ok_or(Error::InvalidOriginal)?)
            .ok_or(Error::InvalidOriginal)?;
        if node.width.is_some() || node.sort != problem.bool_sort() {
            return Err(Error::InvalidBoolean);
        }
    }
    Ok(index)
}

fn check_expanded_step<P: ProblemView>(
    problem: P,
    index: &HashMap<P::Id, usize>,
    expected_root: Root<P::Id>,
    expected_path: &[u32],
    leaf: &NodeView<'_, P::Id, P::Kind, P::Sort>,
    step: &Step<P::Id>,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    let path = step.path.direct().expect("expanded path");
    work.visit()?;
    if step.original != expected_root || step.leaf != leaf.id {
        return Err(Error::InvalidRecord);
    }
    match step.rule {
        Rule::OriginalRoot if path.is_empty() && step.leaf == step.original.node => {}
        Rule::ConjunctElimination if !path.is_empty() => {
            super::conjunct::check(
                step.original.node,
                path,
                step.leaf,
                |id, child| {
                    let position = *index.get(&id).ok_or(Error::InvalidRecord)?;
                    let node = problem.node(position).ok_or(Error::InvalidRecord)?;
                    Ok::<_, Error>(super::conjunct::Hop {
                        is_and: node.kind == NodeKind::And,
                        arity: node.arguments.len(),
                        child: usize::try_from(child)
                            .ok()
                            .and_then(|child| node.arguments.get(child).copied()),
                    })
                },
                || work.visit(),
            )
            .map_err(|error| match error {
                super::conjunct::PathError::Control(error)
                | super::conjunct::PathError::Lookup(error) => error,
                _ => Error::InvalidRecord,
            })?;
        }
        _ => return Err(Error::InvalidRecord),
    }
    if path.len() != expected_path.len() {
        return Err(Error::InvalidRecord);
    }
    for (actual, expected) in path.iter().zip(expected_path) {
        work.visit()?;
        if actual != expected {
            return Err(Error::InvalidRecord);
        }
    }
    let expected_action = if leaf.kind == NodeKind::BoolConst(true) {
        Action::DropTrue
    } else {
        Action::Keep
    };
    if step.action != expected_action {
        return Err(Error::InvalidRecord);
    }
    Ok(())
}

fn check_step<P: ProblemView>(
    problem: P,
    index: &HashMap<P::Id, usize>,
    expected: (Root<P::Id>, &[u32], usize),
    leaf: &NodeView<'_, P::Id, P::Kind, P::Sort>,
    step: &Step<P::Id>,
    work: &mut Work<'_>,
    shared: &mut super::conjunct::Shared<P::Id>,
) -> Result<(), Error> {
    let (expected_root, expected_path, expected_identity) = expected;
    if !step.path.valid() {
        return Err(Error::InvalidRecord);
    }
    if step.path.direct().is_some() {
        return check_expanded_step(
            problem,
            index,
            expected_root,
            expected_path,
            leaf,
            step,
            work,
        );
    }
    work.visit()?;
    if step.original != expected_root || step.leaf != leaf.id {
        return Err(Error::InvalidRecord);
    }
    match step.rule {
        Rule::OriginalRoot if step.path.is_empty() && step.leaf == step.original.node => {}
        Rule::ConjunctElimination if !step.path.is_empty() => {
            work.charge(step.path.len())?;
            let actual = shared
                .resolve(
                    step.original.node,
                    &step.path,
                    step.leaf,
                    |id, child| {
                        let position = *index.get(&id).ok_or(Error::InvalidRecord)?;
                        let node = problem.node(position).ok_or(Error::InvalidRecord)?;
                        Ok::<_, Error>(super::conjunct::Hop {
                            is_and: node.kind == NodeKind::And,
                            arity: node.arguments.len(),
                            child: usize::try_from(child)
                                .ok()
                                .and_then(|child| node.arguments.get(child).copied()),
                        })
                    },
                    || work.control.poll().map_err(Error::Stopped),
                )
                .map_err(|error| match error {
                    super::conjunct::PathError::Control(error)
                    | super::conjunct::PathError::Lookup(error) => error,
                    _ => Error::InvalidRecord,
                })?;
            work.visit()?;
            if step.path.len() != expected_path.len() {
                return Err(Error::InvalidRecord);
            }
            work.charge(step.path.len())?;
            if actual != expected_identity {
                return Err(Error::InvalidRecord);
            }
        }
        _ => return Err(Error::InvalidRecord),
    }
    let action = if leaf.kind == NodeKind::BoolConst(true) {
        Action::DropTrue
    } else {
        Action::Keep
    };
    if step.action != action {
        return Err(Error::InvalidRecord);
    }
    Ok(())
}

pub(crate) fn check<P: ProblemView>(
    original: P,
    target: P,
    records: &[Step<P::Id>],
    control: &CheckControl,
    work_limit: usize,
) -> Result<Accepted<P>, Error> {
    #[cfg(test)]
    if EXPANDED_PATHS.with(std::cell::Cell::get) {
        return check_expanded(original, target, records, control, work_limit);
    }
    let mut work = Work {
        control,
        limit: work_limit,
        spent: 0,
    };
    same_content(original, target, false, &mut work)?;
    let index = original_index(original, &mut work)?;
    let mut record_position = 0usize;
    let mut target_position = 0usize;
    let mut frames = Vec::new();
    let mut path = Vec::new();
    let mut shared = super::conjunct::Shared::new();
    let mut identities = Vec::new();
    for position in 0..original.root_count() {
        work.visit()?;
        let root = original.root(position).ok_or(Error::InvalidOriginal)?;
        identities.push(shared.root(root.node));
        frames.push((root.node, 0usize));
        while let Some(&(id, next)) = frames.last() {
            work.visit()?;
            let node = original
                .node(*index.get(&id).ok_or(Error::InvalidOriginal)?)
                .ok_or(Error::InvalidOriginal)?;
            if node.kind == NodeKind::And && next < node.arguments.len() {
                work.visit()?;
                frames.last_mut().ok_or(Error::InvalidOriginal)?.1 += 1;
                path.push(u32::try_from(next).map_err(|_| Error::InvalidOriginal)?);
                let identity = shared.child(
                    *identities.last().ok_or(Error::InvalidOriginal)?,
                    u32::try_from(next).map_err(|_| Error::InvalidOriginal)?,
                    node.arguments[next],
                );
                identities.push(identity);
                frames.push((node.arguments[next], 0));
                continue;
            }
            if node.kind != NodeKind::And {
                let record = records.get(record_position).ok_or(Error::InvalidRecord)?;
                check_step(
                    original,
                    &index,
                    (
                        root,
                        &path,
                        *identities.last().ok_or(Error::InvalidOriginal)?,
                    ),
                    &node,
                    record,
                    &mut work,
                    &mut shared,
                )?;
                work.visit()?;
                if record.action == Action::Keep {
                    let expected = Root {
                        ordinal: u32::try_from(target_position)
                            .map_err(|_| Error::InvalidTarget)?,
                        node: id,
                    };
                    if target.root(target_position) != Some(expected) {
                        return Err(Error::InvalidTarget);
                    }
                    target_position += 1;
                }
                record_position += 1;
            }
            frames.pop();
            identities.pop();
            if !frames.is_empty() {
                path.pop();
            }
        }
    }
    work.visit()?;
    if record_position != records.len() {
        return Err(Error::InvalidRecord);
    }
    if target_position != target.root_count() {
        return Err(Error::InvalidTarget);
    }
    Ok(Accepted { original, target })
}

#[cfg(test)]
fn check_expanded<P: ProblemView>(
    original: P,
    target: P,
    records: &[Step<P::Id>],
    control: &CheckControl,
    work_limit: usize,
) -> Result<Accepted<P>, Error> {
    let mut work = Work {
        control,
        limit: work_limit,
        spent: 0,
    };
    same_content(original, target, false, &mut work)?;
    let index = original_index(original, &mut work)?;
    let mut record_position = 0usize;
    let mut target_position = 0usize;
    let mut frames = Vec::new();
    let mut path = Vec::new();
    for position in 0..original.root_count() {
        work.visit()?;
        let root = original.root(position).ok_or(Error::InvalidOriginal)?;
        frames.push((root.node, 0usize));
        while let Some(&(id, next)) = frames.last() {
            work.visit()?;
            let node = original
                .node(*index.get(&id).ok_or(Error::InvalidOriginal)?)
                .ok_or(Error::InvalidOriginal)?;
            if node.kind == NodeKind::And && next < node.arguments.len() {
                work.visit()?;
                frames.last_mut().ok_or(Error::InvalidOriginal)?.1 += 1;
                path.push(u32::try_from(next).map_err(|_| Error::InvalidOriginal)?);
                frames.push((node.arguments[next], 0));
                continue;
            }
            if node.kind != NodeKind::And {
                let record = records.get(record_position).ok_or(Error::InvalidRecord)?;
                check_expanded_step(original, &index, root, &path, &node, record, &mut work)?;
                work.visit()?;
                if record.action == Action::Keep {
                    let expected = Root {
                        ordinal: u32::try_from(target_position)
                            .map_err(|_| Error::InvalidTarget)?,
                        node: id,
                    };
                    if target.root(target_position) != Some(expected) {
                        return Err(Error::InvalidTarget);
                    }
                    target_position += 1;
                }
                record_position += 1;
            }
            frames.pop();
            if !frames.is_empty() {
                path.pop();
            }
        }
    }
    work.visit()?;
    if record_position != records.len() {
        return Err(Error::InvalidRecord);
    }
    if target_position != target.root_count() {
        return Err(Error::InvalidTarget);
    }
    Ok(Accepted { original, target })
}

#[cfg(test)]
#[path = "bv_roots_tests.rs"]
mod tests;
