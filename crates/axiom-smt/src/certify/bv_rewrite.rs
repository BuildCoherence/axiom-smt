use super::bv_roots::{Error, NodeKind, ProblemView, Root};
use crate::check_control::CheckControl;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Shape {
    Variable,
    Equal,
    Not,
    Atom,
    Other,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Atom<Id> {
    Equality(Id, Id),
    Boolean(Id),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum WordOpcode {
    Concat,
    Extract(u32, u32),
    Add,
    Negate,
    Multiply,
    Constant,
    Shl,
    Other,
}

pub(crate) trait RewriteView: ProblemView {
    fn shape(&self, index: usize) -> Shape;
    fn node_epoch(&self, index: usize) -> Option<u64>;
    fn atom_entry(&self, index: usize) -> Option<(u64, u32, Atom<Self::Id>)>;
    fn word_opcode(&self, _: usize) -> WordOpcode {
        WordOpcode::Other
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(feature = "certify")]
pub(crate) enum Rule {
    Substitution,
    Embedded,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg(feature = "certify")]
pub(crate) struct Guard<Id> {
    pub(crate) epoch: u64,
    pub(crate) roots: std::sync::Arc<[Root<Id>]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg(feature = "certify")]
pub(crate) struct Instance<Id> {
    pub(crate) rule: Rule,
    pub(crate) premises: Vec<Root<Id>>,
    pub(crate) guard: Guard<Id>,
    pub(crate) variable: Id,
    pub(crate) rhs: Id,
    pub(crate) width: Option<u32>,
    pub(crate) value: Option<bool>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SubstitutionDefinition<Id> {
    pub(crate) premise: Root<Id>,
    pub(crate) variable: Id,
    pub(crate) rhs: Id,
}

pub(crate) struct SubstitutionGroup<'a, Id> {
    pub(crate) epoch: u64,
    pub(crate) roots: &'a [Root<Id>],
    pub(crate) definitions: &'a [SubstitutionDefinition<Id>],
    pub(crate) word_redirects: &'a [(Id, Id)],
    pub(crate) image: &'a [usize],
}

const SUBSTITUTION_WORK_LIMIT: usize = 16_000_000;

struct Work<'a> {
    control: &'a CheckControl,
    limit: usize,
    spent: usize,
}

impl Work<'_> {
    fn visit(&mut self) -> Result<(), Error> {
        self.charge(1)
    }

    fn charge(&mut self, count: usize) -> Result<(), Error> {
        self.control.poll().map_err(Error::Stopped)?;
        if count > self.limit.saturating_sub(self.spent) {
            return Err(Error::WorkLimit { limit: self.limit });
        }
        self.spent += count;
        Ok(())
    }

    fn allocation(&self) -> Error {
        Error::WorkLimit { limit: self.limit }
    }

    fn reserve<T>(&self, values: &mut Vec<T>, count: usize) -> Result<(), Error> {
        values.try_reserve(count).map_err(|_| self.allocation())
    }

    fn filled<T: Clone>(&self, count: usize, value: T) -> Result<Vec<T>, Error> {
        let mut result = Vec::new();
        result
            .try_reserve_exact(count)
            .map_err(|_| self.allocation())?;
        result.resize(count, value);
        Ok(result)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Redirect {
    Node(usize),
    #[cfg(feature = "certify")]
    Boolean(bool),
}

fn index<P: RewriteView>(problem: P, work: &mut Work<'_>) -> Result<HashMap<P::Id, usize>, Error> {
    let mut result = HashMap::new();
    for position in 0..problem.node_count() {
        work.visit()?;
        let node = problem.node(position).ok_or(Error::InvalidOriginal)?;
        result.try_reserve(1).map_err(|_| work.allocation())?;
        if problem.node_epoch(position) != Some(problem.epoch())
            || result.insert(node.id, position).is_some()
        {
            return Err(Error::InvalidOriginal);
        }
        for argument in node.arguments {
            work.visit()?;
            if result.get(argument).is_none_or(|&child| child >= position) {
                return Err(Error::InvalidOriginal);
            }
        }
    }
    let mut ordinals = HashSet::new();
    for position in 0..problem.root_count() {
        work.visit()?;
        ordinals.try_reserve(1).map_err(|_| work.allocation())?;
        let root = problem.root(position).ok_or(Error::InvalidOriginal)?;
        let node = problem
            .node(*result.get(&root.node).ok_or(Error::InvalidOriginal)?)
            .ok_or(Error::InvalidOriginal)?;
        if !ordinals.insert(root.ordinal)
            || node.sort != problem.bool_sort()
            || node.width.is_some()
        {
            return Err(Error::InvalidOriginal);
        }
    }
    Ok(result)
}

#[cfg(feature = "certify")]
fn guard<P: RewriteView>(
    source: P,
    instance: &Instance<P::Id>,
    work: &mut Work<'_>,
) -> Result<Root<P::Id>, Error> {
    work.visit()?;
    if instance.guard.epoch != source.epoch()
        || instance.guard.roots.len() != source.root_count()
        || instance.premises.len() != 1
    {
        return Err(Error::InvalidRecord);
    }
    let premise = instance.premises[0];
    let mut found = false;
    for (position, &root) in instance.guard.roots.iter().enumerate() {
        work.visit()?;
        if source.root(position) != Some(root) {
            return Err(Error::InvalidRecord);
        }
        found |= root == premise;
    }
    if !found {
        return Err(Error::InvalidRecord);
    }
    Ok(premise)
}

#[cfg(feature = "certify")]
fn redirects<P: RewriteView>(
    source: P,
    instances: &[Instance<P::Id>],
    rule: Rule,
    positions: &HashMap<P::Id, usize>,
    work: &mut Work<'_>,
) -> Result<(HashMap<usize, Redirect>, HashSet<u32>), Error> {
    let mut redirects = HashMap::new();
    let mut dropped = HashSet::new();
    for instance in instances {
        work.visit()?;
        redirects.try_reserve(1).map_err(|_| work.allocation())?;
        dropped.try_reserve(1).map_err(|_| work.allocation())?;
        if instance.rule != rule {
            return Err(Error::InvalidRecord);
        }
        let premise = guard(source, instance, work)?;
        let variable = *positions
            .get(&instance.variable)
            .ok_or(Error::InvalidRecord)?;
        let rhs = *positions.get(&instance.rhs).ok_or(Error::InvalidRecord)?;
        let premise_position = *positions.get(&premise.node).ok_or(Error::InvalidRecord)?;
        let variable_node = source.node(variable).ok_or(Error::InvalidRecord)?;
        let rhs_node = source.node(rhs).ok_or(Error::InvalidRecord)?;
        let premise_node = source.node(premise_position).ok_or(Error::InvalidRecord)?;
        if instance.width != variable_node.width {
            return Err(Error::InvalidRecord);
        }
        let redirect = match rule {
            Rule::Substitution => {
                if instance.value.is_some()
                    || source.shape(variable) != Shape::Variable
                    || !variable_node.arguments.is_empty()
                    || source.shape(premise_position) != Shape::Equal
                    || premise_node.arguments != [instance.variable, instance.rhs]
                    || premise_node.sort != source.bool_sort()
                    || premise_node.width.is_some()
                    || variable_node.width != rhs_node.width
                    || variable_node.sort != rhs_node.sort
                    || !dropped.insert(premise.ordinal)
                {
                    return Err(Error::InvalidRecord);
                }
                Redirect::Node(rhs)
            }
            Rule::Embedded => {
                let value = instance.value.ok_or(Error::InvalidRecord)?;
                if instance.width.is_some()
                    || variable_node.sort != source.bool_sort()
                    || !matches!(
                        source.shape(variable),
                        Shape::Variable | Shape::Equal | Shape::Atom
                    )
                    || instance.rhs != premise.node
                    || if value {
                        premise.node != instance.variable
                    } else {
                        source.shape(premise_position) != Shape::Not
                            || premise_node.arguments != [instance.variable]
                    }
                {
                    return Err(Error::InvalidRecord);
                }
                Redirect::Boolean(value)
            }
        };
        if let Some(previous) = redirects.insert(variable, redirect) {
            if rule == Rule::Substitution || previous != redirect {
                return Err(Error::InvalidRecord);
            }
        }
    }
    Ok((redirects, dropped))
}

fn acyclic<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    redirects: &HashMap<usize, Redirect>,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    let mut state = work.filled(source.node_count(), 0u8)?;
    let mut pending = Vec::new();
    for start in 0..source.node_count() {
        work.visit()?;
        work.reserve(&mut pending, 1)?;
        pending.push((start, false));
        while let Some((position, finish)) = pending.pop() {
            work.visit()?;
            if state[position] == 2 {
                continue;
            }
            if finish {
                state[position] = 2;
                continue;
            }
            if state[position] == 1 {
                return Err(Error::InvalidRecord);
            }
            state[position] = 1;
            work.reserve(&mut pending, 1)?;
            pending.push((position, true));
            match redirects.get(&position) {
                Some(Redirect::Node(rhs)) => {
                    work.reserve(&mut pending, 1)?;
                    pending.push((*rhs, false));
                }
                #[cfg(feature = "certify")]
                Some(Redirect::Boolean(_)) => {}
                None => {
                    let node = source.node(position).ok_or(Error::InvalidOriginal)?;
                    for child in node.arguments.iter().rev() {
                        work.visit()?;
                        work.reserve(&mut pending, 1)?;
                        pending.push((*positions.get(child).ok_or(Error::InvalidOriginal)?, false));
                    }
                }
            }
        }
    }
    Ok(())
}

fn nodes<P: RewriteView>(
    source: P,
    target: P,
    positions: &HashMap<P::Id, usize>,
    redirects: &HashMap<usize, Redirect>,
    image: &[usize],
    work: &mut Work<'_>,
) -> Result<(), Error> {
    if image.len() != source.node_count() {
        return Err(Error::InvalidTarget);
    }
    let mut covered = work.filled(target.node_count(), false)?;
    for (position, &mapped) in image.iter().enumerate() {
        work.visit()?;
        let from = source.node(position).ok_or(Error::InvalidOriginal)?;
        let to = target.node(mapped).ok_or(Error::InvalidTarget)?;
        *covered.get_mut(mapped).ok_or(Error::InvalidTarget)? = true;
        if from.width != to.width || from.sort != to.sort {
            return Err(Error::InvalidTarget);
        }
        match redirects.get(&position) {
            Some(Redirect::Node(rhs)) => {
                if image.get(*rhs) != Some(&mapped) {
                    return Err(Error::InvalidTarget);
                }
            }
            #[cfg(feature = "certify")]
            Some(Redirect::Boolean(value)) => {
                if to.kind != NodeKind::BoolConst(*value)
                    || !to.arguments.is_empty()
                    || to.constant.is_some()
                {
                    return Err(Error::InvalidTarget);
                }
            }
            None => {
                if from.kind != to.kind
                    || source.shape(position) != target.shape(mapped)
                    || source.word_opcode(position) != target.word_opcode(mapped)
                    || from.arguments.len() != to.arguments.len()
                {
                    return Err(Error::InvalidTarget);
                }
                match (from.constant, to.constant) {
                    (None, None) => {}
                    (Some(left), Some(right)) if left.len() == right.len() => {
                        for (&left, &right) in left.iter().zip(right) {
                            work.visit()?;
                            if left != right {
                                return Err(Error::InvalidTarget);
                            }
                        }
                    }
                    _ => return Err(Error::InvalidTarget),
                }
                for (&left, &right) in from.arguments.iter().zip(to.arguments) {
                    work.visit()?;
                    let position = *positions.get(&left).ok_or(Error::InvalidOriginal)?;
                    if target
                        .node(*image.get(position).ok_or(Error::InvalidTarget)?)
                        .ok_or(Error::InvalidTarget)?
                        .id
                        != right
                    {
                        return Err(Error::InvalidTarget);
                    }
                }
            }
        }
    }
    for covered in covered {
        work.visit()?;
        if !covered {
            return Err(Error::InvalidTarget);
        }
    }
    Ok(())
}

fn roots<P: RewriteView>(
    source: P,
    target: P,
    positions: &HashMap<P::Id, usize>,
    dropped: &HashSet<u32>,
    image: &[usize],
    embedded: bool,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    let mut next = 0usize;
    for position in 0..source.root_count() {
        work.visit()?;
        let root = source.root(position).ok_or(Error::InvalidOriginal)?;
        if dropped.contains(&root.ordinal) {
            continue;
        }
        let source_position = *positions.get(&root.node).ok_or(Error::InvalidOriginal)?;
        let mapped = target
            .node(*image.get(source_position).ok_or(Error::InvalidTarget)?)
            .ok_or(Error::InvalidTarget)?;
        if embedded && mapped.kind == NodeKind::BoolConst(true) {
            continue;
        }
        let expected = Root {
            ordinal: u32::try_from(next).map_err(|_| Error::InvalidTarget)?,
            node: mapped.id,
        };
        if target.root(next) != Some(expected) {
            return Err(Error::InvalidTarget);
        }
        next = next.checked_add(1).ok_or(Error::InvalidTarget)?;
    }
    if target.root_count() != next {
        return Err(Error::InvalidTarget);
    }
    Ok(())
}

fn atoms<P: RewriteView>(target: P, work: &mut Work<'_>) -> Result<(), Error> {
    let mut seen_equalities = HashSet::new();
    let mut seen_booleans = HashSet::new();
    let mut next = 0usize;
    for position in 0..target.node_count() {
        work.visit()?;
        let node = target.node(position).ok_or(Error::InvalidTarget)?;
        let atom = match target.shape(position) {
            Shape::Equal => {
                let [left, right] = node.arguments else {
                    return Err(Error::InvalidTarget);
                };
                seen_equalities
                    .try_reserve(1)
                    .map_err(|_| work.allocation())?;
                if !seen_equalities.insert((*left, *right)) {
                    continue;
                }
                Atom::Equality(*left, *right)
            }
            Shape::Variable | Shape::Atom
                if node.sort == target.bool_sort() && node.width.is_none() =>
            {
                seen_booleans
                    .try_reserve(1)
                    .map_err(|_| work.allocation())?;
                if !seen_booleans.insert(node.id) {
                    continue;
                }
                Atom::Boolean(node.id)
            }
            _ => continue,
        };
        if target.atom_entry(next)
            != Some((
                target.epoch(),
                u32::try_from(next).map_err(|_| Error::InvalidTarget)?,
                atom,
            ))
        {
            return Err(Error::InvalidTarget);
        }
        next = next.checked_add(1).ok_or(Error::InvalidTarget)?;
    }
    if target.atom_count() != next {
        return Err(Error::InvalidTarget);
    }
    Ok(())
}

fn source_atoms<P: RewriteView>(source: P, work: &mut Work<'_>) -> Result<(), Error>
where
    P::Id: Ord,
{
    let mut equalities = HashSet::new();
    let mut booleans = HashSet::new();
    let mut identities = HashSet::new();
    let mut next = 0usize;
    for position in 0..source.node_count() {
        work.visit()?;
        let node = source.node(position).ok_or(Error::InvalidOriginal)?;
        let expected = match source.shape(position) {
            Shape::Equal => {
                let [left, right] = node.arguments else {
                    return Err(Error::InvalidOriginal);
                };
                let pair = ((*left).min(*right), (*left).max(*right));
                equalities.try_reserve(1).map_err(|_| work.allocation())?;
                if !equalities.insert(pair) {
                    continue;
                }
                Atom::Equality(pair.0, pair.1)
            }
            Shape::Variable | Shape::Atom
                if node.sort == source.bool_sort() && node.width.is_none() =>
            {
                booleans.try_reserve(1).map_err(|_| work.allocation())?;
                if !booleans.insert(node.id) {
                    continue;
                }
                Atom::Boolean(node.id)
            }
            _ => continue,
        };
        work.visit()?;
        let (epoch, identity, actual) = source.atom_entry(next).ok_or(Error::InvalidOriginal)?;
        identities.try_reserve(1).map_err(|_| work.allocation())?;
        if epoch != source.epoch() || !identities.insert(identity) {
            return Err(Error::InvalidOriginal);
        }
        let matches = match (expected, actual) {
            (Atom::Equality(left, right), Atom::Equality(a, b)) => {
                (a.min(b), a.max(b)) == (left, right)
            }
            (Atom::Boolean(left), Atom::Boolean(right)) => left == right,
            _ => false,
        };
        if !matches {
            return Err(Error::InvalidOriginal);
        }
        next = next.checked_add(1).ok_or(Error::InvalidOriginal)?;
    }
    if source.atom_count() != next {
        return Err(Error::InvalidOriginal);
    }
    Ok(())
}

fn unchanged_atoms<P: RewriteView>(source: P, target: P, work: &mut Work<'_>) -> Result<(), Error> {
    if source.atom_count() != target.atom_count() {
        return Err(Error::InvalidTarget);
    }
    for position in 0..source.atom_count() {
        work.visit()?;
        if source.atom(position) != target.atom(position) {
            return Err(Error::InvalidTarget);
        }
    }
    Ok(())
}

fn word_widths<P: RewriteView>(
    source: P,
    target: P,
    work: &mut Work<'_>,
) -> Result<HashMap<P::Sort, u32>, Error>
where
    P::Sort: Hash,
{
    if source.bool_sort() != target.bool_sort() || source.width_count() != target.width_count() {
        return Err(Error::InvalidTarget);
    }
    let mut widths = HashMap::new();
    for position in 0..source.width_count() {
        work.visit()?;
        let (sort, width) = source.width(position).ok_or(Error::InvalidOriginal)?;
        if target.width(position) != Some((sort, width)) {
            return Err(Error::InvalidTarget);
        }
        widths.try_reserve(1).map_err(|_| work.allocation())?;
        if sort == source.bool_sort() || width == 0 || widths.insert(sort, width).is_some() {
            return Err(Error::InvalidOriginal);
        }
    }
    Ok(widths)
}

fn typed_nodes<P: RewriteView>(
    problem: P,
    positions: &HashMap<P::Id, usize>,
    widths: &HashMap<P::Sort, u32>,
    work: &mut Work<'_>,
) -> Result<(), Error>
where
    P::Sort: Hash,
{
    for position in 0..problem.node_count() {
        work.visit()?;
        let node = problem.node(position).ok_or(Error::InvalidOriginal)?;
        match node.width {
            Some(width) if width > 0 && widths.get(&node.sort) == Some(&width) => {}
            None if node.sort == problem.bool_sort() => {}
            _ => return Err(Error::InvalidOriginal),
        }
        if let Some(bits) = node.constant {
            work.charge(bits.len())?;
            if node.width.and_then(|width| usize::try_from(width).ok()) != Some(bits.len())
                || !node.arguments.is_empty()
            {
                return Err(Error::InvalidOriginal);
            }
        }
        if matches!(node.kind, NodeKind::BoolConst(_))
            && (node.sort != problem.bool_sort()
                || node.width.is_some()
                || !node.arguments.is_empty()
                || node.constant.is_some())
        {
            return Err(Error::InvalidOriginal);
        }
        match problem.shape(position) {
            Shape::Variable if !node.arguments.is_empty() || node.constant.is_some() => {
                return Err(Error::InvalidOriginal);
            }
            Shape::Equal => {
                let [left, right] = node.arguments else {
                    return Err(Error::InvalidOriginal);
                };
                let left = problem
                    .node(*positions.get(left).ok_or(Error::InvalidOriginal)?)
                    .ok_or(Error::InvalidOriginal)?;
                let right = problem
                    .node(*positions.get(right).ok_or(Error::InvalidOriginal)?)
                    .ok_or(Error::InvalidOriginal)?;
                work.charge(2)?;
                if node.sort != problem.bool_sort()
                    || node.width.is_some()
                    || node.constant.is_some()
                    || left.sort != right.sort
                    || left.width != right.width
                {
                    return Err(Error::InvalidOriginal);
                }
            }
            Shape::Not => {
                let [child] = node.arguments else {
                    return Err(Error::InvalidOriginal);
                };
                let child = problem
                    .node(*positions.get(child).ok_or(Error::InvalidOriginal)?)
                    .ok_or(Error::InvalidOriginal)?;
                work.visit()?;
                if node.sort != problem.bool_sort()
                    || node.width.is_some()
                    || node.constant.is_some()
                    || child.sort != problem.bool_sort()
                    || child.width.is_some()
                {
                    return Err(Error::InvalidOriginal);
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn word_operation<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    position: usize,
    sort: P::Sort,
    width: u32,
    arity: usize,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    work.visit()?;
    let node = source.node(position).ok_or(Error::InvalidOriginal)?;
    if node.sort != sort
        || node.width != Some(width)
        || width == 0
        || node.constant.is_some()
        || node.arguments.len() != arity
    {
        return Err(Error::InvalidOriginal);
    }
    for child in node.arguments {
        work.visit()?;
        let child = source
            .node(*positions.get(child).ok_or(Error::InvalidOriginal)?)
            .ok_or(Error::InvalidOriginal)?;
        if child.sort != sort || child.width != Some(width) {
            return Err(Error::InvalidOriginal);
        }
    }
    Ok(())
}

fn word_literal<P: RewriteView>(
    source: P,
    position: usize,
    sort: P::Sort,
    width: u32,
    value: bool,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    work.visit()?;
    if source.word_opcode(position) != WordOpcode::Constant {
        return Ok(false);
    }
    let node = source.node(position).ok_or(Error::InvalidOriginal)?;
    let bits = node.constant.ok_or(Error::InvalidOriginal)?;
    work.charge(bits.len())?;
    if node.sort != sort
        || node.width != Some(width)
        || width == 0
        || !node.arguments.is_empty()
        || usize::try_from(width).ok() != Some(bits.len())
    {
        return Err(Error::InvalidOriginal);
    }
    Ok(bits.iter().all(|&bit| bit == value))
}

fn word_opposites<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    pair: (P::Id, P::Id),
    sort: P::Sort,
    width: u32,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    for (negative, positive) in [pair, (pair.1, pair.0)] {
        work.visit()?;
        let index = *positions.get(&negative).ok_or(Error::InvalidOriginal)?;
        let node = source.node(index).ok_or(Error::InvalidOriginal)?;
        match source.word_opcode(index) {
            WordOpcode::Negate => {
                word_operation(source, positions, index, sort, width, 1, work)?;
                if node.arguments == [positive] {
                    return Ok(true);
                }
            }
            WordOpcode::Multiply => {
                word_operation(source, positions, index, sort, width, 2, work)?;
                for (constant, argument) in [
                    (node.arguments[0], node.arguments[1]),
                    (node.arguments[1], node.arguments[0]),
                ] {
                    if argument == positive
                        && word_literal(
                            source,
                            *positions.get(&constant).ok_or(Error::InvalidOriginal)?,
                            sort,
                            width,
                            true,
                            work,
                        )?
                    {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Boundedly resolve an earlier-accepted redirect: chase `Redirect::Node` chains
/// with a cap of `redirects.len() + 1` hops, returning `None` on a cycle.
fn resolve_alias(
    redirects: &HashMap<usize, Redirect>,
    position: usize,
    work: &mut Work<'_>,
) -> Result<Option<usize>, Error> {
    let limit = redirects.len().saturating_add(1);
    let mut current = position;
    let mut hops = 0usize;
    loop {
        work.visit()?;
        match redirects.get(&current) {
            Some(&Redirect::Node(next)) => {
                if hops >= limit {
                    return Ok(None);
                }
                hops += 1;
                current = next;
            }
            _ => return Ok(Some(current)),
        }
    }
}

/// Resolve a source id through earlier-accepted redirects, returning the final
/// position (or `None` on a redirect chain).
fn resolve_position<Id: Eq + std::hash::Hash>(
    redirects: &HashMap<usize, Redirect>,
    positions: &HashMap<Id, usize>,
    id: Id,
    work: &mut Work<'_>,
) -> Result<Option<usize>, Error> {
    let Some(&position) = positions.get(&id) else {
        return Ok(None);
    };
    resolve_alias(redirects, position, work)
}

/// Derive the two addends of an additive side: a word addition node
/// contributes its two arguments, and a one-bit constant left shift contributes
/// `(value, value)` via the universal modular identity `shl(t, 1) == t + t`.
/// Returns `None` when the side is not derivable as additive.
fn additive_addends<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    redirects: &HashMap<usize, Redirect>,
    side: P::Id,
    work: &mut Work<'_>,
) -> Result<Option<[P::Id; 2]>, Error> {
    let Some(resolved_side) = resolve_position(redirects, positions, side, work)? else {
        return Ok(None);
    };
    work.visit()?;
    let node = source.node(resolved_side).ok_or(Error::InvalidRecord)?;
    match source.word_opcode(resolved_side) {
        WordOpcode::Add => {
            word_operation(
                source,
                positions,
                resolved_side,
                node.sort,
                node.width.ok_or(Error::InvalidOriginal)?,
                2,
                work,
            )?;
            let [left, right] = node.arguments else {
                return Ok(None);
            };
            let Some(resolved_left) = resolve_position(redirects, positions, *left, work)? else {
                return Ok(None);
            };
            let Some(resolved_right) = resolve_position(redirects, positions, *right, work)? else {
                return Ok(None);
            };
            let left_id = source.node(resolved_left).ok_or(Error::InvalidRecord)?.id;
            let right_id = source.node(resolved_right).ok_or(Error::InvalidRecord)?.id;
            Ok(Some([left_id, right_id]))
        }
        WordOpcode::Shl => {
            word_operation(
                source,
                positions,
                resolved_side,
                node.sort,
                node.width.ok_or(Error::InvalidOriginal)?,
                2,
                work,
            )?;
            let [value, shift] = node.arguments else {
                return Ok(None);
            };
            let Some(resolved_shift) = resolve_position(redirects, positions, *shift, work)? else {
                return Ok(None);
            };
            work.visit()?;
            let shift_node = source.node(resolved_shift).ok_or(Error::InvalidRecord)?;
            if source.word_opcode(resolved_shift) != WordOpcode::Constant
                || shift_node.sort != node.sort
                || shift_node.width != node.width
                || !shift_node.arguments.is_empty()
            {
                return Ok(None);
            }
            let Some(bits) = shift_node.constant else {
                return Ok(None);
            };
            work.charge(bits.len())?;
            if bits.first().copied() != Some(true)
                || bits
                    .get(1..)
                    .is_some_and(|tail| tail.iter().any(|&bit| bit))
                || Some(bits.len()) != node.width.map(|width| width as usize)
            {
                return Ok(None);
            }
            let Some(resolved_value) = resolve_position(redirects, positions, *value, work)? else {
                return Ok(None);
            };
            let value_node = source.node(resolved_value).ok_or(Error::InvalidRecord)?;
            if value_node.sort != node.sort || value_node.width != node.width {
                return Ok(None);
            }
            let value_id = source.node(resolved_value).ok_or(Error::InvalidRecord)?.id;
            Ok(Some([value_id, value_id]))
        }
        _ => Ok(None),
    }
}

/// Independently derive the common-addend cancellation for an additive equality:
/// when both sides decompose into addend pairs, any addend matched between the two
/// sides cancels, establishing equality of the two remaining addends. Accepts the
/// definition in either orientation, requiring the pair to be nontrivial. Only
/// earlier-accepted redirects are resolved: this is an independent check of the
/// producer, so resolution must not consult later definitions.
fn common_addend_premise<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    redirects: &HashMap<usize, Redirect>,
    premise_position: usize,
    variable: P::Id,
    rhs: P::Id,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    let premise = source.node(premise_position).ok_or(Error::InvalidRecord)?;
    let [left, right] = premise.arguments else {
        return Ok(false);
    };
    let Some([l0, l1]) = additive_addends(source, positions, redirects, *left, work)? else {
        return Ok(false);
    };
    let Some([r0, r1]) = additive_addends(source, positions, redirects, *right, work)? else {
        return Ok(false);
    };
    let addends = [[l0, l1], [r0, r1]];
    for i in 0..2 {
        for j in 0..2 {
            work.visit()?;
            if addends[0][i] != addends[1][j] {
                continue;
            }
            let remaining = [addends[0][1 - i], addends[1][1 - j]];
            if remaining[0] == remaining[1] {
                continue;
            }
            if (variable == remaining[0] && rhs == remaining[1])
                || (variable == remaining[1] && rhs == remaining[0])
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn self_shift_premise<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    premise_position: usize,
    variable: P::Id,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    let premise = source.node(premise_position).ok_or(Error::InvalidRecord)?;
    let [left, right] = premise.arguments else {
        return Ok(false);
    };
    let (left, right) = (*left, *right);
    for (x_id, add_id) in [(left, right), (right, left)] {
        work.visit()?;
        let Some(&x_position) = positions.get(&x_id) else {
            continue;
        };
        let Some(&add_position) = positions.get(&add_id) else {
            continue;
        };
        if source.shape(x_position) != Shape::Variable {
            continue;
        }
        if source.word_opcode(add_position) != WordOpcode::Add {
            continue;
        }
        let x_node = source.node(x_position).ok_or(Error::InvalidRecord)?;
        let add_node = source.node(add_position).ok_or(Error::InvalidRecord)?;
        if x_node.width.is_none_or(|width| width == 0)
            || add_node.width != x_node.width
            || add_node.sort != x_node.sort
        {
            continue;
        }
        let [a, b] = add_node.arguments else {
            continue;
        };
        let other = if *a == x_id {
            Some(*b)
        } else if *b == x_id {
            Some(*a)
        } else {
            None
        };
        let Some(other) = other else {
            continue;
        };
        let Some(&y_position) = positions.get(&other) else {
            continue;
        };
        let y_node = source.node(y_position).ok_or(Error::InvalidRecord)?;
        if y_node.sort != add_node.sort || y_node.width != add_node.width {
            continue;
        }
        if other != variable {
            continue;
        }
        return Ok(true);
    }
    Ok(false)
}

// Membership requires an actual asserted equality, including the extraction
// bounds and the exact RHS. Both equality orientations supply the same fact.
type SliceFacts<Id> = HashSet<(Id, u32, u32, Id)>;

fn slice_facts<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    work: &mut Work<'_>,
) -> Result<SliceFacts<P::Id>, Error> {
    let mut facts = HashSet::new();
    for index in 0..source.root_count() {
        work.visit()?;
        let root = source.root(index).ok_or(Error::InvalidOriginal)?;
        let at = *positions.get(&root.node).ok_or(Error::InvalidOriginal)?;
        if source.shape(at) != Shape::Equal {
            continue;
        }
        let [a, b] = source.node(at).ok_or(Error::InvalidOriginal)?.arguments else {
            return Err(Error::InvalidOriginal);
        };
        for (part, value) in [(a, b), (b, a)] {
            work.visit()?;
            let i = *positions.get(part).ok_or(Error::InvalidOriginal)?;
            let WordOpcode::Extract(h, l) = source.word_opcode(i) else {
                continue;
            };
            let extract = source.node(i).ok_or(Error::InvalidOriginal)?;
            let [word] = extract.arguments else {
                return Err(Error::InvalidOriginal);
            };
            if extract.constant.is_some()
                || extract.width.is_none()
                || h.checked_sub(l).and_then(|n| n.checked_add(1)) != extract.width
            {
                return Err(Error::InvalidOriginal);
            }
            facts.try_reserve(1).map_err(|_| work.allocation())?;
            facts.insert((*word, h, l, *value));
        }
    }
    Ok(facts)
}

fn word_identity<P: RewriteView>(
    source: P,
    positions: &HashMap<P::Id, usize>,
    position: usize,
    rhs: P::Id,
    work: &mut Work<'_>,
) -> Result<bool, Error> {
    work.visit()?;
    if source.word_opcode(position) != WordOpcode::Add {
        return Ok(false);
    }
    let node = source.node(position).ok_or(Error::InvalidOriginal)?;
    let width = node.width.ok_or(Error::InvalidRecord)?;
    word_operation(source, positions, position, node.sort, width, 2, work)?;
    let left = node.arguments[0];
    let right = node.arguments[1];
    for (sum, other) in [(left, right), (right, left)] {
        let index = *positions.get(&sum).ok_or(Error::InvalidOriginal)?;
        if rhs == other && word_literal(source, index, node.sort, width, false, work)? {
            return Ok(true);
        }
        if source.word_opcode(index) == WordOpcode::Add {
            word_operation(source, positions, index, node.sort, width, 2, work)?;
            let inner = source.node(index).ok_or(Error::InvalidOriginal)?;
            for (cancel, keep) in [
                (inner.arguments[0], inner.arguments[1]),
                (inner.arguments[1], inner.arguments[0]),
            ] {
                if rhs == keep
                    && word_opposites(source, positions, (cancel, other), node.sort, width, work)?
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(word_literal(
        source,
        *positions.get(&rhs).ok_or(Error::InvalidRecord)?,
        node.sort,
        width,
        false,
        work,
    )? && word_opposites(source, positions, (left, right), node.sort, width, work)?)
}

pub(crate) fn check_substitution<P: RewriteView>(
    source: P,
    target: P,
    group: &SubstitutionGroup<'_, P::Id>,
    control: &CheckControl,
    limit: usize,
) -> Result<(), Error>
where
    P::Id: Ord,
    P::Sort: Hash,
{
    substitution_work(source, target, group, control, limit).map(|_| ())
}

#[cfg(test)]
pub(crate) fn diagnostic_substitution_work<P: RewriteView>(
    source: P,
    target: P,
    group: &SubstitutionGroup<'_, P::Id>,
    control: &CheckControl,
    limit: usize,
) -> Result<usize, Error>
where
    P::Id: Ord,
    P::Sort: Hash,
{
    substitution_work(source, target, group, control, limit)
}

fn substitution_work<P: RewriteView>(
    source: P,
    target: P,
    group: &SubstitutionGroup<'_, P::Id>,
    control: &CheckControl,
    limit: usize,
) -> Result<usize, Error>
where
    P::Id: Ord,
    P::Sort: Hash,
{
    let mut work = Work {
        control,
        limit: limit.min(SUBSTITUTION_WORK_LIMIT),
        spent: 0,
    };
    work.visit()?;
    if group.epoch != source.epoch() || group.roots.len() != source.root_count() {
        return Err(Error::InvalidRecord);
    }
    if source.epoch() != target.epoch() {
        return Err(Error::InvalidTarget);
    }
    let mut premises = HashMap::new();
    for (position, &root) in group.roots.iter().enumerate() {
        work.visit()?;
        if source.root(position) != Some(root) {
            return Err(Error::InvalidRecord);
        }
        premises.try_reserve(1).map_err(|_| work.allocation())?;
        if premises.insert(root.ordinal, root).is_some() {
            return Err(Error::InvalidOriginal);
        }
    }
    let widths = word_widths(source, target, &mut work)?;
    let positions = index(source, &mut work)?;
    let target_positions = index(target, &mut work)?;
    typed_nodes(source, &positions, &widths, &mut work)?;
    typed_nodes(target, &target_positions, &widths, &mut work)?;
    source_atoms(source, &mut work)?;
    let mut redirects = HashMap::new();
    let mut dropped = HashSet::new();
    for definition in group.definitions {
        work.visit()?;
        if premises.get(&definition.premise.ordinal) != Some(&definition.premise) {
            return Err(Error::InvalidRecord);
        }
        let premise_position = *positions
            .get(&definition.premise.node)
            .ok_or(Error::InvalidRecord)?;
        let variable = *positions
            .get(&definition.variable)
            .ok_or(Error::InvalidRecord)?;
        let rhs = *positions.get(&definition.rhs).ok_or(Error::InvalidRecord)?;
        let premise = source.node(premise_position).ok_or(Error::InvalidRecord)?;
        let variable_node = source.node(variable).ok_or(Error::InvalidRecord)?;
        let rhs_node = source.node(rhs).ok_or(Error::InvalidRecord)?;
        work.charge(3)?;
        let general = common_addend_premise(
            source,
            &positions,
            &redirects,
            premise_position,
            definition.variable,
            definition.rhs,
            &mut work,
        )?;
        let self_shift = self_shift_premise(
            source,
            &positions,
            premise_position,
            definition.variable,
            &mut work,
        )?;
        if source.shape(premise_position) != Shape::Equal
            || premise.sort != source.bool_sort()
            || premise.width.is_some()
            || premise.constant.is_some()
        {
            return Err(Error::InvalidRecord);
        }
        if !general
            && !self_shift
            && (premise.arguments != [definition.variable, definition.rhs]
                && premise.arguments != [definition.rhs, definition.variable])
        {
            return Err(Error::InvalidRecord);
        }
        if source.shape(variable) != Shape::Variable
            || !variable_node.arguments.is_empty()
            || variable_node.constant.is_some()
            || variable_node.width.is_none_or(|width| width == 0)
            || widths.get(&variable_node.sort).copied() != variable_node.width
            || variable_node.sort != rhs_node.sort
            || variable_node.width != rhs_node.width
        {
            return Err(Error::InvalidRecord);
        }
        if self_shift {
            if source.word_opcode(rhs) != WordOpcode::Constant {
                return Err(Error::InvalidRecord);
            }
            let rhs_bits = rhs_node.constant.ok_or(Error::InvalidRecord)?;
            work.charge(rhs_bits.len())?;
            if rhs_bits.iter().any(|&bit| bit) {
                return Err(Error::InvalidRecord);
            }
        }
        redirects.try_reserve(1).map_err(|_| work.allocation())?;
        dropped.try_reserve(1).map_err(|_| work.allocation())?;
        if redirects.insert(variable, Redirect::Node(rhs)).is_some()
            || !dropped.insert(definition.premise.ordinal)
        {
            return Err(Error::InvalidRecord);
        }
    }
    let mut slices = None;
    for &(expression, rhs) in group.word_redirects {
        work.visit()?;
        let position = *positions.get(&expression).ok_or(Error::InvalidRecord)?;
        let target = *positions.get(&rhs).ok_or(Error::InvalidRecord)?;
        if source.shape(position) == Shape::Variable {
            let word = source.node(position).ok_or(Error::InvalidRecord)?;
            let joined = source.node(target).ok_or(Error::InvalidRecord)?;
            let [high, low] = joined.arguments else {
                return Err(Error::InvalidRecord);
            };
            let width = word.width.ok_or(Error::InvalidRecord)?;
            let bits = |id| source.node(*positions.get(id)?)?.width;
            let split = bits(low).ok_or(Error::InvalidRecord)?;
            if slices.is_none() {
                slices = Some(slice_facts(source, &positions, &mut work)?);
            }
            let facts = slices.as_ref().ok_or(Error::InvalidRecord)?;
            if source.word_opcode(target) != WordOpcode::Concat
                || joined.constant.is_some()
                || joined.sort != word.sort
                || joined.width != word.width
                || split == 0
                || split >= width
                || bits(high) != Some(width - split)
                || !facts.contains(&(expression, width - 1, split, *high))
                || !facts.contains(&(expression, split - 1, 0, *low))
            {
                return Err(Error::InvalidRecord);
            }
        } else if !word_identity(source, &positions, position, rhs, &mut work)? {
            return Err(Error::InvalidRecord);
        }
        redirects.try_reserve(1).map_err(|_| work.allocation())?;
        if redirects.insert(position, Redirect::Node(target)).is_some() {
            return Err(Error::InvalidRecord);
        }
    }
    work.charge(source.node_count())?;
    work.charge(target.node_count())?;
    acyclic(source, &positions, &redirects, &mut work)?;
    nodes(
        source,
        target,
        &positions,
        &redirects,
        group.image,
        &mut work,
    )?;
    roots(
        source,
        target,
        &positions,
        &dropped,
        group.image,
        false,
        &mut work,
    )?;
    atoms(target, &mut work)?;
    work.visit()?;
    Ok(work.spent)
}

#[cfg(feature = "certify")]
pub(crate) fn check_augmentation<P: RewriteView>(
    source: P,
    target: P,
    control: &CheckControl,
    limit: usize,
) -> Result<(), Error> {
    augmentation(source, target, control, limit, false)
}

pub(crate) fn check_concats<P: RewriteView>(
    source: P,
    target: P,
    control: &CheckControl,
    limit: usize,
) -> Result<(), Error> {
    augmentation(source, target, control, limit, true)
}

fn augmentation<P: RewriteView>(
    source: P,
    target: P,
    control: &CheckControl,
    limit: usize,
    concats: bool,
) -> Result<(), Error> {
    let mut work = Work {
        control,
        limit,
        spent: 0,
    };
    work.visit()?;
    if source.epoch() != target.epoch()
        || source.bool_sort() != target.bool_sort()
        || source.width_count() != target.width_count()
        || source.root_count() != target.root_count()
        || source.node_count() > target.node_count()
    {
        return Err(Error::InvalidTarget);
    }
    index(source, &mut work)?;
    let extended = index(target, &mut work)?;
    let mut has_true = false;
    let mut has_false = false;
    for position in 0..source.node_count() {
        work.visit()?;
        let from = source.node(position).ok_or(Error::InvalidOriginal)?;
        let to = target.node(position).ok_or(Error::InvalidTarget)?;
        if from.id != to.id
            || from.kind != to.kind
            || from.sort != to.sort
            || from.width != to.width
            || source.shape(position) != target.shape(position)
            || from.arguments.len() != to.arguments.len()
        {
            return Err(Error::InvalidTarget);
        }
        for (&left, &right) in from.arguments.iter().zip(to.arguments) {
            work.visit()?;
            if left != right {
                return Err(Error::InvalidTarget);
            }
        }
        match (from.constant, to.constant) {
            (None, None) => {}
            (Some(left), Some(right)) if left.len() == right.len() => {
                for (&left, &right) in left.iter().zip(right) {
                    work.visit()?;
                    if left != right {
                        return Err(Error::InvalidTarget);
                    }
                }
            }
            _ => return Err(Error::InvalidTarget),
        }
        has_true |= from.kind == NodeKind::BoolConst(true);
        has_false |= from.kind == NodeKind::BoolConst(false);
    }
    let mut next = source.node_count();
    if concats {
        while next < target.node_count() {
            work.visit()?;
            let node = target.node(next).ok_or(Error::InvalidTarget)?;
            let [high, low] = node.arguments else {
                return Err(Error::InvalidTarget);
            };
            let width = |id| target.node(*extended.get(id)?)?.width.filter(|&w| w > 0);
            if target.word_opcode(next) != WordOpcode::Concat
                || node.constant.is_some()
                || node.width.is_none()
                || node.width != width(high).and_then(|h| h.checked_add(width(low)?))
            {
                return Err(Error::InvalidTarget);
            }
            next += 1;
        }
    } else if source.node_count() != target.node_count() {
        for (present, value) in [(has_true, true), (has_false, false)] {
            work.visit()?;
            if present {
                continue;
            }
            let node = target.node(next).ok_or(Error::InvalidTarget)?;
            if node.kind != NodeKind::BoolConst(value)
                || node.sort != source.bool_sort()
                || node.width.is_some()
                || !node.arguments.is_empty()
                || node.constant.is_some()
                || target.shape(next) != Shape::Other
            {
                return Err(Error::InvalidTarget);
            }
            next = next.checked_add(1).ok_or(Error::InvalidTarget)?;
        }
    }
    if next != target.node_count() {
        return Err(Error::InvalidTarget);
    }
    for position in 0..source.width_count() {
        work.visit()?;
        if source.width(position) != target.width(position) {
            return Err(Error::InvalidTarget);
        }
    }
    for position in 0..source.root_count() {
        work.visit()?;
        if source.root(position) != target.root(position) {
            return Err(Error::InvalidTarget);
        }
    }
    unchanged_atoms(source, target, &mut work)?;
    work.visit()
}

#[cfg(feature = "certify")]
pub(crate) fn check<P: RewriteView>(
    source: P,
    target: P,
    instances: &[Instance<P::Id>],
    image: &[usize],
    control: &CheckControl,
    limit: usize,
    rule: Rule,
) -> Result<(), Error> {
    let mut work = Work {
        control,
        limit,
        spent: 0,
    };
    work.visit()?;
    if source.epoch() != target.epoch()
        || source.bool_sort() != target.bool_sort()
        || source.width_count() != target.width_count()
    {
        return Err(Error::InvalidTarget);
    }
    for position in 0..source.width_count() {
        work.visit()?;
        if source.width(position) != target.width(position) {
            return Err(Error::InvalidTarget);
        }
    }
    let positions = index(source, &mut work)?;
    index(target, &mut work)?;
    let (redirects, dropped) = redirects(source, instances, rule, &positions, &mut work)?;
    acyclic(source, &positions, &redirects, &mut work)?;
    nodes(source, target, &positions, &redirects, image, &mut work)?;
    roots(
        source,
        target,
        &positions,
        &dropped,
        image,
        rule == Rule::Embedded,
        &mut work,
    )?;
    let mut identity = redirects.is_empty() && source.node_count() == target.node_count();
    for (position, &mapped) in image.iter().enumerate() {
        work.visit()?;
        identity &= position == mapped
            && source.node(position).ok_or(Error::InvalidOriginal)?.id
                == target.node(mapped).ok_or(Error::InvalidTarget)?.id;
    }
    if identity {
        unchanged_atoms(source, target, &mut work)?;
    } else {
        atoms(target, &mut work)?;
    }
    work.visit()
}

#[cfg(all(test, feature = "certify"))]
#[path = "bv_rewrite_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "bv_substitution_tests.rs"]
mod substitution_tests;
