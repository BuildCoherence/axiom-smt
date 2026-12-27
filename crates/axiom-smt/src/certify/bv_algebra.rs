use super::bv_roots::{NodeKind, NodeView, ProblemView, Root};
use crate::check_control::{CheckControl, StopReason};
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Invalid,
    Limit,
    Allocation,
    Stopped(StopReason),
}

pub(crate) struct Work<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> Work<'a> {
    pub(crate) fn new(control: &'a CheckControl, limit: usize) -> Self {
        Self {
            control,
            remaining: limit,
        }
    }

    pub(crate) fn charge(&mut self, count: usize) -> Result<(), Error> {
        self.control.poll().map_err(Error::Stopped)?;
        self.remaining = self.remaining.checked_sub(count).ok_or(Error::Limit)?;
        Ok(())
    }

    pub(crate) fn remaining(&self) -> usize {
        self.remaining
    }

    fn heap(&mut self, count: usize) -> Result<(), Error> {
        self.charge((usize::BITS - count.leading_zeros()) as usize + 1)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Opcode {
    Equal,
    Multiply,
    Negate,
    Shl,
    Subtract,
    Urem,
    Constant,
    AndBits,
    OrBits,
    XorBits,
    Atom,
    Other,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Atom<Id> {
    Equality(Id, Id),
    Boolean(Id),
}

pub(crate) trait AlgebraView: ProblemView<Id: Ord, Sort: Hash> {
    fn opcode(&self, index: usize) -> Opcode;
    fn node_epoch(&self, index: usize) -> Option<u64>;
    fn algebra_atom(&self, index: usize) -> Option<(u64, u32, Atom<Self::Id>)>;
}

pub(crate) struct Group<Id> {
    pub(crate) epoch: u64,
    pub(crate) roots: Vec<Root<Id>>,
    pub(crate) equalities: Vec<Id>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Factor<Id> {
    Word(Id),
    ShiftUnit(u32, Id),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Coefficient {
    One,
    MinusOne,
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, Eq, PartialEq)]
struct Product<Id> {
    coefficient: Coefficient,
    monomial: Vec<(Factor<Id>, u64)>,
}

pub(crate) struct Prover<P: AlgebraView> {
    source: P,
    positions: HashMap<P::Id, usize>,
    products: HashMap<usize, Product<P::Id>>,
    aliases: HashMap<P::Id, P::Id>,
}

type SourceNode<'a, P> =
    NodeView<'a, <P as ProblemView>::Id, <P as ProblemView>::Kind, <P as ProblemView>::Sort>;

fn reserve<T>(values: &mut Vec<T>, count: usize) -> Result<(), Error> {
    values.try_reserve(count).map_err(|_| Error::Allocation)
}

fn arity(opcode: Opcode) -> Option<usize> {
    match opcode {
        Opcode::Multiply | Opcode::Shl | Opcode::Subtract | Opcode::Urem => Some(2),
        Opcode::Negate => Some(1),
        _ => None,
    }
}

impl<P: AlgebraView> Prover<P> {
    pub(crate) fn new(source: P, work: &mut Work<'_>) -> Result<Self, Error> {
        work.charge(source.node_count())?;
        work.charge(source.width_count())?;
        let mut widths = HashMap::new();
        widths
            .try_reserve(source.width_count())
            .map_err(|_| Error::Allocation)?;
        for index in 0..source.width_count() {
            work.charge(0)?;
            let (sort, width) = source.width(index).ok_or(Error::Invalid)?;
            if width == 0 || widths.insert(sort, width).is_some_and(|old| old != width) {
                return Err(Error::Invalid);
            }
        }
        let mut positions = HashMap::new();
        positions
            .try_reserve(source.node_count())
            .map_err(|_| Error::Allocation)?;
        let mut aliases = HashMap::new();
        let mut commutative_words = HashMap::new();
        for index in 0..source.node_count() {
            work.charge(0)?;
            let node = source.node(index).ok_or(Error::Invalid)?;
            if source.node_epoch(index) != Some(source.epoch())
                || positions.insert(node.id, index).is_some()
            {
                return Err(Error::Invalid);
            }
            let product = arity(source.opcode(index));
            let commutative = matches!(
                source.opcode(index),
                Opcode::AndBits | Opcode::OrBits | Opcode::XorBits
            );
            if let Some(arity) = product {
                if node.arguments.len() != arity || node.width.is_none() || node.constant.is_some()
                {
                    return Err(Error::Invalid);
                }
            }
            if commutative
                && (node.arguments.len() < 2 || node.width.is_none() || node.constant.is_some())
            {
                return Err(Error::Invalid);
            }
            for child in node.arguments {
                work.charge(1)?;
                let position = *positions.get(child).ok_or(Error::Invalid)?;
                if position >= index {
                    return Err(Error::Invalid);
                }
                if product.is_some() || commutative {
                    let child = source.node(position).ok_or(Error::Invalid)?;
                    if child.sort != node.sort || child.width != node.width {
                        return Err(Error::Invalid);
                    }
                }
            }
            if let Some(width) = node.width {
                work.charge(1)?;
                if widths.get(&node.sort) != Some(&width) {
                    return Err(Error::Invalid);
                }
            }
            if let Some(bits) = node.constant {
                work.charge(bits.len())?;
                if node.width.and_then(|w| usize::try_from(w).ok()) != Some(bits.len()) {
                    return Err(Error::Invalid);
                }
            }
            if commutative {
                let count = node.arguments.len();
                work.charge(count.saturating_mul((usize::BITS - count.leading_zeros()) as usize))?;
                let mut arguments = Vec::new();
                reserve(&mut arguments, count)?;
                arguments.extend(
                    node.arguments
                        .iter()
                        .map(|id| aliases.get(id).copied().unwrap_or(*id)),
                );
                arguments.sort_unstable();
                commutative_words
                    .try_reserve(1)
                    .map_err(|_| Error::Allocation)?;
                let representative = *commutative_words
                    .entry((source.opcode(index), node.sort, arguments))
                    .or_insert(node.id);
                aliases.try_reserve(1).map_err(|_| Error::Allocation)?;
                aliases.insert(node.id, representative);
            }
        }
        Ok(Self {
            source,
            positions,
            products: HashMap::new(),
            aliases,
        })
    }

    fn node(&self, position: usize) -> Result<SourceNode<'_, P>, Error> {
        self.source.node(position).ok_or(Error::Invalid)
    }

    fn position(&self, id: P::Id) -> Result<usize, Error> {
        self.positions.get(&id).copied().ok_or(Error::Invalid)
    }

    fn product(&mut self, root: usize, work: &mut Work<'_>) -> Result<(), Error> {
        if self.products.contains_key(&root) {
            return Ok(());
        }
        let word = self.node(root)?;
        let width = word.width.ok_or(Error::Invalid)?;
        let mut weights = HashMap::<usize, u64>::new();
        weights.try_reserve(1).map_err(|_| Error::Allocation)?;
        weights.insert(root, 1);
        let mut pending = BinaryHeap::new();
        pending.try_reserve(1).map_err(|_| Error::Allocation)?;
        pending.push(root);
        let mut factors = HashMap::<Factor<P::Id>, u64>::new();
        let mut negative = false;
        while let Some(position) = pending.pop() {
            work.heap(pending.len().saturating_add(1))?;
            work.charge(1)?;
            let count = weights[&position];
            let node = self.node(position)?;
            if node.sort != word.sort || node.width != word.width {
                return Err(Error::Invalid);
            }
            let opcode = self.source.opcode(position);
            let factor = match opcode {
                Opcode::Multiply => None,
                Opcode::Negate => {
                    negative ^= count & 1 != 0;
                    None
                }
                Opcode::Shl => Some(Factor::ShiftUnit(
                    width,
                    self.aliases
                        .get(&node.arguments[1])
                        .copied()
                        .unwrap_or(node.arguments[1]),
                )),
                _ => Some(Factor::Word(
                    self.aliases.get(&node.id).copied().unwrap_or(node.id),
                )),
            };
            if let Some(factor) = factor {
                work.charge(1)?;
                factors.try_reserve(1).map_err(|_| Error::Allocation)?;
                let old = factors.entry(factor).or_default();
                *old = old.checked_add(count).ok_or(Error::Limit)?;
            }
            let children = match opcode {
                Opcode::Multiply | Opcode::Negate => node.arguments,
                Opcode::Shl => &node.arguments[..1],
                _ => &[],
            };
            for child in children {
                work.charge(1)?;
                let child = self.position(*child)?;
                weights.try_reserve(1).map_err(|_| Error::Allocation)?;
                if let Some(old) = weights.get_mut(&child) {
                    *old = old.checked_add(count).ok_or(Error::Limit)?;
                } else {
                    weights.insert(child, count);
                    pending.try_reserve(1).map_err(|_| Error::Allocation)?;
                    work.heap(pending.len().saturating_add(1))?;
                    pending.push(child);
                }
            }
        }
        let mut monomial = Vec::new();
        reserve(&mut monomial, factors.len())?;
        let mut ordered = BinaryHeap::new();
        ordered
            .try_reserve(factors.len())
            .map_err(|_| Error::Allocation)?;
        for factor in factors {
            work.heap(ordered.len().saturating_add(1))?;
            ordered.push(factor);
        }
        while !ordered.is_empty() {
            work.heap(ordered.len())?;
            monomial.push(ordered.pop().ok_or(Error::Invalid)?);
        }
        self.products
            .try_reserve(1)
            .map_err(|_| Error::Allocation)?;
        self.products.insert(
            root,
            Product {
                coefficient: if negative && width > 1 {
                    Coefficient::MinusOne
                } else {
                    Coefficient::One
                },
                monomial,
            },
        );
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn forge_descriptor(
        &mut self,
        destination: P::Id,
        source: P::Id,
        work: &mut Work<'_>,
    ) -> Result<(), Error> {
        let source = self.position(source)?;
        let destination = self.position(destination)?;
        self.product(source, work)?;
        self.products
            .insert(destination, self.products[&source].clone());
        Ok(())
    }

    fn literal(&self, id: P::Id, work: &mut Work<'_>) -> Result<Option<&[bool]>, Error> {
        let index = self.position(id)?;
        let node = self.node(index)?;
        if self.source.opcode(index) != Opcode::Constant || !node.arguments.is_empty() {
            return Ok(None);
        }
        let bits = node.constant.ok_or(Error::Invalid)?;
        work.charge(bits.len())?;
        Ok(Some(bits))
    }

    // For d = 2^k the unsigned remainder is exactly the low k bits.
    // The typed edges and arities have already been checked by Prover::new.
    fn remainder_mask(&self, rem: usize, and: usize, work: &mut Work<'_>) -> Result<bool, Error> {
        let [value, divisor] = self.node(rem)?.arguments else {
            return Err(Error::Invalid);
        };
        let mask = match self.node(and)?.arguments {
            [a, b] if a == value => *b,
            [a, b] if b == value => *a,
            _ => return Ok(false),
        };
        let Some(bits) = self.literal(*divisor, work)? else {
            return Ok(false);
        };
        let Some(k) = bits.iter().position(|&bit| bit) else {
            return Ok(false);
        };
        if bits[k + 1..].contains(&true) {
            return Ok(false);
        }
        if let Some(bits) = self.literal(mask, work)? {
            return Ok(bits.iter().enumerate().all(|(i, &bit)| bit == (i < k)));
        }
        let index = self.position(mask)?;
        if self.source.opcode(index) != Opcode::Subtract {
            return Ok(false);
        }
        let [base, decrement] = self.node(index)?.arguments else {
            return Err(Error::Invalid);
        };
        Ok(base == divisor
            && self
                .literal(*decrement, work)?
                .is_some_and(|bits| bits[0] && !bits[1..].contains(&true)))
    }

    fn equivalent(
        &mut self,
        left: P::Id,
        right: P::Id,
        work: &mut Work<'_>,
    ) -> Result<bool, Error> {
        let mut pending = Vec::new();
        reserve(&mut pending, 1)?;
        pending.push((self.position(left)?, self.position(right)?));
        let mut seen = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            work.charge(1)?;
            let a = self.node(left)?;
            let b = self.node(right)?;
            if a.sort != b.sort || a.width != b.width {
                return Ok(false);
            }
            if left == right {
                continue;
            }
            seen.try_reserve(1).map_err(|_| Error::Allocation)?;
            if !seen.insert((left, right)) {
                continue;
            }
            match (self.source.opcode(left), self.source.opcode(right)) {
                (Opcode::Urem, Opcode::AndBits) if self.remainder_mask(left, right, work)? => {
                    continue
                }
                (Opcode::AndBits, Opcode::Urem) if self.remainder_mask(right, left, work)? => {
                    continue
                }
                _ => {}
            }
            if a.width.is_some() {
                self.product(left, work)?;
                self.product(right, work)?;
                let a = &self.products[&left];
                let b = &self.products[&right];
                work.charge(a.monomial.len().saturating_add(b.monomial.len()))?;
                if a == b {
                    continue;
                }
            }
            let a = self.node(left)?;
            let b = self.node(right)?;
            if let Some(bits) = a.constant {
                work.charge(bits.len())?;
            }
            if a.kind != b.kind
                || self.source.opcode(left) != self.source.opcode(right)
                || a.arguments.len() != b.arguments.len()
                || a.constant != b.constant
            {
                return Ok(false);
            }
            if a.arguments.is_empty() {
                return Ok(false);
            }
            reserve(&mut pending, a.arguments.len())?;
            for (&a, &b) in a.arguments.iter().zip(b.arguments) {
                work.charge(1)?;
                pending.push((self.position(a)?, self.position(b)?));
            }
        }
        Ok(true)
    }

    pub(crate) fn equality(&mut self, id: P::Id, work: &mut Work<'_>) -> Result<bool, Error> {
        work.charge(1)?;
        let position = self.position(id)?;
        let node = self.node(position)?;
        if self.source.opcode(position) != Opcode::Equal
            || node.arguments.len() != 2
            || node.sort != self.source.bool_sort()
            || node.width.is_some()
            || node.constant.is_some()
        {
            return Ok(false);
        }
        let left = node.arguments[0];
        let right = node.arguments[1];
        let a = self.node(self.position(left)?)?;
        let b = self.node(self.position(right)?)?;
        if a.width.is_none() || a.width != b.width || a.sort != b.sort {
            return Ok(false);
        }
        self.equivalent(left, right, work)
    }
}

pub(crate) fn check<P: AlgebraView>(
    source: P,
    target: P,
    group: &Group<P::Id>,
    work: &mut Work<'_>,
) -> Result<(), Error> {
    work.charge(1)?;
    if group.epoch != source.epoch()
        || target.epoch() != source.epoch()
        || source.bool_sort() != target.bool_sort()
        || group.roots.len() != source.root_count()
        || source.root_count() != target.root_count()
        || source.width_count() != target.width_count()
        || source.node_count() != target.node_count()
    {
        return Err(Error::Invalid);
    }
    for (index, &guard) in group.roots.iter().enumerate() {
        work.charge(1)?;
        if source.root(index) != Some(guard) || target.root(index) != Some(guard) {
            return Err(Error::Invalid);
        }
    }
    for index in 0..source.width_count() {
        work.charge(1)?;
        if source.width(index) != target.width(index) {
            return Err(Error::Invalid);
        }
    }
    let mut prover = Prover::new(source, work)?;
    let mut selected = HashSet::new();
    selected
        .try_reserve(group.equalities.len())
        .map_err(|_| Error::Allocation)?;
    for &id in &group.equalities {
        work.charge(1)?;
        if !selected.insert(id) || !prover.equality(id, work)? {
            return Err(Error::Invalid);
        }
    }
    for index in 0..source.node_count() {
        work.charge(1)?;
        let a = source.node(index).ok_or(Error::Invalid)?;
        let b = target.node(index).ok_or(Error::Invalid)?;
        if a.id != b.id
            || target.node_epoch(index) != Some(target.epoch())
            || a.sort != b.sort
            || a.width != b.width
        {
            return Err(Error::Invalid);
        }
        if selected.contains(&a.id) {
            if b.kind != NodeKind::BoolConst(true)
                || !b.arguments.is_empty()
                || b.constant.is_some()
                || target.opcode(index) != Opcode::Other
            {
                return Err(Error::Invalid);
            }
        } else {
            work.charge(a.arguments.len())?;
            if let Some(bits) = a.constant {
                work.charge(bits.len())?;
            }
            if a.kind != b.kind
                || a.arguments != b.arguments
                || a.constant != b.constant
                || source.opcode(index) != target.opcode(index)
            {
                return Err(Error::Invalid);
            }
        }
    }
    let mut seen = HashSet::new();
    seen.try_reserve(target.atom_count())
        .map_err(|_| Error::Allocation)?;
    let mut next = 0usize;
    for index in 0..target.node_count() {
        work.charge(1)?;
        let node = target.node(index).ok_or(Error::Invalid)?;
        let atom = match target.opcode(index) {
            Opcode::Equal => {
                let [a, b] = node.arguments else {
                    return Err(Error::Invalid);
                };
                Atom::Equality(*a, *b)
            }
            Opcode::Atom if node.sort == target.bool_sort() && node.width.is_none() => {
                Atom::Boolean(node.id)
            }
            _ => continue,
        };
        seen.try_reserve(1).map_err(|_| Error::Allocation)?;
        if !seen.insert(atom) {
            continue;
        }
        if target.algebra_atom(next)
            != Some((
                target.epoch(),
                u32::try_from(next).map_err(|_| Error::Invalid)?,
                atom,
            ))
        {
            return Err(Error::Invalid);
        }
        next += 1;
    }
    if next != target.atom_count() {
        return Err(Error::Invalid);
    }
    Ok(())
}
