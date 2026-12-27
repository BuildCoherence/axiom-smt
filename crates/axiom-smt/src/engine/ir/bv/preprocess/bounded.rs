use super::*;
use crate::certify::bv_algebra::{Error, Work};

fn reserve<T>(values: &mut Vec<T>, count: usize) -> Result<(), Error> {
    values
        .try_reserve_exact(count)
        .map_err(|_| Error::Allocation)
}

fn push<T>(values: &mut Vec<T>, value: T) -> Result<(), Error> {
    values.try_reserve(1).map_err(|_| Error::Allocation)?;
    values.push(value);
    Ok(())
}

fn get<T>(values: &[T], index: usize) -> Result<&T, Error> {
    values.get(index).ok_or(Error::Invalid)
}

fn target_id(epoch: u64, position: usize) -> Result<IrId, Error> {
    source_id(epoch, position).map_err(|_| Error::Limit)
}

fn position(positions: &FxHashMap<IrId, usize>, id: &IrId) -> Result<usize, Error> {
    positions.get(id).copied().ok_or(Error::Invalid)
}

fn copy<T: Copy>(source: &[T], work: &mut Work<'_>) -> Result<Vec<T>, Error> {
    work.charge(source.len())?;
    let mut result = Vec::new();
    reserve(&mut result, source.len())?;
    result.extend_from_slice(source);
    Ok(result)
}

fn box_exact<T>(values: Vec<T>) -> Result<Box<[T]>, Error> {
    // Boxing must not shrink through an infallible allocation.
    if std::mem::size_of::<T>() != 0 && values.capacity() != values.len() {
        return Err(Error::Allocation);
    }
    Ok(values.into_boxed_slice())
}

fn boxed_values<T>(mut values: Vec<T>, work: &mut Work<'_>) -> Result<Box<[T]>, Error> {
    work.charge(0)?;
    if std::mem::size_of::<T>() != 0 && values.capacity() != values.len() {
        work.charge(values.len())?;
        let mut exact = Vec::new();
        reserve(&mut exact, values.len())?;
        exact.append(&mut values);
        values = exact;
    }
    box_exact(values)
}

impl BvProblem {
    /// Append private concat expressions without changing any source occurrence.
    pub(crate) fn with_concats(
        &self,
        parts: &[(usize, [IrId; 2])],
        work: &mut Work<'_>,
    ) -> Result<Self, Error> {
        let mut nodes = Vec::new();
        let count = self
            .nodes
            .len()
            .checked_add(parts.len())
            .ok_or(Error::Limit)?;
        work.charge(count)?;
        reserve(&mut nodes, count)?;
        let mut next = 0;
        for node in &self.nodes {
            work.charge(1)?;
            next = next.max(node.id.index);
            nodes.push(BvSourceNode {
                arguments: box_exact(copy(&node.arguments, work)?)?,
                id: node.id,
                kind: node.kind,
                sort: node.sort,
                width: node.width,
                constant: node.constant.clone(),
            });
        }
        for &(position, arguments) in parts {
            work.charge(1)?;
            let word = get(&self.nodes, position)?;
            next = next.checked_add(1).ok_or(Error::Limit)?;
            nodes.push(BvSourceNode {
                id: IrId {
                    epoch: self.epoch,
                    index: next,
                },
                kind: IrKind::BitVector(BvKind::Concat),
                sort: word.sort,
                width: word.width,
                arguments: box_exact(copy(&arguments, work)?)?,
                constant: None,
            });
        }
        Ok(Self {
            epoch: self.epoch,
            boolean: self.boolean,
            nodes: box_exact(nodes)?,
            widths: box_exact(copy(&self.widths, work)?)?,
            roots: box_exact(copy(&self.roots, work)?)?,
            atoms: box_exact(copy(&self.atoms, work)?)?,
        })
    }

    pub(crate) fn bounded_substitute(
        &self,
        redirect: &FxHashMap<IrId, IrId>,
        drop_roots: &FxHashSet<u32>,
        work: &mut Work<'_>,
    ) -> Result<(Self, Vec<usize>), Error> {
        let count = self.nodes.len();
        work.charge(count)?;
        let mut positions = FxHashMap::default();
        positions
            .try_reserve(count)
            .map_err(|_| Error::Allocation)?;
        let mut constants = FxHashMap::<u32, Arc<[bool]>>::default();
        for (index, node) in self.nodes.iter().enumerate() {
            work.charge(1)?;
            if node.id.epoch != self.epoch || positions.insert(node.id, index).is_some() {
                return Err(Error::Invalid);
            }
            for argument in &node.arguments {
                work.charge(1)?;
                if position(&positions, argument)? >= index {
                    return Err(Error::Invalid);
                }
            }
            match (node.kind, &node.constant) {
                (IrKind::BitVector(BvKind::Constant(id)), Some(bits)) => {
                    work.charge(bits.len())?;
                    if node.width.map(|width| width.get() as usize) != Some(bits.len()) {
                        return Err(Error::Invalid);
                    }
                    if let Some(old) = constants.get(&id.0) {
                        work.charge(old.len())?;
                        if old != bits {
                            return Err(Error::Invalid);
                        }
                    } else {
                        constants.try_reserve(1).map_err(|_| Error::Allocation)?;
                        constants.insert(id.0, bits.clone());
                    }
                }
                (IrKind::BitVector(BvKind::Constant(_)), None) | (_, Some(_)) => {
                    return Err(Error::Invalid);
                }
                _ => {}
            }
        }
        for (variable, rhs) in redirect {
            work.charge(1)?;
            position(&positions, variable)?;
            position(&positions, rhs)?;
        }
        work.charge(self.roots.len())?;
        let mut root_ordinals = FxHashSet::default();
        root_ordinals
            .try_reserve(self.roots.len())
            .map_err(|_| Error::Allocation)?;
        for root in self.roots.iter() {
            work.charge(1)?;
            position(&positions, &root.node)?;
            if !root_ordinals.insert(root.ordinal) {
                return Err(Error::Invalid);
            }
        }
        for ordinal in drop_roots {
            work.charge(1)?;
            if !root_ordinals.contains(ordinal) {
                return Err(Error::Invalid);
            }
        }
        work.charge(count)?;
        let mut state = Vec::new();
        reserve(&mut state, count)?;
        state.resize(count, 0u8);
        let mut image = Vec::new();
        reserve(&mut image, count)?;
        image.resize(count, usize::MAX);
        let mut order = Vec::new();
        reserve(&mut order, count)?;
        let mut pending = Vec::new();
        // Keep the dormant substitution entry's survivor-first ordering.
        for survivors_only in [true, false] {
            for (start, node) in self.nodes.iter().enumerate() {
                work.charge(1)?;
                if survivors_only && redirect.contains_key(&node.id) {
                    continue;
                }
                push(&mut pending, (start, false))?;
                while let Some((index, emit)) = pending.pop() {
                    work.charge(1)?;
                    let status = *get(&state, index)?;
                    if status == 2 {
                        continue;
                    }
                    if emit {
                        *state.get_mut(index).ok_or(Error::Invalid)? = 2;
                        push(&mut order, index)?;
                        continue;
                    }
                    if status == 1 {
                        return Err(Error::Invalid);
                    }
                    *state.get_mut(index).ok_or(Error::Invalid)? = 1;
                    push(&mut pending, (index, true))?;
                    let node = get(&self.nodes, index)?;
                    if let Some(rhs) = redirect.get(&node.id) {
                        work.charge(1)?;
                        push(&mut pending, (position(&positions, rhs)?, false))?;
                    } else {
                        for argument in node.arguments.iter().rev() {
                            work.charge(1)?;
                            push(&mut pending, (position(&positions, argument)?, false))?;
                        }
                    }
                }
            }
        }
        let mut nodes = Vec::<BvSourceNode>::new();
        reserve(&mut nodes, count)?;
        let mut canonical = FxHashMap::default();
        work.charge(count)?;
        canonical
            .try_reserve(count)
            .map_err(|_| Error::Allocation)?;
        for index in order {
            work.charge(1)?;
            let node = get(&self.nodes, index)?;
            let target = if let Some(rhs) = redirect.get(&node.id) {
                *get(&image, position(&positions, rhs)?)?
            } else {
                let mut argument_positions = Vec::new();
                reserve(&mut argument_positions, node.arguments.len())?;
                let mut arguments = Vec::new();
                reserve(&mut arguments, node.arguments.len())?;
                for argument in &node.arguments {
                    work.charge(1)?;
                    let mapped = *get(&image, position(&positions, argument)?)?;
                    if mapped >= nodes.len() {
                        return Err(Error::Invalid);
                    }
                    argument_positions.push(mapped);
                    arguments.push(target_id(self.epoch, mapped)?);
                }
                let key = CanonicalKey {
                    kind: node.kind,
                    sort: node.sort,
                    width: node.width,
                    arguments: argument_positions,
                    constant_id: match node.kind {
                        IrKind::BitVector(BvKind::Constant(id)) => Some(id.0),
                        _ => None,
                    },
                };
                work.charge(key.arguments.len().saturating_mul(2).saturating_add(1))?;
                if let Some(&existing) = canonical.get(&key) {
                    existing
                } else {
                    work.charge(key.arguments.len().saturating_add(1))?;
                    canonical.try_reserve(1).map_err(|_| Error::Allocation)?;
                    let target = nodes.len();
                    if let Some(bits) = &node.constant {
                        work.charge(bits.len())?;
                    }
                    push(
                        &mut nodes,
                        BvSourceNode {
                            id: target_id(self.epoch, target)?,
                            kind: node.kind,
                            sort: node.sort,
                            width: node.width,
                            arguments: boxed_values(arguments, work)?,
                            constant: node.constant.clone(),
                        },
                    )?;
                    canonical.insert(key, target);
                    target
                }
            };
            if target >= nodes.len() {
                return Err(Error::Invalid);
            }
            *image.get_mut(index).ok_or(Error::Invalid)? = target;
        }
        let mut roots = Vec::new();
        reserve(&mut roots, self.roots.len())?;
        for root in self.roots.iter() {
            work.charge(1)?;
            if drop_roots.contains(&root.ordinal) {
                continue;
            }
            let target = *get(&image, position(&positions, &root.node)?)?;
            roots.push(BvRootOccurrence {
                ordinal: u32::try_from(roots.len()).map_err(|_| Error::Limit)?,
                node: target_id(self.epoch, target)?,
            });
        }
        let mut atoms = Vec::new();
        reserve(&mut atoms, nodes.len())?;
        let mut seen = FxHashSet::default();
        seen.try_reserve(nodes.len())
            .map_err(|_| Error::Allocation)?;
        for node in &nodes {
            work.charge(1)?;
            let kind = match node.kind {
                IrKind::Ground(Operator::Equal) => {
                    let [a, b] = &node.arguments[..] else {
                        return Err(Error::Invalid);
                    };
                    AtomKind::Equality(*a, *b)
                }
                IrKind::Ground(Operator::Apply(_) | Operator::Distinct) | IrKind::BitVector(_)
                    if node.sort == self.boolean && node.width.is_none() =>
                {
                    AtomKind::Boolean(node.id)
                }
                _ => continue,
            };
            work.charge(1)?;
            if seen.insert(kind) {
                atoms.push((
                    AtomId {
                        epoch: self.epoch,
                        index: u32::try_from(atoms.len()).map_err(|_| Error::Limit)?,
                    },
                    kind,
                ));
            }
        }
        let widths = copy(&self.widths, work)?;
        Ok((
            Self {
                epoch: self.epoch,
                boolean: self.boolean,
                nodes: boxed_values(nodes, work)?,
                widths: boxed_values(widths, work)?,
                roots: boxed_values(roots, work)?,
                atoms: boxed_values(atoms, work)?,
            },
            image,
        ))
    }
}

#[cfg(test)]
#[path = "bounded_tests.rs"]
mod tests;
