use super::*;
use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::engine::bv_preprocess::Walk;

type RewriteResult = Result<(BvProblem, Vec<usize>), ProducerFailure<BvError>>;

#[path = "preprocess/bounded.rs"]
mod bounded;

fn source_id(epoch: u64, position: usize) -> Result<IrId, BvError> {
    Ok(IrId {
        epoch,
        index: u32::try_from(position).map_err(|_| BvError::Ir(IrError::IdExhausted))?,
    })
}

fn copy_nodes(
    nodes: &[BvSourceNode],
    walk: &mut Walk<'_>,
) -> Result<Vec<BvSourceNode>, StopReason> {
    let mut result = Vec::with_capacity(nodes.len());
    for node in nodes {
        walk.visit()?;
        result.push(BvSourceNode {
            id: node.id,
            kind: node.kind,
            sort: node.sort,
            width: node.width,
            arguments: walk.copy(&node.arguments)?.into(),
            constant: node.constant.clone(),
        });
    }
    Ok(result)
}

impl BvProblem {
    /// A private restriction for model search. Preserve every node identity
    /// so its values can be evaluated directly on the unrestricted query.
    pub(in crate::engine) fn with_divisor_two(
        &self,
        i: usize,
        control: &CheckControl,
    ) -> Result<Option<Self>, StopReason> {
        let mut walk = Walk::new(control);
        let mut next = 0;
        for node in &self.nodes {
            walk.visit()?;
            if let IrKind::BitVector(BvKind::Constant(id)) = node.kind {
                next = next.max(id.0.saturating_add(1));
            }
        }
        let node = &self.nodes[i];
        if !matches!(node.kind, IrKind::Ground(Operator::Apply(_)))
            || !node.arguments.is_empty()
            || next == u32::MAX
        {
            return Ok(None);
        }
        let Some(width) = node.width.filter(|w| (2..=64).contains(&w.get())) else {
            return Ok(None);
        };
        let mut bits = vec![false; width.get() as usize];
        bits[1] = true;
        let mut copy = self.with_roots(walk.copy(&self.roots)?, control)?;
        copy.nodes[i].kind = IrKind::BitVector(BvKind::Constant(BvValueId(next)));
        copy.nodes[i].constant = Some(bits.into());
        Ok(Some(copy))
    }

    #[cfg(test)]
    pub(crate) fn algebra_test_nodes(&mut self) -> &mut [BvSourceNode] {
        &mut self.nodes
    }

    #[cfg(test)]
    pub(crate) fn algebra_test_atoms(&mut self) -> &mut [(AtomId, AtomKind)] {
        &mut self.atoms
    }

    pub(crate) fn node_epoch(&self, index: usize) -> Option<u64> {
        self.nodes.get(index).map(|node| node.id.epoch)
    }

    pub(crate) fn with_true_equalities(
        &self,
        equalities: &FxHashSet<IrId>,
        control: &CheckControl,
        tick: &mut impl FnMut(usize) -> Result<(), crate::certify::bv_algebra::Error>,
    ) -> Result<Self, crate::certify::bv_algebra::Error> {
        use crate::certify::bv_algebra::Error;
        let mut nodes = Vec::new();
        nodes
            .try_reserve_exact(self.nodes.len())
            .map_err(|_| Error::Allocation)?;
        for node in self.nodes.iter() {
            tick(1)?;
            let mut arguments = Vec::new();
            let folded = equalities.contains(&node.id);
            if !folded {
                tick(node.arguments.len())?;
                arguments
                    .try_reserve_exact(node.arguments.len())
                    .map_err(|_| Error::Allocation)?;
                arguments.extend_from_slice(&node.arguments);
            }
            nodes.push(BvSourceNode {
                id: node.id,
                kind: if folded {
                    IrKind::Ground(Operator::BoolConst(true))
                } else {
                    node.kind
                },
                sort: node.sort,
                width: node.width,
                arguments: arguments.into_boxed_slice(),
                constant: if folded { None } else { node.constant.clone() },
            });
        }
        let mut atoms = Vec::new();
        let mut seen = FxHashSet::default();
        for node in &nodes {
            tick(1)?;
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
            seen.try_reserve(1).map_err(|_| Error::Allocation)?;
            if seen.insert(kind) {
                atoms.try_reserve(1).map_err(|_| Error::Allocation)?;
                atoms.push((
                    AtomId {
                        epoch: self.epoch,
                        index: u32::try_from(atoms.len()).map_err(|_| Error::Limit)?,
                    },
                    kind,
                ));
            }
        }
        tick(self.widths.len())?;
        let mut widths = Vec::new();
        widths
            .try_reserve_exact(self.widths.len())
            .map_err(|_| Error::Allocation)?;
        widths.extend_from_slice(&self.widths);
        tick(self.roots.len())?;
        let mut roots = Vec::new();
        roots
            .try_reserve_exact(self.roots.len())
            .map_err(|_| Error::Allocation)?;
        roots.extend_from_slice(&self.roots);
        control.poll().map_err(Error::Stopped)?;
        Ok(Self {
            epoch: self.epoch,
            boolean: self.boolean,
            nodes: nodes.into_boxed_slice(),
            widths: widths.into_boxed_slice(),
            roots: roots.into_boxed_slice(),
            atoms: atoms.into_boxed_slice(),
        })
    }

    pub(crate) fn substitute(
        &self,
        redirect: &FxHashMap<IrId, IrId>,
        drop_roots: &FxHashSet<u32>,
        control: &CheckControl,
    ) -> RewriteResult {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let mut walk = Walk::new(control);
        if redirect.is_empty() && drop_roots.is_empty() {
            let mut image = Vec::with_capacity(self.nodes.len());
            for index in 0..self.nodes.len() {
                walk.visit().map_err(ProducerFailure::Stopped)?;
                image.push(index);
            }
            let roots = walk.copy(&self.roots).map_err(ProducerFailure::Stopped)?;
            return Ok((
                self.with_roots(roots, control)
                    .map_err(ProducerFailure::Stopped)?,
                image,
            ));
        }
        let mut tick = || walk.visit().map_err(ProducerFailure::Stopped);
        let nodes = self.nodes();
        let count = nodes.len();
        let mut pos = FxHashMap::default();
        let mut state = Vec::with_capacity(count);
        let mut image = Vec::with_capacity(count);
        for (index, node) in nodes.iter().enumerate() {
            tick()?;
            pos.insert(node.id, index);
            state.push(0u8);
            image.push(0usize);
        }
        let mut order = Vec::with_capacity(count);
        // Visit survivors in source order; only new dependencies precede their source position.
        for (survivors_only, start) in [true, false]
            .into_iter()
            .flat_map(|survivors_only| (0..count).map(move |index| (survivors_only, index)))
        {
            tick()?;
            if survivors_only && redirect.contains_key(&nodes[start].id) {
                continue;
            }
            let mut pending = vec![(start, false)];
            while let Some((index, emit)) = pending.pop() {
                tick()?;
                if state[index] == 2 {
                    continue;
                }
                if emit {
                    state[index] = 2;
                    order.push(index);
                } else {
                    if state[index] == 1 {
                        return Err(BvError::Ir(IrError::IdExhausted).into());
                    }
                    state[index] = 1;
                    pending.push((index, true));
                    if let Some(rhs) = redirect.get(&nodes[index].id) {
                        pending.push((pos[rhs], false));
                    } else {
                        for argument in nodes[index].arguments.iter().rev() {
                            tick()?;
                            pending.push((pos[argument], false));
                        }
                    }
                }
            }
        }
        let epoch = self.epoch;
        let mut new_nodes: Vec<BvSourceNode> = Vec::with_capacity(count);
        let mut canonical = FxHashMap::default();
        for &index in &order {
            tick()?;
            let node = &nodes[index];
            let position = if let Some(rhs) = redirect.get(&node.id) {
                image[pos[rhs]]
            } else {
                let mut new_arguments = Vec::with_capacity(node.arguments.len());
                let mut arguments = Vec::with_capacity(node.arguments.len());
                for argument in &node.arguments {
                    tick()?;
                    let position = image[pos[argument]];
                    new_arguments.push(position);
                    arguments.push(source_id(epoch, position)?);
                }
                let constant_id = match node.kind {
                    IrKind::BitVector(BvKind::Constant(id)) => Some(id.0),
                    _ => None,
                };
                let key = CanonicalKey {
                    kind: node.kind,
                    sort: node.sort,
                    width: node.width,
                    arguments: new_arguments,
                    constant_id,
                };
                match canonical.get(&key) {
                    Some(&position) => position,
                    None => {
                        let position = new_nodes.len();
                        new_nodes.push(BvSourceNode {
                            id: source_id(epoch, position)?,
                            kind: node.kind,
                            sort: node.sort,
                            width: node.width,
                            arguments: arguments.into(),
                            constant: node.constant.clone(),
                        });
                        canonical.insert(key, position);
                        position
                    }
                }
            };
            image[index] = position;
        }
        let mut roots = Vec::new();
        for root in self.roots() {
            tick()?;
            if drop_roots.contains(&root.ordinal) {
                continue;
            }
            roots.push(BvRootOccurrence {
                ordinal: u32::try_from(roots.len())
                    .map_err(|_| BvError::Ir(IrError::IdExhausted))?,
                node: source_id(epoch, image[pos[&root.node]])?,
            });
        }
        let boolean = self.roots().first().map(|root| nodes[pos[&root.node]].sort);
        let mut atoms = Vec::new();
        let mut seen = FxHashSet::default();
        for node in &new_nodes {
            tick()?;
            let kind = match node.kind {
                IrKind::Ground(Operator::Equal) => {
                    AtomKind::Equality(node.arguments[0], node.arguments[1])
                }
                IrKind::Ground(Operator::Apply(_) | Operator::Distinct) | IrKind::BitVector(_)
                    if boolean == Some(node.sort) =>
                {
                    AtomKind::Boolean(node.id)
                }
                _ => continue,
            };
            if seen.insert(kind) {
                atoms.push((
                    AtomId {
                        epoch,
                        index: u32::try_from(atoms.len())
                            .map_err(|_| BvError::Ir(IrError::IdExhausted))?,
                    },
                    kind,
                ));
            }
        }
        let widths = walk.copy(&self.widths).map_err(ProducerFailure::Stopped)?;
        control.poll().map_err(ProducerFailure::Stopped)?;
        Ok((
            BvProblem {
                epoch,
                boolean: self.boolean,
                nodes: new_nodes.into(),
                widths: widths.into(),
                roots: roots.into(),
                atoms: atoms.into(),
            },
            image,
        ))
    }

    pub(crate) fn with_roots(
        &self,
        roots: Vec<BvRootOccurrence>,
        control: &CheckControl,
    ) -> Result<BvProblem, StopReason> {
        control.poll()?;
        let mut walk = Walk::new(control);
        let problem = BvProblem {
            epoch: self.epoch,
            boolean: self.boolean,
            nodes: copy_nodes(&self.nodes, &mut walk)?.into(),
            widths: walk.copy(&self.widths)?.into(),
            roots: roots.into(),
            atoms: walk.copy(&self.atoms)?.into(),
        };
        control.poll()?;
        Ok(problem)
    }

    pub(crate) fn with_boolean_constants(
        &self,
        control: &CheckControl,
    ) -> Result<BvProblem, StopReason> {
        control.poll()?;
        let mut walk = Walk::new(control);
        let mut has_true = false;
        let mut has_false = false;
        let mut boolean = None;
        let mut next_index = self.nodes.len();
        for node in self.nodes() {
            walk.visit()?;
            next_index = next_index.max(
                usize::try_from(node.id.index)
                    .expect("source identities fit usize")
                    .checked_add(1)
                    .expect("two constants fit the node identity"),
            );
            if node.width.is_none() {
                boolean = Some(node.sort);
            }
            match node.kind {
                IrKind::Ground(Operator::BoolConst(true)) => has_true = true,
                IrKind::Ground(Operator::BoolConst(false)) => has_false = true,
                _ => {}
            }
        }
        let mut nodes = copy_nodes(&self.nodes, &mut walk)?;
        for (present, value) in [(has_true, true), (has_false, false)] {
            if !present {
                nodes.push(BvSourceNode {
                    id: source_id(self.epoch, next_index)
                        .expect("two constants fit the node identity"),
                    kind: IrKind::Ground(Operator::BoolConst(value)),
                    sort: boolean.unwrap(),
                    width: None,
                    arguments: Box::new([]),
                    constant: None,
                });
                next_index += 1;
            }
        }
        let problem = BvProblem {
            epoch: self.epoch,
            boolean: self.boolean,
            nodes: nodes.into(),
            widths: walk.copy(&self.widths)?.into(),
            roots: walk.copy(&self.roots)?.into(),
            atoms: walk.copy(&self.atoms)?.into(),
        };
        control.poll()?;
        Ok(problem)
    }
}
