use std::collections::{HashMap, HashSet};

use crate::certify::bv_eval::uf::{
    checked_id, ArrayKind, ArrayNode, ArraySort, ArrayValue, UfNode, UfQuery, UfSignature,
};
use crate::certify::bv_eval::{BvKind as Kind, BvNode, BvPayload, BvRoot, BvSort, Word};
use crate::certify::uf_bv::ArrayRole;
use crate::check_control::CheckControl;
use crate::engine::bv_compose::independent_kind;
use crate::engine::ir::{BvKind, IrArena, IrId, IrKind};
use crate::term::{Context, Declaration, Operator, Sort, SortDescriptor};

use super::{Bound, Error};

#[derive(Debug)]
pub(crate) struct Source {
    pub(crate) originals: Vec<IrId>,
    pub(crate) positions: HashMap<IrId, u32>,
    pub(crate) variables: HashSet<IrId>,
    pub(crate) variable_positions: HashSet<usize>,
    pub(crate) functions: Vec<Declaration>,
    pub(crate) query: UfQuery,
    /// The array constants of an accepted model, one per array constant node (None elsewhere).
    pub(crate) arrays: Vec<Option<ArrayValue>>,
}

pub(super) fn scalar_sort(context: &Context, sort: Sort) -> Result<BvSort, Error> {
    match context.sort_descriptor(sort)? {
        SortDescriptor::Boolean => Ok(BvSort::Boolean),
        SortDescriptor::BitVector(width) => Ok(BvSort::BitVec { width: width.get() }),
        _ => Err(Error::UnsupportedSort(sort)),
    }
}

fn count(length: usize) -> Result<u32, Error> {
    checked_id(length).map_err(|_| Error::IdentitySpace)
}

fn push(nodes: &mut Vec<UfNode>, node: UfNode, budget: usize) -> Result<u32, Error> {
    if nodes.len() >= budget {
        return Err(Error::Incomplete(Bound::Nodes(budget)));
    }
    let position = count(nodes.len())?;
    nodes.push(node);
    Ok(position)
}

fn bit_constant(value: u64) -> Result<UfNode, Error> {
    let sort = BvSort::BitVec { width: 1 };
    let word = Word::try_from_u64(1, value).map_err(|_| Error::InvalidModelValue(sort))?;
    Ok(UfNode::Bv(BvNode::constant(1, &word)))
}

/// The array node of an original over arrays, or `None` for a scalar node over scalars; an array
/// `distinct` is outside the route.
fn array_node(
    context: &Context,
    arena: &IrArena,
    roles: &[ArrayRole],
    original: IrId,
    dense: &[u32],
) -> Result<Option<ArrayNode>, Error> {
    let view = arena.view(original)?;
    let role_of = |sort: Sort| roles.iter().copied().find(|role| role.sort == sort);
    let sort_of = |role: ArrayRole| -> Result<ArraySort, Error> {
        Ok(ArraySort {
            index: scalar_sort(context, role.index)?,
            element: scalar_sort(context, role.element)?,
        })
    };
    let first = match view.arguments().next() {
        Some(argument) => role_of(arena.view(argument)?.sort),
        None => None,
    };
    let (kind, role) = match view.kind {
        IrKind::Ground(Operator::Apply(declaration)) => {
            match roles
                .iter()
                .find(|role| role.select == declaration || role.store == declaration)
            {
                Some(role) if role.select == declaration => (ArrayKind::Select, *role),
                Some(role) => (ArrayKind::Store, *role),
                None => match role_of(view.sort) {
                    Some(role) if dense.is_empty() => (ArrayKind::Variable, role),
                    // A function over or into arrays is outside the route.
                    Some(_) => return Err(Error::UnsupportedSort(view.sort)),
                    None => {
                        for argument in view.arguments() {
                            let sort = arena.view(argument)?.sort;
                            if role_of(sort).is_some() {
                                return Err(Error::UnsupportedSort(sort));
                            }
                        }
                        return Ok(None);
                    }
                },
            }
        }
        IrKind::Ground(Operator::Equal) => match first {
            Some(role) => (ArrayKind::Equal, role),
            None => return Ok(None),
        },
        IrKind::Ground(Operator::Ite) => match role_of(view.sort) {
            Some(role) => (ArrayKind::Ite, role),
            None => return Ok(None),
        },
        #[cfg(test)]
        IrKind::Ground(Operator::Distinct)
            if first.is_some()
                && view.arguments().count() == 2
                && super::array::planted(super::array::Plant::DistinctAsEqual) =>
        {
            (
                ArrayKind::Equal,
                first.ok_or(Error::UnsupportedSort(view.sort))?,
            )
        }
        IrKind::Ground(Operator::Distinct) if first.is_some() => {
            return Err(Error::UnsupportedSort(view.sort))
        }
        _ => return Ok(None),
    };
    Ok(Some(ArrayNode {
        kind,
        sort: sort_of(role)?,
        args: dense.to_vec(),
    }))
}

impl Source {
    #[cfg(test)]
    pub(crate) fn new(
        context: &Context,
        arena: &IrArena,
        roots: &[IrId],
        functions: &[Declaration],
        control: &CheckControl,
        node_budget: usize,
    ) -> Result<Self, Error> {
        Self::with_arrays(context, arena, roots, functions, &[], control, node_budget)
    }

    /// [`Self::new`] for a query whose array sorts have these roles.
    pub(crate) fn with_arrays(
        context: &Context,
        arena: &IrArena,
        roots: &[IrId],
        functions: &[Declaration],
        roles: &[ArrayRole],
        control: &CheckControl,
        node_budget: usize,
    ) -> Result<Self, Error> {
        let mut originals = Vec::new();
        let mut seen = HashSet::new();
        let mut discovered = HashSet::new();
        for &root in roots {
            control.poll().map_err(Error::Stopped)?;
            if arena.view(root)?.sort != context.bool_sort() {
                return Err(Error::InvalidOriginal(root));
            }
            if seen.contains(&root) {
                continue;
            }
            discovered.insert(root);
            if discovered.len() > node_budget {
                return Err(Error::Incomplete(Bound::Nodes(node_budget)));
            }
            let mut pending = vec![(root, 0usize)];
            while let Some(&(id, next)) = pending.last() {
                control.poll().map_err(Error::Stopped)?;
                let view = arena.view(id)?;
                if next == view.arguments().len() {
                    pending.pop();
                    seen.insert(id);
                    originals.push(id);
                } else {
                    let child = view
                        .arguments()
                        .nth(next)
                        .ok_or(Error::InvalidOriginal(id))?;
                    pending.last_mut().ok_or(Error::InvalidOriginal(id))?.1 =
                        next.checked_add(1).ok_or(Error::IdentitySpace)?;
                    if !seen.contains(&child) {
                        if !discovered.insert(child) {
                            return Err(Error::InvalidOriginal(child));
                        }
                        if discovered.len() > node_budget {
                            return Err(Error::Incomplete(Bound::Nodes(node_budget)));
                        }
                        pending.push((child, 0));
                    }
                }
            }
        }
        let mut signatures = Vec::new();
        let mut function_positions = HashMap::new();
        for &declaration in functions {
            control.poll().map_err(Error::Stopped)?;
            let index = count(signatures.len())?;
            if function_positions.insert(declaration, index).is_some() {
                return Err(Error::DuplicateFunction(declaration));
            }
            let signature = context.declaration(declaration)?;
            let arguments = signature
                .arguments
                .iter()
                .map(|&sort| {
                    control.poll().map_err(Error::Stopped)?;
                    scalar_sort(context, sort)
                })
                .collect::<Result<_, _>>()?;
            signatures.push(UfSignature {
                name: signature.name.to_owned(),
                arguments,
                result: scalar_sort(context, signature.result)?,
            });
        }
        let mut nodes = Vec::new();
        let mut positions = HashMap::new();
        let mut variables = HashSet::new();
        let mut variable_positions = HashSet::new();
        for &original in &originals {
            control.poll().map_err(Error::Stopped)?;
            let view = arena.view(original)?;
            let arguments: Vec<_> = view.arguments().collect();
            let dense = arguments
                .iter()
                .map(|id| positions.get(id).copied().ok_or(Error::MissingNode(*id)))
                .collect::<Result<Vec<_>, _>>()?;
            if let Some(node) = array_node(context, arena, roles, original, &dense)? {
                let position = push(&mut nodes, UfNode::Array(node), node_budget)?;
                positions.insert(original, position);
                continue;
            }
            let sort = scalar_sort(context, view.sort)?;
            let node = match view.kind {
                IrKind::Ground(Operator::BoolConst(value)) => UfNode::Boolean(value),
                IrKind::Ground(Operator::Apply(declaration)) => {
                    let signature = context.declaration(declaration)?;
                    if signature.result != view.sort || signature.arguments.len() != arguments.len()
                    {
                        return Err(Error::InvalidOriginal(original));
                    }
                    for (&argument, &expected) in arguments.iter().zip(signature.arguments) {
                        if arena.view(argument)?.sort != expected {
                            return Err(Error::InvalidOriginal(original));
                        }
                    }
                    if arguments.is_empty() {
                        variables.insert(original);
                        variable_positions.insert(nodes.len());
                        UfNode::Bv(BvNode::variable(sort))
                    } else {
                        let function = *function_positions
                            .get(&declaration)
                            .ok_or(Error::MissingFunction(declaration))?;
                        UfNode::Apply {
                            function,
                            sort,
                            args: dense,
                        }
                    }
                }
                IrKind::BitVector(BvKind::Constant(_)) => {
                    let BvSort::BitVec { width } = sort else {
                        return Err(Error::InvalidOriginal(original));
                    };
                    let bits = arena.bv_constant_bits(original)?;
                    if usize::try_from(width).ok() != Some(bits.len()) {
                        return Err(Error::InvalidOriginal(original));
                    }
                    let mut integer = rug::Integer::new();
                    for (index, &value) in bits.iter().enumerate() {
                        control.poll().map_err(Error::Stopped)?;
                        integer.set_bit(
                            u32::try_from(index).map_err(|_| Error::IdentitySpace)?,
                            value,
                        );
                    }
                    let word = Word::try_from_int(width, integer)
                        .map_err(|_| Error::InvalidOriginal(original))?;
                    UfNode::Bv(BvNode::constant(width, &word))
                }
                IrKind::BitVector(BvKind::BitSelect(index)) => {
                    if sort != BvSort::Boolean || dense.len() != 1 {
                        return Err(Error::InvalidOriginal(original));
                    }
                    let selected = push(
                        &mut nodes,
                        UfNode::Bv(BvNode::op(
                            Kind::BvSelect,
                            BvSort::BitVec { width: 1 },
                            &dense,
                            BvPayload::SelectIndex(index),
                        )),
                        node_budget,
                    )?;
                    let one = push(&mut nodes, bit_constant(1)?, node_budget)?;
                    UfNode::Bv(BvNode::op(
                        Kind::Equal,
                        BvSort::Boolean,
                        &[selected, one],
                        BvPayload::None,
                    ))
                }
                IrKind::Ground(Operator::Distinct)
                    if arguments.first().is_some_and(|id| {
                        arena
                            .view(*id)
                            .is_ok_and(|view| view.sort == context.bool_sort())
                    }) =>
                {
                    let zero = push(&mut nodes, bit_constant(0)?, node_budget)?;
                    let one = push(&mut nodes, bit_constant(1)?, node_budget)?;
                    let mut converted = Vec::new();
                    for argument in dense {
                        control.poll().map_err(Error::Stopped)?;
                        converted.push(push(
                            &mut nodes,
                            UfNode::Bv(BvNode::op(
                                Kind::Ite,
                                BvSort::BitVec { width: 1 },
                                &[argument, one, zero],
                                BvPayload::None,
                            )),
                            node_budget,
                        )?);
                    }
                    UfNode::Bv(BvNode::op(
                        Kind::Distinct,
                        BvSort::Boolean,
                        &converted,
                        BvPayload::None,
                    ))
                }
                kind => {
                    let (kind, payload) = independent_kind(kind, original)?;
                    UfNode::Bv(BvNode::op(kind, sort, &dense, payload))
                }
            };
            let position = push(&mut nodes, node, node_budget)?;
            positions.insert(original, position);
        }
        let assertions = roots
            .iter()
            .enumerate()
            .map(|(position, id)| {
                Ok(BvRoot::new(
                    *positions.get(id).ok_or(Error::MissingNode(*id))?,
                    count(position)?,
                ))
            })
            .collect::<Result<_, Error>>()?;
        Ok(Self {
            arrays: vec![None; nodes.len()],
            originals,
            positions,
            variables,
            variable_positions,
            functions: functions.to_vec(),
            query: UfQuery {
                nodes,
                assertions,
                assumptions: Vec::new(),
                signatures,
            },
        })
    }
}

#[test]
fn query_nodes_refuse_at_the_declared_capacity() {
    for budget in [0, 1, 2] {
        let mut nodes = Vec::new();
        for index in 0..budget {
            assert_eq!(
                push(&mut nodes, UfNode::Boolean(true), budget).unwrap(),
                u32::try_from(index).unwrap()
            );
        }
        assert!(matches!(
            push(&mut nodes, UfNode::Boolean(false), budget),
            Err(Error::Incomplete(Bound::Nodes(bound))) if bound == budget
        ));
        assert_eq!(nodes.len(), budget);
    }
}
