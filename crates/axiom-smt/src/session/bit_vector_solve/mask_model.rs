//! One-hot proposals for conjunctions of disjoint masks and nonzero projections.
//! Colour exhaustion only declines this model; the original evaluator authorizes SAT.

use super::*;
use crate::check_control::{ResourceKind, StopReason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{BvProblem, BvSourceNode, IrId};

#[cfg(test)]
#[path = "mask_model_tests.rs"]
mod tests;

struct Variable {
    width: u32,
    required: bool,
    lower: u32,
    upper: u32,
}

struct Shape {
    variables: Vec<Variable>,
    indices: FxHashMap<IrId, usize>,
    edges: Vec<(usize, usize)>,
}

fn memory(control: &CheckControl) -> StopReason {
    control.exhaust(ResourceKind::Memory).unwrap_err()
}

fn reserve<T>(
    items: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), StopReason> {
    items.try_reserve(additional).map_err(|_| memory(control))
}

fn filled<T: Clone>(count: usize, value: T, control: &CheckControl) -> Result<Vec<T>, StopReason> {
    let mut result = Vec::new();
    reserve(&mut result, count, control)?;
    result.resize(count, value);
    Ok(result)
}

fn other_than_zero<'a>(
    node: &BvSourceNode,
    nodes: &FxHashMap<IrId, &'a BvSourceNode>,
) -> Option<&'a BvSourceNode> {
    let [left, right] = node.arguments.as_ref() else {
        return None;
    };
    let left = *nodes.get(left)?;
    let right = *nodes.get(right)?;
    let zero = |node: &BvSourceNode| {
        matches!(node.kind, IrKind::BitVector(BvKind::Constant(_)))
            && node
                .constant
                .as_ref()
                .is_some_and(|bits| bits.iter().all(|bit| !bit))
    };
    if zero(left) {
        Some(right)
    } else if zero(right) {
        Some(left)
    } else {
        None
    }
}

fn projection(
    node: &BvSourceNode,
    nodes: &FxHashMap<IrId, &BvSourceNode>,
    shape: &Shape,
) -> Option<(usize, u32, u32)> {
    if let Some(&index) = shape.indices.get(&node.id) {
        return Some((index, 0, shape.variables[index].width - 1));
    }
    let IrKind::BitVector(BvKind::Extract(upper, lower)) = node.kind else {
        return None;
    };
    let [argument] = node.arguments.as_ref() else {
        return None;
    };
    let source = nodes.get(argument)?;
    let &index = shape.indices.get(&source.id)?;
    (lower <= upper && upper < shape.variables[index].width).then_some((index, lower, upper))
}

fn recognize(problem: &BvProblem, control: &CheckControl) -> Result<Option<Shape>, StopReason> {
    let count = problem.nodes().len();
    let mut nodes = FxHashMap::default();
    nodes.try_reserve(count).map_err(|_| memory(control))?;
    let mut shape = Shape {
        variables: Vec::new(),
        indices: FxHashMap::default(),
        edges: Vec::new(),
    };
    shape
        .indices
        .try_reserve(count)
        .map_err(|_| memory(control))?;
    for node in problem.nodes() {
        control.poll()?;
        nodes.insert(node.id, node);
        if let (IrKind::Ground(Operator::Apply(_)), Some(width)) = (node.kind, node.width) {
            if !node.arguments.is_empty() {
                return Ok(None);
            }
            reserve(&mut shape.variables, 1, control)?;
            shape.indices.insert(node.id, shape.variables.len());
            shape.variables.push(Variable {
                width: width.get(),
                required: false,
                lower: 0,
                upper: width.get() - 1,
            });
        }
    }
    let mut pending = Vec::new();
    reserve(&mut pending, problem.roots().len(), control)?;
    pending.extend(problem.roots().iter().map(|root| root.node));
    let mut seen = FxHashSet::default();
    seen.try_reserve(count).map_err(|_| memory(control))?;
    while let Some(id) = pending.pop() {
        control.poll()?;
        if !seen.insert(id) {
            continue;
        }
        let Some(&node) = nodes.get(&id) else {
            return Ok(None);
        };
        match node.kind {
            IrKind::Ground(Operator::BoolConst(true)) => continue,
            IrKind::Ground(Operator::And) => {
                reserve(&mut pending, node.arguments.len(), control)?;
                pending.extend(node.arguments.iter().copied());
                continue;
            }
            _ => {}
        }
        let nonzero = match node.kind {
            IrKind::Ground(Operator::Distinct) if node.arguments.len() == 2 => Some(node),
            IrKind::Ground(Operator::Not) => {
                let [argument] = node.arguments.as_ref() else {
                    return Ok(None);
                };
                match nodes.get(argument).copied() {
                    Some(inner) if inner.kind == IrKind::Ground(Operator::Equal) => Some(inner),
                    _ => return Ok(None),
                }
            }
            _ => None,
        };
        if let Some(nonzero) = nonzero {
            let Some(term) = other_than_zero(nonzero, &nodes) else {
                return Ok(None);
            };
            let Some((index, lower, upper)) = projection(term, &nodes, &shape) else {
                return Ok(None);
            };
            let variable = &mut shape.variables[index];
            variable.required = true;
            variable.lower = variable.lower.max(lower);
            variable.upper = variable.upper.min(upper);
            if variable.lower > variable.upper {
                return Ok(None);
            }
            continue;
        }
        if node.kind != IrKind::Ground(Operator::Equal) {
            return Ok(None);
        }
        let Some(term) = other_than_zero(node, &nodes) else {
            return Ok(None);
        };
        if term.kind != IrKind::BitVector(BvKind::And) {
            return Ok(None);
        }
        let [left, right] = term.arguments.as_ref() else {
            return Ok(None);
        };
        let (Some(&left), Some(&right)) = (shape.indices.get(left), shape.indices.get(right))
        else {
            return Ok(None);
        };
        if shape.variables[left].width != shape.variables[right].width {
            return Ok(None);
        }
        reserve(&mut shape.edges, 1, control)?;
        shape.edges.push((left, right));
    }
    if shape.edges.is_empty() {
        return Ok(None);
    }
    Ok(Some(shape))
}

fn assign(shape: &Shape, control: &CheckControl) -> Result<Option<Vec<Option<usize>>>, StopReason> {
    let mut colours = filled(shape.variables.len(), None, control)?;
    let mut widths = Vec::new();
    reserve(&mut widths, shape.variables.len(), control)?;
    for variable in &shape.variables {
        control.poll()?;
        if variable.required {
            widths.push(variable.width)
        }
    }
    widths.sort_unstable();
    widths.dedup();
    for width in widths {
        control.poll()?;
        let mut vertices = Vec::new();
        reserve(&mut vertices, shape.variables.len(), control)?;
        let mut local = filled(shape.variables.len(), None, control)?;
        for (index, variable) in shape.variables.iter().enumerate() {
            control.poll()?;
            if variable.required && variable.width == width {
                local[index] = Some(vertices.len());
                vertices.push(index);
            }
        }
        let mut neighbours = filled(vertices.len(), Vec::new(), control)?;
        for &(left, right) in &shape.edges {
            control.poll()?;
            let (Some(left), Some(right)) = (local[left], local[right]) else {
                continue;
            };
            if left == right {
                return Ok(None);
            }
            reserve(&mut neighbours[left], 1, control)?;
            neighbours[left].push(right);
            reserve(&mut neighbours[right], 1, control)?;
            neighbours[right].push(left);
        }
        let mut allowed = Vec::new();
        reserve(&mut allowed, vertices.len(), control)?;
        for &index in &vertices {
            control.poll()?;
            let variable = &shape.variables[index];
            let mut list = filled(width as usize, false, control)?;
            list[variable.lower as usize..=variable.upper as usize].fill(true);
            allowed.push(Some(list));
        }
        for edges in &mut neighbours {
            control.poll()?;
            edges.sort_unstable();
            edges.dedup();
        }
        let Some(order) =
            crate::engine::list_colouring::colour(&neighbours, &allowed, width as usize, control)?
        else {
            return Ok(None);
        };
        control.poll()?;
        for (vertex, colour) in order {
            colours[vertices[vertex]] = Some(colour)
        }
    }
    Ok(Some(colours))
}

pub(super) fn propose(
    snapshot: &QuerySnapshot,
    lowered: &bv_query::LoweredQuery,
    control: &CheckControl,
) -> Result<Option<Candidate>, ProducerFailure<FinalizeError>> {
    let Some(shape) = recognize(&lowered.problem, control).map_err(ProducerFailure::Stopped)?
    else {
        return Ok(None);
    };
    let Some(colours) = assign(&shape, control).map_err(ProducerFailure::Stopped)? else {
        return Ok(None);
    };
    let mut nodes = Vec::new();
    reserve(&mut nodes, lowered.problem.nodes().len(), control)
        .map_err(ProducerFailure::Stopped)?;
    for node in lowered.problem.nodes() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let width = node.width.map(|width| width.get());
        let mut bits = filled(width.unwrap_or(1) as usize, false, control)
            .map_err(ProducerFailure::Stopped)?;
        if let Some(&index) = shape.indices.get(&node.id) {
            if let Some(colour) = colours[index] {
                bits[colour] = true
            }
        }
        // As with zero_candidate, only variable values are proposed. The original evaluator
        // rebuilds every operation and root independently instead of trusting these placeholders.
        nodes.push(DecodedNode {
            source: node.id,
            width,
            bits,
        });
    }
    let candidate = Candidate { nodes };
    match certify_bit_vector(snapshot.clone(), &candidate, &lowered.terms, control) {
        Ok(_) => Ok(Some(candidate)),
        Err(ProducerFailure::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        Err(ProducerFailure::Invalid(
            BitVectorModelError::Veto(_) | BitVectorModelError::Incomplete,
        )) => Ok(None),
        Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
            Err(FinalizeError::Model(error).into())
        }
    }
}
