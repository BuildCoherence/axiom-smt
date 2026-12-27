//! A list of possible integers for each symbol, with pairwise exclusions.
//! Only proposes an assignment. The model and source checks in try_model
//! decide whether it can be used.
use super::*;
use crate::certify::real_eval::{RealNode, RealNodeKind as Kind};
use crate::check_control::CheckControl;

fn variable(node: &RealNode) -> Option<usize> {
    match node.kind {
        Kind::Variable(index) => Some(index as usize),
        _ => None,
    }
}

fn choice(nodes: &[RealNode], node: &RealNode) -> Option<(usize, usize)> {
    let [a, b] = *node.args else { return None };
    if node.kind != Kind::Equal {
        return None;
    }
    let (a, b) = (&nodes[a as usize], &nodes[b as usize]);
    let (symbol, number) = if a.kind == Kind::IntNumeral {
        (b, a)
    } else {
        (a, b)
    };
    if number.kind != Kind::IntNumeral {
        return None;
    }
    Some((
        variable(symbol)?,
        number.constant.as_ref()?.numerator().to_usize()?,
    ))
}

pub(in super::super) fn propose(
    originals: &Originals,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let count = originals.symbols.len();
    // Bound the palette, the heap of pending updates and cancellation
    // latency inside the shared greedy search.
    if !(2..=1024).contains(&count)
        || originals.roots.len() <= count
        || originals.roots.len() > limits.work.min(1 << 20)
        || originals
            .symbols
            .iter()
            .any(|s| s.result_sort != RealSort::Int || !s.argument_sorts.is_empty())
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut neighbours = vec![Vec::new(); count];
    let mut lists = vec![None; count];
    let mut width = 0;
    let nodes = &originals.nodes;
    for root in &originals.roots {
        let node = &nodes[root.node as usize];
        meter.take(1 + node.args.len()).ok()?;
        if node.kind == Kind::Distinct {
            let [a, b] = *node.args else { return None };
            let (a, b) = (variable(&nodes[a as usize])?, variable(&nodes[b as usize])?);
            if a == b {
                return None;
            }
            neighbours[a].push(b);
            neighbours[b].push(a);
            continue;
        }
        let options = match node.kind {
            Kind::Or => node.args.as_ref(),
            Kind::Equal => std::slice::from_ref(&root.node),
            _ => return None,
        };
        let mut vertex = None;
        let mut list = Vec::new();
        for &id in options {
            let (symbol, colour) = choice(nodes, &nodes[id as usize])?;
            if colour >= 1024 || vertex.replace(symbol).is_some_and(|old| old != symbol) {
                return None;
            }
            width = width.max(colour + 1);
            list.push(colour);
        }
        if lists[vertex?].replace(list).is_some() {
            return None;
        }
    }
    meter.take(width * count).ok()?;
    let mut allowed = Vec::with_capacity(count);
    for list in lists {
        let mut mask = vec![false; width];
        for index in list? {
            mask[index] = true;
        }
        allowed.push(Some(mask));
    }
    let order =
        crate::engine::list_colouring::colour(&neighbours, &allowed, width, control).ok()??;
    let mut values = Vec::with_capacity(count);
    let mut symbol_values = vec![None; count];
    for (symbol, colour) in order {
        symbol_values[symbol] = Some(values.len() as u32);
        values.push(RealEvalValue::Int(colour.into()));
    }
    Some(RealModel {
        symbols: originals.symbols.clone().into(),
        values: values.into(),
        symbol_values: symbol_values.into(),
        interpretations: vec![None; count].into(),
        exceptional: Box::new([]),
    })
}
