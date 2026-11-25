//! Total interpretations chosen from the abstract model, then checked on the original graph.

use std::collections::HashMap;

use rug::Rational;

use super::{refinement, Abstraction, Originals};
use crate::certify::real_eval::{
    RealEvalValue, RealExceptionalInterpretation, RealExceptionalOperator as Operator,
    RealFunctionRow, RealModel, RealNodeKind as K, RealRational,
};

pub(super) fn complete(
    originals: &Originals,
    abstraction: &Abstraction,
    abstract_model: &RealModel,
    model: &mut RealModel,
    bits: usize,
) {
    if !originals
        .nodes
        .iter()
        .any(|node| matches!(node.kind, K::Div | K::IntDiv | K::IntMod))
    {
        return;
    }
    let assigned: HashMap<_, _> = abstract_model
        .symbols
        .iter()
        .zip(&abstract_model.symbol_values)
        .filter_map(|(symbol, value)| {
            Some((
                symbol.name.as_str(),
                abstract_model.values.get((*value)? as usize)?,
            ))
        })
        .collect();
    let hints = refinement::values(
        &originals.nodes,
        &abstraction.names,
        &abstraction.fresh,
        &assigned,
        &model.values,
        bits,
    );
    // An inactive ite branch supplies no preference for an unspecified value.
    let mut active = vec![false; originals.nodes.len()];
    let mut pending: Vec<_> = originals
        .roots
        .iter()
        .map(|root| root.node as usize)
        .collect();
    while let Some(id) = pending.pop() {
        if active[id] {
            continue;
        }
        active[id] = true;
        let node = &originals.nodes[id];
        if node.kind == K::Itte {
            pending.push(node.args[0] as usize);
            match hints[node.args[0] as usize] {
                Some(refinement::Value::Truth(value)) => {
                    pending.push(node.args[if value { 1 } else { 2 }] as usize)
                }
                _ => pending.extend(node.args[1..].iter().map(|&child| child as usize)),
            }
        } else {
            pending.extend(node.args.iter().map(|&child| child as usize));
        }
    }
    let mut tables: Vec<(Operator, Vec<(Rational, Rational)>)> = Vec::new();
    let mut zero = |id: usize, kind: K, numerator: &Rational| {
        let operator = match kind {
            K::Div => Operator::Division,
            K::IntDiv => Operator::IntegerDivision,
            K::IntMod => Operator::IntegerModulus,
            _ => return None,
        };
        let index = tables
            .iter()
            .position(|(key, _)| *key == operator)
            .unwrap_or_else(|| {
                tables.push((operator, Vec::new()));
                tables.len() - 1
            });
        let rows = &mut tables[index].1;
        if let Some((_, value)) = rows.iter().find(|(key, _)| key == numerator) {
            return Some(value.clone());
        }
        let value = if active[id] {
            assigned
                .get(abstraction.names[id].as_str())
                .and_then(|value| match value {
                    RealEvalValue::Int(value) => Some(Rational::from(value.clone())),
                    RealEvalValue::Real(value) => Some(Rational::from((
                        value.numerator().clone(),
                        value.denominator().clone(),
                    ))),
                    _ => None,
                })
        } else {
            None
        };
        // Default values totalize unused cases without constraining the search.
        let value = value.unwrap_or_default();
        if active[id] {
            rows.push((numerator.clone(), value.clone()));
        }
        Some(value)
    };
    refinement::values_with_zero(
        &originals.nodes,
        &abstraction.names,
        &vec![false; originals.nodes.len()],
        &assigned,
        &model.values,
        bits,
        &mut zero,
    );
    let mut values = model.values.to_vec();
    let mut interpretations = Vec::new();
    for (operator, rows) in tables {
        let mut add = |value: Rational| {
            let index = values.len() as u32;
            values.push(if operator == Operator::Division {
                RealEvalValue::Real(RealRational::from_parts(
                    value.numer().clone(),
                    value.denom().clone(),
                ))
            } else {
                RealEvalValue::Int(value.numer().clone())
            });
            index
        };
        let rows = rows
            .into_iter()
            .map(|(key, value)| RealFunctionRow {
                arguments: vec![add(key)].into(),
                result: add(value),
            })
            .collect();
        interpretations.push(RealExceptionalInterpretation {
            operator,
            rows,
            default: add(Rational::new()),
        });
    }
    model.values = values.into();
    model.exceptional = interpretations.into();
}
