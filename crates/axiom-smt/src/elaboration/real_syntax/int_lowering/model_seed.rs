use std::collections::HashMap;

use super::original::Originals;
use super::pipe::{judged, validate_candidate, Limits, Outcome};
use super::{Failure, Meter};
use crate::certify::real_eval::{RealEvalValue, RealModel, RealSort};
use crate::elaboration::real_syntax::lowering::pipe::Parsed;
use crate::elaboration::real_syntax::lowering::Bound;

pub(super) mod colouring;
pub(super) mod cyclic;
pub(super) mod dense;
pub(super) mod digits;
pub(super) mod parallel;
pub(super) mod sums;
pub(super) mod tropical;

fn proposal(
    originals: &Originals,
    previous: &RealModel,
    meter: &mut Meter<'_>,
) -> Result<Option<RealModel>, Failure> {
    let mut remembered = HashMap::new();
    for (index, symbol) in previous.symbols.iter().enumerate() {
        meter.take(1)?;
        if symbol.argument_sorts.is_empty() {
            if let Some(value) = previous
                .symbol_values
                .get(index)
                .copied()
                .flatten()
                .and_then(|value| previous.values.get(value as usize))
                .filter(|value| value.sort() == symbol.result_sort)
            {
                remembered.insert((symbol.name.as_str(), symbol.result_sort), value);
            }
        }
    }
    let mut values = Vec::new();
    let mut symbol_values = Vec::new();
    for symbol in &originals.symbols {
        meter.take(1)?;
        if !symbol.argument_sorts.is_empty() {
            return Ok(None);
        }
        let default = match symbol.result_sort {
            RealSort::Int => RealEvalValue::Int(0.into()),
            RealSort::Boolean => RealEvalValue::Boolean(false),
            _ => return Ok(None),
        };
        let value = remembered
            .get(&(symbol.name.as_str(), symbol.result_sort))
            .copied()
            .filter(|value| match value {
                RealEvalValue::Int(integer) => {
                    usize::try_from(integer.significant_bits()).unwrap() <= meter.bits
                }
                _ => true,
            })
            .cloned()
            .unwrap_or(default);
        let index = u32::try_from(values.len())
            .map_err(|_| Failure::Defect("model value capacity".into()))?;
        symbol_values.push(Some(index));
        values.push(value);
    }
    Ok(Some(RealModel {
        symbols: originals.symbols.clone().into(),
        values: values.into(),
        symbol_values: symbol_values.into(),
        interpretations: vec![None; originals.symbols.len()].into(),
        exceptional: Box::new([]),
    }))
}

pub(super) fn try_model(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    previous: &RealModel,
    limits: Limits,
    meter: &mut Meter<'_>,
) -> Result<Option<(RealModel, String)>, Outcome> {
    let mut proposal_meter = Meter {
        control: meter.control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let model = match proposal(originals, previous, &mut proposal_meter) {
        Ok(Some(model)) => model,
        Err(Failure::Stopped(reason)) => return Err(Outcome::Stopped(reason)),
        Ok(None) | Err(_) => return Ok(None),
    };
    let verdict = match validate_candidate(originals, &model, limits, meter.control) {
        Ok(verdict) => verdict,
        Err(Outcome::Stopped(reason)) => return Err(Outcome::Stopped(reason)),
        Err(_) => return Ok(None),
    };
    match judged(binding, parsed, model) {
        Ok(model) => Ok(Some((model, verdict))),
        Err(_) => {
            meter.control.poll().map_err(Outcome::Stopped)?;
            Ok(None)
        }
    }
}

#[cfg(test)]
#[path = "model_seed_tests.rs"]
mod tests;
