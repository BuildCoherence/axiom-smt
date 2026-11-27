use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::model::{FiniteModel, ModelError, ModelValue};
use crate::query::QuerySnapshot;
use crate::term::{Context, Declaration, Operator, Sort, Term, TermError};
use std::collections::BTreeMap;

use super::{AdmittedShape, ArrayRoles, DEFAULT_NODE_BOUND};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArrayRows {
    pub(crate) value: ModelValue,
    pub(crate) rows: Vec<(ModelValue, ModelValue)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArraySortModel {
    pub(crate) sort: Sort,
    pub(crate) default: ModelValue,
    pub(crate) arrays: Vec<ArrayRows>,
    pub(crate) unconstrained: Vec<UnconstrainedArray>,
}

/// An unused declaration without a UF interpretation denotes the sort's constant default array.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct UnconstrainedArray {
    pub(crate) declaration: Declaration,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LiftedModel {
    pub(crate) constants: Vec<(Declaration, ModelValue)>,
    pub(crate) arrays: Vec<ArraySortModel>,
}

pub(crate) struct LiftInput<'a> {
    pub(crate) context: &'a Context,
    pub(crate) roles: &'a [ArrayRoles],
    pub(crate) shape: &'a AdmittedShape,
    pub(crate) original: &'a QuerySnapshot,
    pub(crate) check: &'a QuerySnapshot,
    pub(crate) witnesses: &'a [(Sort, &'a [Term])],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct LiftBudget {
    /// Candidate cells, including cells subsequently dropped as default-valued.
    pub(crate) rows: u64,
}

impl Default for LiftBudget {
    fn default() -> Self {
        Self {
            rows: DEFAULT_NODE_BOUND,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LiftBound {
    Rows,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LiftOperation {
    Lift,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LiftRefusal {
    Roles(Sort),
    InvalidHandle(TermError),
    WrongCapture,
    MissingValue(Term),
    MissingSelect(Declaration),
    MissingElementValue(Sort),
    SelectSignature(Declaration),
    InvalidWitness(Term),
    Model(ModelError),
    Incomplete {
        bound: LiftBound,
        operation: LiftOperation,
    },
    Stopped(StopReason),
}

fn poll(control: &CheckControl) -> Result<(), LiftRefusal> {
    control.poll().map_err(LiftRefusal::Stopped)
}

fn checked_roles(
    input: &LiftInput<'_>,
    control: &CheckControl,
) -> Result<Vec<ArrayRoles>, LiftRefusal> {
    let mut table = BTreeMap::new();
    for &roles in input.roles {
        poll(control)?;
        if table.insert(roles.array.identity_key(), roles).is_some() {
            return Err(LiftRefusal::Roles(roles.array));
        }
    }
    for array in &input.shape.arrays {
        poll(control)?;
        if table.get(&array.roles.array.identity_key()) != Some(&array.roles) {
            return Err(LiftRefusal::Roles(array.roles.array));
        }
        for &term in &array.terms {
            poll(control)?;
            if input
                .context
                .term_sort(term)
                .map_err(LiftRefusal::InvalidHandle)?
                != array.roles.array
            {
                return Err(LiftRefusal::Roles(array.roles.array));
            }
        }
    }
    Ok(table.into_values().collect())
}

fn value(model: &FiniteModel, term: Term) -> Result<ModelValue, LiftRefusal> {
    model.value(term).ok_or(LiftRefusal::MissingValue(term))
}

fn apply(
    model: &FiniteModel,
    declaration: Declaration,
    arguments: &[ModelValue],
    control: &CheckControl,
) -> Result<ModelValue, LiftRefusal> {
    model
        .apply_controlled(declaration, arguments, control)
        .map_err(|error| match error {
            ProducerFailure::Invalid(error) => LiftRefusal::Model(error),
            ProducerFailure::Stopped(reason) => LiftRefusal::Stopped(reason),
        })
}

/// Lifts original constants using only admitted index values and supplied witnesses.
pub(crate) fn lift(
    input: &LiftInput<'_>,
    model: &FiniteModel,
    budget: &LiftBudget,
    control: &CheckControl,
) -> Result<LiftedModel, LiftRefusal> {
    poll(control)?;
    if !model.snapshot().same_capture(input.check) {
        return Err(LiftRefusal::WrongCapture);
    }
    let table = checked_roles(input, control)?;
    let mut indices = FxHashMap::<Sort, FxHashSet<ModelValue>>::default();
    for set in &input.shape.indices {
        poll(control)?;
        let values = indices.entry(set.sort).or_default();
        for &term in &set.terms {
            poll(control)?;
            values.insert(value(model, term)?);
        }
    }
    for &(sort, terms) in input.witnesses {
        poll(control)?;
        for &term in terms {
            poll(control)?;
            let valid = input.check.term(term).is_some_and(|view| {
                view.sort == sort
                    && view.arguments.is_empty()
                    && matches!(view.operator, Operator::Apply(_))
                    && indices.contains_key(&sort)
            });
            if !valid {
                return Err(LiftRefusal::InvalidWitness(term));
            }
            indices.entry(sort).or_default().insert(value(model, term)?);
        }
    }
    let mut constants = Vec::new();
    for (declaration, signature) in input.original.live_declarations() {
        poll(control)?;
        if signature.arguments.is_empty()
            && !table.iter().any(|roles| roles.array == signature.result)
        {
            constants.push((declaration, apply(model, declaration, &[], control)?));
        }
    }
    let mut array_constants = FxHashMap::<Sort, Vec<Declaration>>::default();
    for (declaration, signature) in input.original.live_declarations() {
        poll(control)?;
        if signature.arguments.is_empty()
            && table.iter().any(|roles| roles.array == signature.result)
        {
            array_constants
                .entry(signature.result)
                .or_default()
                .push(declaration);
        }
    }
    let mut arrays = Vec::new();
    let mut cells = 0u64;
    for roles in table {
        poll(control)?;
        let mut reached = FxHashSet::default();
        if let Some(array) = input
            .shape
            .arrays
            .iter()
            .find(|a| a.roles.array == roles.array)
        {
            for &term in &array.terms {
                poll(control)?;
                reached.insert(value(model, term)?);
            }
        }
        let mut select = None;
        for interpretation in model.interpretations() {
            poll(control)?;
            if interpretation.declaration() == roles.select {
                select = Some(interpretation);
                break;
            }
        }
        let default = match select {
            Some(select) => {
                if select.arguments() != [roles.array, roles.index]
                    || select.result() != roles.element
                {
                    return Err(LiftRefusal::SelectSignature(roles.select));
                }
                select.default()
            }
            None if !reached.is_empty() => return Err(LiftRefusal::MissingSelect(roles.select)),
            None => model
                .domain(roles.element)
                .ok()
                .and_then(|domain| domain.first())
                .copied()
                .ok_or(LiftRefusal::MissingElementValue(roles.element))?,
        };
        let mut named = Vec::new();
        if indices.get(&roles.index).is_some_and(|set| !set.is_empty()) {
            for &index in model.domain(roles.index).map_err(LiftRefusal::Model)? {
                poll(control)?;
                if indices
                    .get(&roles.index)
                    .is_some_and(|set| set.contains(&index))
                {
                    named.push(index);
                }
            }
        }
        let mut seen = FxHashSet::default();
        let mut lifted = Vec::new();
        let mut unconstrained = Vec::new();
        for &declaration in array_constants.get(&roles.array).into_iter().flatten() {
            poll(control)?;
            let array_value = match apply(model, declaration, &[], control) {
                Ok(value) => value,
                Err(LiftRefusal::Model(ModelError::UnknownDeclaration(_))) => {
                    unconstrained.push(UnconstrainedArray { declaration });
                    continue;
                }
                Err(error) => return Err(error),
            };
            constants.push((declaration, array_value));
            if !seen.insert(array_value) {
                continue;
            }
            let mut rows = Vec::new();
            for &index in named.iter().filter(|_| reached.contains(&array_value)) {
                poll(control)?;
                cells = match cells.checked_add(1) {
                    Some(total) if total <= budget.rows => total,
                    _ => {
                        return Err(LiftRefusal::Incomplete {
                            bound: LiftBound::Rows,
                            operation: LiftOperation::Lift,
                        });
                    }
                };
                let element = apply(model, roles.select, &[array_value, index], control)?;
                if element != default {
                    rows.push((index, element));
                }
            }
            lifted.push(ArrayRows {
                value: array_value,
                rows,
            });
        }
        arrays.push(ArraySortModel {
            sort: roles.array,
            default,
            arrays: lifted,
            unconstrained,
        });
    }
    constants.sort_by_key(|&(declaration, _)| declaration.identity_key());
    poll(control)?;
    Ok(LiftedModel { constants, arrays })
}

#[cfg(test)]
#[path = "lift_contract_tests.rs"]
mod contract_tests;
#[cfg(test)]
#[path = "lift_self_tests.rs"]
mod self_tests;
#[cfg(test)]
#[path = "lift_tests.rs"]
mod tests;
