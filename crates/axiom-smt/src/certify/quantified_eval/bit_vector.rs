use std::collections::HashMap;

use crate::certify::bv_eval::uf::{arrays_equal, ArraySort, ArrayValue, UfInterpretation};
use crate::certify::bv_eval::{self, BvKind, BvNode, BvPayload, BvProblem, BvSort, Value, Word};
use crate::check_control::{CheckControl, StopReason};
use crate::query::quantified::OriginalLookupError;
use crate::query::QuerySnapshot;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
use crate::term::{Declaration, Operator, Sort};

mod symbolic;
pub(crate) use symbolic::propose_universal;
pub(crate) use symbolic::validate as validate_symbolically;
pub(crate) use symbolic::validate_projections;

/// Validates constant witnesses for closed quantified formulas.
pub(crate) fn validate_closed_points(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Option<Evaluation>, Failure> {
    symbolic::try_closed_points(snapshot, &Interpretation::default(), control, node_budget)
}

/// The deepest term the bit-vector certifiers walk.
pub(crate) const MAX_DEPTH: usize = 512;
pub(crate) const MAX_ASSIGNMENTS: usize = 4096;

#[derive(Debug)]
pub(crate) enum Failure {
    Originals(OriginalLookupError),
    Stopped(StopReason),
    Invalid,
    Unsupported,
    Budget,
    Undetermined,
}

#[derive(Debug)]
pub(crate) struct Evaluation {
    pub(crate) roots: Vec<bool>,
    pub(crate) assignments: usize,
}

pub(crate) fn sort(snapshot: &QuerySnapshot, sort: Sort) -> Result<BvSort, Failure> {
    if sort == snapshot.bool_sort() {
        Ok(BvSort::Boolean)
    } else {
        let width = snapshot
            .bit_vector_width(sort)
            .ok_or(Failure::Unsupported)?;
        if width > crate::engine::bv_query::MAX_BV_WIDTH {
            return Err(Failure::Unsupported);
        }
        Ok(BvSort::BitVec { width })
    }
}

fn value_sort(value: &Value) -> BvSort {
    match value {
        Value::Bool(_) => BvSort::Boolean,
        Value::Word(word) => BvSort::BitVec {
            width: word.width(),
        },
    }
}

fn checked_value(value: &Value, expected: BvSort) -> Result<(), Failure> {
    if value_sort(value) != expected {
        return Err(Failure::Invalid);
    }
    if let Value::Word(word) = value {
        let canonical = match word {
            Word::Narrow { width, bits } => Word::try_from_u64(*width, *bits),
            Word::Wide { width, value } => Word::try_from_int(*width, value.clone()),
        };
        if canonical.ok().as_ref() != Some(word) {
            return Err(Failure::Invalid);
        }
    }
    Ok(())
}

pub(crate) fn operation(
    snapshot: &QuerySnapshot,
    operator: Operator,
    result: Sort,
    arguments: &[Value],
    control: &CheckControl,
    budget: usize,
) -> Result<Value, Failure> {
    let result = sort(snapshot, result)?;
    if operator == Operator::Distinct
        && result == BvSort::Boolean
        && arguments
            .iter()
            .all(|value| matches!(value, Value::Bool(_)))
    {
        if arguments.len() < 2 {
            return Err(Failure::Invalid);
        }
        return Ok(Value::Bool(
            arguments
                .iter()
                .enumerate()
                .all(|(index, value)| !arguments[..index].contains(value)),
        ));
    }
    let mut nodes: Vec<_> = arguments
        .iter()
        .map(|value| BvNode::variable(value_sort(value)))
        .collect();
    let mut values: Vec<_> = arguments.iter().cloned().map(Some).collect();
    let indices: Vec<_> = (0..arguments.len()).map(|index| index as u32).collect();
    let node = match operator {
        Operator::BitVector(operation) => {
            let descriptor = snapshot
                .bit_vector_descriptor(operation)
                .ok_or(Failure::Invalid)?;
            if sort(snapshot, descriptor.result)? != result
                || descriptor.arguments.len() != arguments.len()
                || descriptor
                    .arguments
                    .iter()
                    .zip(arguments)
                    .any(|(&declared, value)| {
                        sort(snapshot, declared).ok() != Some(value_sort(value))
                    })
            {
                return Err(Failure::Invalid);
            }
            bv_eval::descriptor_node(descriptor, result, &indices).map_err(|_| Failure::Invalid)?
        }
        Operator::BoolConst(value) if arguments.is_empty() && result == BvSort::Boolean => {
            values.push(Some(Value::Bool(value)));
            BvNode::variable(result)
        }
        Operator::Apply(_) | Operator::BoolConst(_) => return Err(Failure::Invalid),
        operator => {
            let kind = match operator {
                Operator::Equal => BvKind::Equal,
                Operator::Distinct => BvKind::Distinct,
                Operator::Not => BvKind::Not,
                Operator::And => BvKind::And,
                Operator::Or => BvKind::Or,
                Operator::Implies => BvKind::Implies,
                Operator::Xor => BvKind::Xor,
                Operator::Ite => BvKind::Ite,
                Operator::Apply(_) | Operator::BoolConst(_) | Operator::BitVector(_) => {
                    unreachable!()
                }
            };
            BvNode::op(kind, result, &indices, BvPayload::None)
        }
    };
    nodes.push(node);
    if values.len() < nodes.len() {
        values.push(None);
    }
    let problem = BvProblem::new(nodes, values, Vec::new(), Vec::new());
    bv_eval::evaluate_values(&problem, control, budget)
        .map_err(|outcome| match outcome {
            bv_eval::BvEvalResult::Stopped(reason) => Failure::Stopped(reason),
            bv_eval::BvEvalResult::Incomplete { .. } => Failure::Budget,
            _ => Failure::Invalid,
        })?
        .pop()
        .ok_or(Failure::Invalid)
}

#[derive(Clone, Default)]
pub(crate) struct Interpretation {
    pub(crate) constants: HashMap<Declaration, Value>,
    pub(crate) arrays: HashMap<Declaration, ArrayValue>,
    pub(crate) functions: HashMap<Declaration, UfInterpretation>,
}

#[derive(Clone)]
enum EvaluatedValue {
    Scalar(Value),
    Array(Sort, ArrayValue),
}

impl EvaluatedValue {
    fn scalar(self) -> Result<Value, Failure> {
        match self {
            Self::Scalar(value) => Ok(value),
            Self::Array(_, _) => Err(Failure::Invalid),
        }
    }
}

fn array_sort(snapshot: &QuerySnapshot, sort_id: Sort) -> Result<Option<ArraySort>, Failure> {
    snapshot
        .captured_arrays()
        .iter()
        .find(|array| array.roles.array == sort_id)
        .map(|array| {
            let signature = snapshot
                .declaration(array.roles.select)
                .ok_or(Failure::Invalid)?;
            let &[_, index] = signature.arguments.as_slice() else {
                return Err(Failure::Invalid);
            };
            Ok(ArraySort {
                index: sort(snapshot, index)?,
                element: sort(snapshot, signature.result)?,
            })
        })
        .transpose()
}

fn checked_interpretation(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
) -> Result<(), Failure> {
    for (declaration, signature) in snapshot.live_declarations() {
        if snapshot
            .captured_arrays()
            .iter()
            .any(|array| array.roles.select == declaration || array.roles.store == declaration)
        {
            continue;
        }
        if let Some(array_sort) = array_sort(snapshot, signature.result)? {
            if !signature.arguments.is_empty() {
                return Err(Failure::Unsupported);
            }
            let value = interpretation
                .arrays
                .get(&declaration)
                .ok_or(Failure::Invalid)?;
            checked_value(&value.default, array_sort.element)?;
            if value.rows.iter().any(|(index, element)| {
                checked_value(index, array_sort.index).is_err()
                    || checked_value(element, array_sort.element).is_err()
            }) {
                return Err(Failure::Invalid);
            }
        } else {
            let result = sort(snapshot, signature.result)?;
            let arguments = signature
                .arguments
                .iter()
                .map(|&argument| sort(snapshot, argument))
                .collect::<Result<Vec<_>, _>>()?;
            if arguments.is_empty() {
                let value = interpretation
                    .constants
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                checked_value(value, result)?;
            } else {
                let value = interpretation
                    .functions
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                checked_value(&value.default, result)?;
                let mut rows = HashMap::new();
                for row in &value.rows {
                    if row.arguments.len() != arguments.len()
                        || row
                            .arguments
                            .iter()
                            .zip(&arguments)
                            .any(|(value, &sort)| checked_value(value, sort).is_err())
                        || checked_value(&row.result, result).is_err()
                    {
                        return Err(Failure::Invalid);
                    }
                    if rows
                        .insert(&row.arguments, &row.result)
                        .is_some_and(|previous| previous != &row.result)
                    {
                        return Err(Failure::Invalid);
                    }
                }
            }
        }
    }
    Ok(())
}

struct Evaluator<'a> {
    snapshot: &'a QuerySnapshot,
    interpretation: &'a Interpretation,
    control: &'a CheckControl,
    environment: Vec<Option<Value>>,
    assignments: usize,
    nodes: usize,
    budget: usize,
    witnesses: &'a [Vec<Value>],
}

impl Evaluator<'_> {
    fn formula(
        &mut self,
        root: OriginalFormulaRef,
        depth: usize,
    ) -> Result<EvaluatedValue, Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        if depth > MAX_DEPTH || self.nodes >= self.budget {
            return Err(Failure::Budget);
        }
        self.nodes += 1;
        let (kind, result, children, binders) = match root {
            OriginalFormulaRef::Ground(term) => {
                let node = self.snapshot.term(term).ok_or(Failure::Invalid)?;
                (
                    OriginalKind::Ground(node.operator),
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Ground)
                        .collect::<Vec<_>>(),
                    Vec::new(),
                )
            }
            OriginalFormulaRef::Syntax(id) => {
                let view = self.snapshot.original_view().map_err(Failure::Originals)?;
                let node = view.node(id).map_err(Failure::Originals)?;
                (
                    node.kind,
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax)
                        .collect(),
                    node.binders.to_vec(),
                )
            }
        };
        match kind {
            OriginalKind::Bound(index) => {
                let position = self
                    .environment
                    .len()
                    .checked_sub(index as usize + 1)
                    .ok_or(Failure::Invalid)?;
                let value = self.environment[position]
                    .clone()
                    .ok_or(Failure::Undetermined)?;
                if sort(self.snapshot, result)? != value_sort(&value) {
                    return Err(Failure::Invalid);
                }
                Ok(EvaluatedValue::Scalar(value))
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                let &[body] = children.as_slice() else {
                    return Err(Failure::Invalid);
                };
                self.quantifier(kind == OriginalKind::Forall, &binders, body, depth + 1)
                    .map(EvaluatedValue::Scalar)
            }
            OriginalKind::Ground(operator) => {
                if let Some(value) = self.selective(operator, result, &children, depth + 1)? {
                    return Ok(value);
                }
                let arguments = children
                    .into_iter()
                    .map(|child| self.formula(child, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                self.operation(operator, result, arguments)
            }
        }
    }

    fn selective(
        &mut self,
        operator: Operator,
        result: Sort,
        children: &[OriginalFormulaRef],
        depth: usize,
    ) -> Result<Option<EvaluatedValue>, Failure> {
        match operator {
            Operator::And | Operator::Or | Operator::Implies => {
                if result != self.snapshot.bool_sort()
                    || (operator == Operator::Implies && children.len() != 2)
                {
                    return Err(Failure::Invalid);
                }
                let decisive = operator != Operator::And;
                let mut undetermined = false;
                for (index, &child) in children.iter().enumerate() {
                    match self.formula(child, depth).and_then(EvaluatedValue::scalar) {
                        Ok(Value::Bool(mut value)) => {
                            if operator == Operator::Implies && index == 0 {
                                value = !value;
                            }
                            if value == decisive {
                                return Ok(Some(EvaluatedValue::Scalar(Value::Bool(value))));
                            }
                        }
                        Ok(_) => return Err(Failure::Invalid),
                        Err(Failure::Undetermined) => undetermined = true,
                        Err(error) => return Err(error),
                    }
                }
                if undetermined {
                    return Err(Failure::Undetermined);
                }
                Ok(Some(EvaluatedValue::Scalar(Value::Bool(!decisive))))
            }
            Operator::Ite => {
                let &[condition, yes, no] = children else {
                    return Err(Failure::Invalid);
                };
                let Value::Bool(condition) = self.formula(condition, depth)?.scalar()? else {
                    return Err(Failure::Invalid);
                };
                self.formula(if condition { yes } else { no }, depth)
                    .map(Some)
            }
            Operator::BitVector(operation) => {
                use crate::term::BitVectorOperator as O;
                let descriptor = self
                    .snapshot
                    .bit_vector_descriptor(operation)
                    .ok_or(Failure::Invalid)?;
                let Some(kind @ (O::Multiply | O::AndBits | O::OrBits)) = descriptor.operator
                else {
                    return Ok(None);
                };
                if descriptor.result != result
                    || descriptor.arguments.len() != children.len()
                    || descriptor.arguments.iter().any(|&sort| sort != result)
                {
                    return Err(Failure::Invalid);
                }
                self.snapshot
                    .bit_vector_width(result)
                    .ok_or(Failure::Invalid)?;
                let mut arguments = Vec::new();
                let mut undetermined = false;
                for &child in children {
                    match self.formula(child, depth).and_then(EvaluatedValue::scalar) {
                        Ok(value @ Value::Word(_)) => {
                            let Value::Word(word) = &value else {
                                unreachable!()
                            };
                            let absorbing = match word {
                                Word::Narrow { bits, width } if kind == O::OrBits => {
                                    bits.count_ones() == *width
                                }
                                Word::Wide { value, width } if kind == O::OrBits => {
                                    value.count_ones() == Some(*width)
                                }
                                Word::Narrow { bits, .. } => *bits == 0,
                                Word::Wide { value, .. } => *value == 0,
                            };
                            if absorbing {
                                return Ok(Some(EvaluatedValue::Scalar(value)));
                            }
                            arguments.push(EvaluatedValue::Scalar(value));
                        }
                        Ok(_) => return Err(Failure::Invalid),
                        Err(Failure::Undetermined) => undetermined = true,
                        Err(error) => return Err(error),
                    }
                }
                if undetermined {
                    return Err(Failure::Undetermined);
                }
                self.operation(operator, result, arguments).map(Some)
            }
            _ => Ok(None),
        }
    }

    fn operation(
        &self,
        operator: Operator,
        result: Sort,
        arguments: Vec<EvaluatedValue>,
    ) -> Result<EvaluatedValue, Failure> {
        if let Operator::Apply(declaration) = operator {
            let signature = self
                .snapshot
                .declaration(declaration)
                .ok_or(Failure::Invalid)?;
            if signature.result != result || signature.arguments.len() != arguments.len() {
                return Err(Failure::Invalid);
            }
            for (argument, &expected) in arguments.iter().zip(&signature.arguments) {
                let valid = match argument {
                    EvaluatedValue::Scalar(value) => {
                        sort(self.snapshot, expected).ok() == Some(value_sort(value))
                    }
                    EvaluatedValue::Array(actual, _) => {
                        *actual == expected && array_sort(self.snapshot, expected)?.is_some()
                    }
                };
                if !valid {
                    return Err(Failure::Invalid);
                }
            }
            for captured in self.snapshot.captured_arrays() {
                if captured.roles.select == declaration {
                    let [EvaluatedValue::Array(_, array), EvaluatedValue::Scalar(index)] =
                        arguments.as_slice()
                    else {
                        return Err(Failure::Invalid);
                    };
                    return Ok(EvaluatedValue::Scalar(
                        array.rows.get(index).unwrap_or(&array.default).clone(),
                    ));
                }
                if captured.roles.store == declaration {
                    let [EvaluatedValue::Array(array_sort, array), EvaluatedValue::Scalar(index), EvaluatedValue::Scalar(element)] =
                        arguments.as_slice()
                    else {
                        return Err(Failure::Invalid);
                    };
                    let mut array = array.clone();
                    array.rows.insert(index.clone(), element.clone());
                    return Ok(EvaluatedValue::Array(*array_sort, array));
                }
            }
            if array_sort(self.snapshot, result)?.is_some() {
                if !arguments.is_empty() {
                    return Err(Failure::Unsupported);
                }
                let array = self
                    .interpretation
                    .arrays
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                return Ok(EvaluatedValue::Array(result, array.clone()));
            }
            let arguments = arguments
                .into_iter()
                .map(EvaluatedValue::scalar)
                .collect::<Result<Vec<_>, _>>()?;
            let value = if arguments.is_empty() {
                self.interpretation
                    .constants
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?
                    .clone()
            } else {
                let function = self
                    .interpretation
                    .functions
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                function
                    .rows
                    .iter()
                    .find(|row| row.arguments == arguments)
                    .map(|row| &row.result)
                    .unwrap_or(&function.default)
                    .clone()
            };
            if sort(self.snapshot, result)? != value_sort(&value) {
                return Err(Failure::Invalid);
            }
            return Ok(EvaluatedValue::Scalar(value));
        }
        if arguments
            .iter()
            .any(|value| matches!(value, EvaluatedValue::Array(_, _)))
        {
            let equal = |left: &EvaluatedValue, right: &EvaluatedValue| -> Result<bool, Failure> {
                let (
                    EvaluatedValue::Array(left_sort, left),
                    EvaluatedValue::Array(right_sort, right),
                ) = (left, right)
                else {
                    return Err(Failure::Invalid);
                };
                if left_sort != right_sort {
                    return Err(Failure::Invalid);
                }
                let descriptor =
                    array_sort(self.snapshot, *left_sort)?.ok_or(Failure::Unsupported)?;
                Ok(arrays_equal(left, right, descriptor.index))
            };
            return match (operator, arguments.as_slice()) {
                (Operator::Equal, [left, right]) if result == self.snapshot.bool_sort() => {
                    Ok(EvaluatedValue::Scalar(Value::Bool(equal(left, right)?)))
                }
                (Operator::Distinct, values)
                    if values.len() >= 2 && result == self.snapshot.bool_sort() =>
                {
                    let mut distinct = true;
                    for (index, value) in values.iter().enumerate() {
                        for previous in &values[..index] {
                            distinct &= !equal(value, previous)?;
                        }
                    }
                    Ok(EvaluatedValue::Scalar(Value::Bool(distinct)))
                }
                (
                    Operator::Ite,
                    [EvaluatedValue::Scalar(Value::Bool(condition)), left @ EvaluatedValue::Array(left_sort, _), right @ EvaluatedValue::Array(right_sort, _)],
                ) if left_sort == right_sort && *left_sort == result => Ok(if *condition {
                    left.clone()
                } else {
                    right.clone()
                }),
                _ => Err(Failure::Unsupported),
            };
        }
        let arguments = arguments
            .into_iter()
            .map(EvaluatedValue::scalar)
            .collect::<Result<Vec<_>, _>>()?;
        operation(
            self.snapshot,
            operator,
            result,
            &arguments,
            self.control,
            self.budget - self.nodes,
        )
        .map(EvaluatedValue::Scalar)
    }

    fn quantifier(
        &mut self,
        universal: bool,
        binders: &[Sort],
        body: OriginalFormulaRef,
        depth: usize,
    ) -> Result<Value, Failure> {
        if binders.is_empty() {
            return Err(Failure::Invalid);
        }
        let widths = binders
            .iter()
            .map(|&binder| match sort(self.snapshot, binder)? {
                BvSort::Boolean => Ok(1),
                BvSort::BitVec { width } => Ok(width),
            })
            .collect::<Result<Vec<u32>, Failure>>()?;
        let cardinality = widths
            .iter()
            .try_fold(0u32, |sum, &width| sum.checked_add(width))
            .and_then(|bits| 1usize.checked_shl(bits))
            .filter(|&count| count <= MAX_ASSIGNMENTS);
        for tuple in self.witnesses {
            if tuple.len() != binders.len()
                || tuple.iter().zip(binders).any(|(value, &binder)| {
                    sort(self.snapshot, binder)
                        .and_then(|expected| checked_value(value, expected))
                        .is_err()
                })
            {
                continue;
            }
            if self.assignments >= MAX_ASSIGNMENTS {
                return Err(Failure::Budget);
            }
            self.assignments += 1;
            let start = self.environment.len();
            self.environment.extend(tuple.iter().cloned().map(Some));
            let answer = self.formula(body, depth);
            self.environment.truncate(start);
            let answer = match answer {
                Ok(answer) => answer,
                Err(Failure::Undetermined) => continue,
                Err(error) => return Err(error),
            };
            let Value::Bool(answer) = answer.scalar()? else {
                return Err(Failure::Invalid);
            };
            if answer != universal {
                return Ok(Value::Bool(answer));
            }
        }
        if cardinality.is_none() {
            let start = self.environment.len();
            self.environment.resize(start + binders.len(), None);
            let answer = self.formula(body, depth);
            self.environment.truncate(start);
            match answer.and_then(EvaluatedValue::scalar) {
                Ok(value @ Value::Bool(_)) => return Ok(value),
                Ok(_) => return Err(Failure::Invalid),
                Err(Failure::Undetermined) => {}
                Err(error) => return Err(error),
            }
        }
        let cardinality = cardinality.ok_or(Failure::Undetermined)?;
        for ordinal in 0..cardinality {
            if self.assignments >= MAX_ASSIGNMENTS {
                return Err(Failure::Budget);
            }
            self.assignments += 1;
            let start = self.environment.len();
            let mut digits = ordinal;
            for (&binder, &width) in binders.iter().zip(&widths) {
                let mask = (1usize << width) - 1;
                let value = digits & mask;
                digits >>= width;
                self.environment
                    .push(Some(if binder == self.snapshot.bool_sort() {
                        Value::Bool(value != 0)
                    } else {
                        Value::Word(
                            Word::try_from_u64(width, value as u64)
                                .map_err(|_| Failure::Invalid)?,
                        )
                    }));
            }
            let answer = self.formula(body, depth);
            self.environment.truncate(start);
            let Value::Bool(answer) = answer?.scalar()? else {
                return Err(Failure::Invalid);
            };
            if answer != universal {
                return Ok(Value::Bool(answer));
            }
        }
        Ok(Value::Bool(universal))
    }
}

pub(crate) fn evaluate(
    snapshot: &QuerySnapshot,
    constants: &HashMap<Declaration, Value>,
    control: &CheckControl,
    node_budget: usize,
    witnesses: &[Vec<Value>],
) -> Result<Evaluation, Failure> {
    evaluate_interpretation(
        snapshot,
        &Interpretation {
            constants: constants.clone(),
            ..Default::default()
        },
        control,
        node_budget,
        witnesses,
    )
}

pub(crate) fn evaluate_interpretation(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    node_budget: usize,
    witnesses: &[Vec<Value>],
) -> Result<Evaluation, Failure> {
    checked_interpretation(snapshot, interpretation)?;
    let originals = snapshot.original_view().map_err(Failure::Originals)?;
    let roots: Vec<_> = originals
        .assertions()
        .map(|assertion| assertion.root)
        .chain(originals.assumptions().map(|assumption| assumption.root))
        .collect();
    let mut evaluator = Evaluator {
        snapshot,
        interpretation,
        control,
        environment: Vec::new(),
        assignments: 0,
        nodes: 0,
        budget: node_budget,
        witnesses,
    };
    let mut values = Vec::new();
    for root in roots {
        let value = evaluator
            .formula(root, 0)
            .map_err(|failure| match failure {
                Failure::Undetermined => Failure::Budget,
                failure => failure,
            })?;
        let Value::Bool(value) = value.scalar()? else {
            return Err(Failure::Invalid);
        };
        values.push(value);
    }
    snapshot.original_view().map_err(Failure::Originals)?;
    Ok(Evaluation {
        roots: values,
        assignments: evaluator.assignments,
    })
}

#[cfg(test)]
#[path = "bit_vector_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "bit_vector_interpretation_tests.rs"]
mod interpretation_tests;
