//! Original-query evaluation with independently checked function tables.

use std::collections::HashMap;

use super::{
    compute_supported, distinct_all, node_cost, validate_controlled, value_matches_sort,
    word_is_valid, BvArtifactReason, BvEvalAbort, BvIncompleteReason, BvKind, BvNode, BvOccurrence,
    BvProblem, BvRoot, BvSort, CheckControl, StopReason, Value, Word, WorkBudget, POLL_EVERY_UNITS,
};

pub(crate) const POLL_INTERVAL: usize = POLL_EVERY_UNITS;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UfSignature {
    pub(crate) name: String,
    pub(crate) arguments: Vec<BvSort>,
    pub(crate) result: BvSort,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UfNode {
    Boolean(bool),
    Bv(BvNode),
    Apply {
        function: u32,
        sort: BvSort,
        args: Vec<u32>,
    },
    Array(ArrayNode),
}

/// An array sort over Boolean or bit-vector index and element sorts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ArraySort {
    pub(crate) index: BvSort,
    pub(crate) element: BvSort,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArrayKind {
    /// An array constant; its value is the model's.
    Variable,
    /// (array, index) to an element.
    Select,
    /// (array, index, element) to an array.
    Store,
    /// (array, array) to a Boolean.
    Equal,
    /// (condition, array, array) to an array.
    Ite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ArrayNode {
    pub(crate) kind: ArrayKind,
    pub(crate) sort: ArraySort,
    pub(crate) args: Vec<u32>,
}

impl ArrayNode {
    /// Whether the node's value is an array rather than a scalar.
    pub(crate) fn is_array(&self) -> bool {
        matches!(
            self.kind,
            ArrayKind::Variable | ArrayKind::Store | ArrayKind::Ite
        )
    }
}

/// A total array: `default` everywhere except the listed indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ArrayValue {
    pub(crate) default: Value,
    pub(crate) rows: HashMap<Value, Value>,
}

impl ArrayValue {
    fn get(&self, index: &Value) -> &Value {
        self.rows.get(index).unwrap_or(&self.default)
    }
}

impl UfNode {
    /// The scalar sort; an array-valued node reports `Boolean` and is identified by [`Self::array_sort`].
    pub(crate) fn sort(&self) -> BvSort {
        match self {
            Self::Boolean(_) => BvSort::Boolean,
            Self::Bv(node) => node.sort,
            Self::Apply { sort, .. } => *sort,
            Self::Array(node) => match node.kind {
                ArrayKind::Select => node.sort.element,
                _ => BvSort::Boolean,
            },
        }
    }

    /// The array sort of an array-valued node.
    pub(crate) fn array_sort(&self) -> Option<ArraySort> {
        match self {
            Self::Array(node) if node.is_array() => Some(node.sort),
            _ => None,
        }
    }

    pub(crate) fn arguments(&self) -> &[u32] {
        match self {
            Self::Boolean(_) => &[],
            Self::Bv(node) => &node.args,
            Self::Apply { args, .. } => args,
            Self::Array(node) => &node.args,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UfQuery {
    pub(crate) nodes: Vec<UfNode>,
    pub(crate) assertions: Vec<BvRoot>,
    pub(crate) assumptions: Vec<BvRoot>,
    pub(crate) signatures: Vec<UfSignature>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UfRow {
    pub(crate) arguments: Vec<Value>,
    pub(crate) result: Value,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UfInterpretation {
    pub(crate) rows: Vec<UfRow>,
    pub(crate) default: Value,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UfModel {
    pub(crate) values: Vec<Option<Value>>,
    pub(crate) functions: Vec<UfInterpretation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UfArtifactReason {
    Bv(BvArtifactReason),
    ValueCount {
        expected: usize,
        actual: usize,
    },
    UnexpectedValue,
    MissingFunction(u32),
    FunctionCount {
        expected: usize,
        actual: usize,
    },
    SignatureZeroWidth(u32),
    ApplicationArity {
        function: u32,
        expected: usize,
        actual: usize,
    },
    ApplicationArgumentSort {
        function: u32,
        argument: usize,
    },
    ApplicationResultSort(u32),
    DefaultSort(u32),
    RowArity {
        function: u32,
        row: usize,
        expected: usize,
        actual: usize,
    },
    RowArgumentSort {
        function: u32,
        row: usize,
        argument: usize,
    },
    RowResultSort {
        function: u32,
        row: usize,
    },
    ConflictingRows {
        function: u32,
        row: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum UfError {
    Artifact { node: u32, reason: UfArtifactReason },
    False { occurrence: BvOccurrence },
    Incomplete { node: u32, bound: usize },
    Stopped(StopReason),
}

impl From<BvEvalAbort> for UfError {
    fn from(error: BvEvalAbort) -> Self {
        match error {
            BvEvalAbort::Stopped(reason) => Self::Stopped(reason),
            BvEvalAbort::Incomplete {
                node,
                reason: BvIncompleteReason::Bound { bound, .. },
            } => Self::Incomplete { node, bound },
        }
    }
}

type Tables<'a> = Vec<HashMap<&'a [Value], &'a Value>>;

fn artifact(node: u32, reason: UfArtifactReason) -> UfError {
    UfError::Artifact { node, reason }
}

pub(crate) fn checked_id(index: usize) -> Result<u32, UfError> {
    u32::try_from(index)
        .map_err(|_| artifact(0, UfArtifactReason::Bv(BvArtifactReason::TableTooLong)))
}

fn value_fits(value: &Value, sort: BvSort) -> bool {
    value_matches_sort(value, sort)
        && match value {
            Value::Bool(_) => true,
            Value::Word(word) => word_is_valid(word),
        }
}

pub(crate) fn zero_value(sort: BvSort) -> Result<Value, UfError> {
    match sort {
        BvSort::Boolean => Ok(Value::Bool(false)),
        BvSort::BitVec { width } => Word::try_from_u64(width, 0)
            .map(Value::Word)
            .map_err(|_| artifact(0, UfArtifactReason::Bv(BvArtifactReason::ZeroWidthSort))),
    }
}

struct ValidationPoll<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> ValidationPoll<'a> {
    fn new(control: &'a CheckControl) -> Result<Self, UfError> {
        control.poll().map_err(UfError::Stopped)?;
        Ok(Self {
            control,
            remaining: POLL_INTERVAL,
        })
    }

    fn visit(&mut self) -> Result<(), UfError> {
        self.remaining -= 1;
        if self.remaining == 0 {
            self.control.poll().map_err(UfError::Stopped)?;
            self.remaining = POLL_INTERVAL;
        }
        Ok(())
    }
}

fn checked_roots(roots: &[BvRoot], poll: &mut ValidationPoll<'_>) -> Result<Vec<BvRoot>, UfError> {
    roots
        .iter()
        .map(|root| {
            poll.visit()?;
            Ok(*root)
        })
        .collect()
}

fn shape(
    query: &UfQuery,
    inputs: &[Option<Value>],
    abstract_mode: bool,
    control: &CheckControl,
) -> Result<Vec<BvNode>, UfError> {
    let mut poll = ValidationPoll::new(control)?;
    checked_id(query.nodes.len())?;
    if inputs.len() != query.nodes.len() {
        return Err(artifact(
            0,
            UfArtifactReason::ValueCount {
                expected: query.nodes.len(),
                actual: inputs.len(),
            },
        ));
    }
    for (function, signature) in query.signatures.iter().enumerate() {
        poll.visit()?;
        for sort in signature.arguments.iter().chain([&signature.result]) {
            poll.visit()?;
            if sort.width() == Some(0) {
                return Err(artifact(
                    0,
                    UfArtifactReason::SignatureZeroWidth(checked_id(function)?),
                ));
            }
        }
    }
    let mut nodes = Vec::with_capacity(query.nodes.len());
    let mut values = Vec::with_capacity(query.nodes.len());
    for (index, node) in query.nodes.iter().enumerate() {
        poll.visit()?;
        let id = checked_id(index)?;
        for &argument in node.arguments() {
            poll.visit()?;
            let argument_index = usize::try_from(argument).map_err(|_| {
                artifact(
                    id,
                    UfArtifactReason::Bv(BvArtifactReason::OutOfRangeArgument),
                )
            })?;
            if argument_index >= query.nodes.len() {
                return Err(artifact(
                    id,
                    UfArtifactReason::Bv(BvArtifactReason::OutOfRangeArgument),
                ));
            }
            if argument_index >= index {
                return Err(artifact(
                    id,
                    UfArtifactReason::Bv(BvArtifactReason::ForwardArgument),
                ));
            }
        }
        match node {
            UfNode::Boolean(boolean) => {
                if inputs[index].is_some() {
                    return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                }
                nodes.push(BvNode::variable(BvSort::Boolean));
                values.push(Some(Value::Bool(*boolean)));
            }
            UfNode::Bv(node) => {
                if matches!(node.kind, BvKind::Variable | BvKind::Constant) && !node.args.is_empty()
                {
                    return Err(artifact(
                        id,
                        UfArtifactReason::Bv(BvArtifactReason::ArgumentCount),
                    ));
                }
                if node.kind != BvKind::Variable && inputs[index].is_some() {
                    return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                }
                nodes.push(node.clone());
                values.push(inputs[index].clone());
            }
            UfNode::Apply {
                function,
                sort,
                args,
            } => {
                let function_index = usize::try_from(*function)
                    .map_err(|_| artifact(id, UfArtifactReason::MissingFunction(*function)))?;
                let signature = query
                    .signatures
                    .get(function_index)
                    .ok_or_else(|| artifact(id, UfArtifactReason::MissingFunction(*function)))?;
                if args.len() != signature.arguments.len() {
                    return Err(artifact(
                        id,
                        UfArtifactReason::ApplicationArity {
                            function: *function,
                            expected: signature.arguments.len(),
                            actual: args.len(),
                        },
                    ));
                }
                if *sort != signature.result {
                    return Err(artifact(
                        id,
                        UfArtifactReason::ApplicationResultSort(*function),
                    ));
                }
                for (position, (&argument, &expected)) in
                    args.iter().zip(&signature.arguments).enumerate()
                {
                    poll.visit()?;
                    let argument_index = usize::try_from(argument).map_err(|_| {
                        artifact(
                            id,
                            UfArtifactReason::Bv(BvArtifactReason::OutOfRangeArgument),
                        )
                    })?;
                    if query.nodes[argument_index].sort() != expected {
                        return Err(artifact(
                            id,
                            UfArtifactReason::ApplicationArgumentSort {
                                function: *function,
                                argument: position,
                            },
                        ));
                    }
                }
                nodes.push(BvNode::variable(*sort));
                if abstract_mode {
                    values.push(inputs[index].clone());
                } else {
                    if inputs[index].is_some() {
                        return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                    }
                    values.push(Some(zero_value(*sort)?));
                }
            }
            UfNode::Array(array) => {
                check_array_node(query, id, array)?;
                let sort = query.nodes[index].sort();
                nodes.push(BvNode::variable(sort));
                // Selects and equalities take the producer's values in abstract mode; array-valued
                // nodes are evaluated beside the scalar problem and hold a placeholder here.
                let scalar = !array.is_array();
                if abstract_mode && scalar {
                    values.push(inputs[index].clone());
                } else {
                    if inputs[index].is_some() {
                        return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                    }
                    values.push(Some(zero_value(sort)?));
                }
            }
        }
    }
    let problem = BvProblem::new(
        nodes,
        values,
        checked_roots(&query.assertions, &mut poll)?,
        checked_roots(&query.assumptions, &mut poll)?,
    );
    if let Some((node, reason)) =
        validate_controlled(&problem, || control.poll()).map_err(UfError::Stopped)?
    {
        return Err(artifact(node, UfArtifactReason::Bv(reason)));
    }
    Ok(problem.nodes)
}

/// Arity and operand sorts of an array node; operands are earlier nodes, checked by the caller.
fn check_array_node(query: &UfQuery, id: u32, node: &ArrayNode) -> Result<(), UfError> {
    let wrong = || artifact(id, UfArtifactReason::UnexpectedValue);
    let sort =
        |argument: u32| -> Option<&UfNode> { query.nodes.get(usize::try_from(argument).ok()?) };
    let array = |argument: u32| sort(argument).and_then(UfNode::array_sort) == Some(node.sort);
    let scalar = |argument: u32, expected: BvSort| {
        sort(argument).is_some_and(|n| n.array_sort().is_none() && n.sort() == expected)
    };
    if node.sort.index.width() == Some(0) || node.sort.element.width() == Some(0) {
        return Err(wrong());
    }
    let ok = match (node.kind, node.args.as_slice()) {
        (ArrayKind::Variable, []) => true,
        (ArrayKind::Select, &[a, i]) => array(a) && scalar(i, node.sort.index),
        (ArrayKind::Store, &[a, i, e]) => {
            array(a) && scalar(i, node.sort.index) && scalar(e, node.sort.element)
        }
        (ArrayKind::Equal, &[a, b]) => array(a) && array(b),
        (ArrayKind::Ite, &[c, a, b]) => scalar(c, BvSort::Boolean) && array(a) && array(b),
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(wrong())
    }
}

/// Finite-domain extensional equality: with equal defaults, the explicit rows decide; with
/// different defaults, the rows must cover every index of the domain.
pub(crate) fn arrays_equal(left: &ArrayValue, right: &ArrayValue, index: BvSort) -> bool {
    let differs = |at: &Value| left.get(at) != right.get(at);
    if left.rows.keys().chain(right.rows.keys()).any(differs) {
        return false;
    }
    if left.default == right.default {
        return true;
    }
    let width = match index {
        BvSort::Boolean => 1,
        BvSort::BitVec { width } => width,
    };
    let covered = left
        .rows
        .keys()
        .chain(
            right
                .rows
                .keys()
                .filter(|key| !left.rows.contains_key(*key)),
        )
        .count();
    1u128
        .checked_shl(width)
        .and_then(|domain| {
            u128::try_from(covered)
                .ok()
                .map(|covered| covered == domain)
        })
        .unwrap_or(false)
}

/// The model's array constants, one per array variable node, with rows of the node's sorts.
fn checked_arrays(
    query: &UfQuery,
    arrays: &[Option<ArrayValue>],
    control: &CheckControl,
) -> Result<(), UfError> {
    let mut poll = ValidationPoll::new(control)?;
    if arrays.len() != query.nodes.len() {
        return Err(artifact(
            0,
            UfArtifactReason::ValueCount {
                expected: query.nodes.len(),
                actual: arrays.len(),
            },
        ));
    }
    for (index, (node, value)) in query.nodes.iter().zip(arrays).enumerate() {
        poll.visit()?;
        let id = checked_id(index)?;
        let variable = match node {
            UfNode::Array(array) if array.kind == ArrayKind::Variable => Some(array.sort),
            _ => None,
        };
        match (variable, value) {
            (None, None) => {}
            (Some(sort), Some(value)) => {
                if !value_fits(&value.default, sort.element) {
                    return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                }
                for (at, element) in &value.rows {
                    poll.visit()?;
                    if !value_fits(at, sort.index) || !value_fits(element, sort.element) {
                        return Err(artifact(id, UfArtifactReason::UnexpectedValue));
                    }
                }
            }
            _ => return Err(artifact(id, UfArtifactReason::UnexpectedValue)),
        }
    }
    Ok(())
}

fn tables<'a>(
    query: &UfQuery,
    model: &'a UfModel,
    control: &CheckControl,
) -> Result<Tables<'a>, UfError> {
    let mut poll = ValidationPoll::new(control)?;
    if model.functions.len() != query.signatures.len() {
        return Err(artifact(
            0,
            UfArtifactReason::FunctionCount {
                expected: query.signatures.len(),
                actual: model.functions.len(),
            },
        ));
    }
    let mut tables = Vec::with_capacity(model.functions.len());
    for (function, (signature, interpretation)) in
        query.signatures.iter().zip(&model.functions).enumerate()
    {
        poll.visit()?;
        let function = checked_id(function)?;
        if !value_fits(&interpretation.default, signature.result) {
            return Err(artifact(0, UfArtifactReason::DefaultSort(function)));
        }
        let mut table = HashMap::with_capacity(interpretation.rows.len());
        for (row, entry) in interpretation.rows.iter().enumerate() {
            poll.visit()?;
            if entry.arguments.len() != signature.arguments.len() {
                return Err(artifact(
                    0,
                    UfArtifactReason::RowArity {
                        function,
                        row,
                        expected: signature.arguments.len(),
                        actual: entry.arguments.len(),
                    },
                ));
            }
            for (argument, (value, &sort)) in
                entry.arguments.iter().zip(&signature.arguments).enumerate()
            {
                poll.visit()?;
                if !value_fits(value, sort) {
                    return Err(artifact(
                        0,
                        UfArtifactReason::RowArgumentSort {
                            function,
                            row,
                            argument,
                        },
                    ));
                }
            }
            if !value_fits(&entry.result, signature.result) {
                return Err(artifact(
                    0,
                    UfArtifactReason::RowResultSort { function, row },
                ));
            }
            if let Some(previous) = table.insert(entry.arguments.as_slice(), &entry.result) {
                if previous != &entry.result {
                    return Err(artifact(
                        0,
                        UfArtifactReason::ConflictingRows { function, row },
                    ));
                }
            }
        }
        tables.push(table);
    }
    Ok(tables)
}

fn charge(budget: &mut WorkBudget, control: &CheckControl, units: usize) -> Result<(), UfError> {
    if units > budget.bound.saturating_sub(budget.charged) {
        return Err(UfError::Incomplete {
            node: budget.node,
            bound: budget.bound,
        });
    }
    budget.charge(control, units).map_err(UfError::from)
}

fn run(
    query: &UfQuery,
    nodes: &[BvNode],
    inputs: &[Option<Value>],
    model: Option<(&UfModel, &Tables<'_>, &[Option<ArrayValue>])>,
    control: &CheckControl,
    bound: usize,
) -> Result<Vec<Value>, UfError> {
    let mut values = vec![None; nodes.len()];
    let mut array_values: Vec<Option<ArrayValue>> = vec![None; nodes.len()];
    let mut budget = WorkBudget {
        charged: 0,
        bound,
        since_poll: 0,
        node: 0,
        operation: BvKind::Variable,
    };
    if let Some((model, _, _)) = model {
        for interpretation in &model.functions {
            charge(&mut budget, control, 1)?;
            for row in &interpretation.rows {
                charge(&mut budget, control, row.arguments.len().saturating_add(1))?;
            }
        }
    }
    for (index, original) in query.nodes.iter().enumerate() {
        control.poll().map_err(UfError::Stopped)?;
        budget.node = checked_id(index)?;
        budget.operation = nodes[index].kind;
        let result = match original {
            UfNode::Boolean(boolean) => {
                charge(&mut budget, control, 1)?;
                Value::Bool(*boolean)
            }
            UfNode::Bv(node) => {
                let cost = node_cost(node, nodes);
                if node.kind == BvKind::Distinct {
                    Value::Bool(
                        distinct_all(node, &values, control, &mut budget, cost)
                            .map_err(UfError::from)?,
                    )
                } else {
                    charge(&mut budget, control, cost)?;
                    compute_supported(index, node, inputs, &values)
                }
            }
            UfNode::Apply {
                function,
                sort,
                args,
            } => {
                let widest = args
                    .iter()
                    .filter_map(|&arg| usize::try_from(arg).ok())
                    .filter_map(|arg| query.nodes[arg].sort().width())
                    .chain(sort.width())
                    .max()
                    .unwrap_or(0);
                let width_cost = usize::try_from(widest / 64).map_err(|_| UfError::Incomplete {
                    node: checked_id(index).unwrap_or(u32::MAX),
                    bound,
                })?;
                charge(
                    &mut budget,
                    control,
                    args.len().saturating_add(width_cost).saturating_add(1),
                )?;
                if let Some((model, tables, _)) = model {
                    let tuple = args
                        .iter()
                        .map(|&arg| {
                            let arg =
                                usize::try_from(arg).expect("validated node index fits usize");
                            values[arg]
                                .clone()
                                .expect("application arguments were evaluated")
                        })
                        .collect::<Vec<_>>();
                    let function =
                        usize::try_from(*function).expect("validated function index fits usize");
                    tables[function]
                        .get(tuple.as_slice())
                        .copied()
                        .unwrap_or(&model.functions[function].default)
                        .clone()
                } else {
                    inputs[index]
                        .clone()
                        .expect("validated abstract application has a value")
                }
            }
            UfNode::Array(array) => {
                let argument = |position: usize| {
                    usize::try_from(array.args[position]).expect("validated node index fits usize")
                };
                match (model, array.kind) {
                    (None, ArrayKind::Select | ArrayKind::Equal) => {
                        charge(&mut budget, control, 1)?;
                        inputs[index]
                            .clone()
                            .expect("validated abstract array read has a value")
                    }
                    (None, _) => {
                        charge(&mut budget, control, 1)?;
                        Value::Bool(false)
                    }
                    (Some((_, _, arrays)), kind) => {
                        let scalar = |position: usize| {
                            values[argument(position)]
                                .clone()
                                .expect("array operands were evaluated")
                        };
                        let stored = |position: usize| {
                            array_values[argument(position)]
                                .as_ref()
                                .expect("array operands were evaluated")
                        };
                        match kind {
                            ArrayKind::Variable => {
                                let value = arrays[index]
                                    .clone()
                                    .expect("validated array constants have values");
                                charge(&mut budget, control, value.rows.len().saturating_add(1))?;
                                array_values[index] = Some(value);
                                Value::Bool(false)
                            }
                            ArrayKind::Select => {
                                charge(&mut budget, control, 1)?;
                                stored(0).get(&scalar(1)).clone()
                            }
                            ArrayKind::Store => {
                                let mut value = stored(0).clone();
                                charge(&mut budget, control, value.rows.len().saturating_add(1))?;
                                value.rows.insert(scalar(1), scalar(2));
                                array_values[index] = Some(value);
                                Value::Bool(false)
                            }
                            ArrayKind::Equal => {
                                let (left, right) = (stored(0), stored(1));
                                charge(
                                    &mut budget,
                                    control,
                                    left.rows
                                        .len()
                                        .saturating_add(right.rows.len())
                                        .saturating_add(1),
                                )?;
                                Value::Bool(arrays_equal(left, right, array.sort.index))
                            }
                            ArrayKind::Ite => {
                                charge(&mut budget, control, 1)?;
                                let branch = if scalar(0) == Value::Bool(true) { 1 } else { 2 };
                                array_values[index] = Some(stored(branch).clone());
                                Value::Bool(false)
                            }
                        }
                    }
                }
            }
        };
        values[index] = Some(result);
    }
    Ok(values
        .into_iter()
        .map(|value| value.expect("every validated node was evaluated"))
        .collect())
}

pub(crate) fn abstract_values(
    query: &UfQuery,
    overrides: &[Option<Value>],
    control: &CheckControl,
    budget: usize,
) -> Result<Vec<Value>, UfError> {
    let nodes = shape(query, overrides, true, control)?;
    run(query, &nodes, overrides, None, control, budget)
}

pub(crate) fn evaluate_original(
    query: &UfQuery,
    model: &UfModel,
    control: &CheckControl,
    budget: usize,
) -> Result<Vec<Value>, UfError> {
    evaluate_original_with_arrays(
        query,
        model,
        &vec![None; query.nodes.len()],
        control,
        budget,
    )
}

/// [`evaluate_original`] with one array value per array constant node (None elsewhere).
pub(crate) fn evaluate_original_with_arrays(
    query: &UfQuery,
    model: &UfModel,
    arrays: &[Option<ArrayValue>],
    control: &CheckControl,
    budget: usize,
) -> Result<Vec<Value>, UfError> {
    let nodes = shape(query, &model.values, false, control)?;
    let tables = tables(query, model, control)?;
    checked_arrays(query, arrays, control)?;
    let values = run(
        query,
        &nodes,
        &model.values,
        Some((model, &tables, arrays)),
        control,
        budget,
    )?;
    for (roots, assumption) in [(&query.assertions, false), (&query.assumptions, true)] {
        for root in roots {
            let index = usize::try_from(root.node).expect("validated root index fits usize");
            if values[index] != Value::Bool(true) {
                let occurrence = if assumption {
                    BvOccurrence::Assumption(root.position)
                } else {
                    BvOccurrence::Assertion(root.position)
                };
                return Err(UfError::False { occurrence });
            }
        }
    }
    Ok(values)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod poll_tests;
