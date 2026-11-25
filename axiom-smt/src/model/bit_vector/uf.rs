//! Bit-vector models with function tables: the published interpretations evaluate the captured terms.

use super::*;
use crate::certify::bv_eval::uf::{
    evaluate_original_with_arrays, ArrayKind, ArraySort, ArrayValue, UfError, UfInterpretation,
    UfModel, UfNode, UfQuery, UfRow, UfSignature,
};
use crate::engine::array::ArrayRoles;

/// An array sort of the model with its roles.
pub(super) struct ArraySortText {
    pub(super) sort: ArraySort,
    pub(super) roles: ArrayRoles,
}
use crate::check_control::StopReason;

/// Why the captured terms did not evaluate on a model's function tables.
pub(super) enum FunctionFailure {
    False(BvOccurrence),
    Stopped(StopReason),
    Incomplete,
    Artifact(ModelError),
}

impl From<ModelError> for FunctionFailure {
    fn from(error: ModelError) -> Self {
        Self::Artifact(error)
    }
}

impl FunctionFailure {
    pub(super) fn into_producer(self, snapshot: &QuerySnapshot) -> ProducerFailure<ModelEvalError> {
        match self {
            Self::False(BvOccurrence::Assertion(position)) => {
                ModelEvalError::FalseAssertion(snapshot.assertions()[position as usize].id).into()
            }
            Self::False(BvOccurrence::Assumption(position)) => {
                ModelEvalError::FalseAssumption(position as usize).into()
            }
            Self::Stopped(reason) => ProducerFailure::Stopped(reason),
            Self::Incomplete => ModelEvalError::from(ModelError::UnknownValue).into(),
            Self::Artifact(error) => ModelEvalError::from(error).into(),
        }
    }

    pub(super) fn into_eval(self) -> ModelEvalError {
        match self {
            Self::Artifact(error) => error.into(),
            _ => ModelError::UnknownValue.into(),
        }
    }
}

impl FiniteModel {
    /// Whether the model interprets a function of positive arity.
    pub(super) fn has_function_tables(&self) -> bool {
        self.array_tables().is_some()
            || self
                .presentation()
                .interpretations
                .iter()
                .any(|interpretation| !interpretation.arguments.is_empty())
    }

    /// Evaluates a captured table with this model's own interpretations, the ones it prints.
    pub(super) fn function_values(
        &self,
        mut builder: TableBuilder,
        assertions: Vec<BvRoot>,
        assumptions: Vec<BvRoot>,
        control: &CheckControl,
    ) -> Result<Vec<Value>, FunctionFailure> {
        let mut signatures = Vec::new();
        let mut functions = Vec::new();
        let mut positions = FxHashMap::default();
        for interpretation in &self.presentation().interpretations {
            control.poll().map_err(FunctionFailure::Stopped)?;
            if interpretation.arguments.is_empty() {
                continue;
            }
            let sorts = interpretation
                .arguments
                .iter()
                .map(|&sort| captured_sort(&self.snapshot, sort))
                .collect::<Result<Vec<_>, _>>()?;
            let mut rows = Vec::new();
            for (arguments, result) in &interpretation.rows {
                control.poll().map_err(FunctionFailure::Stopped)?;
                rows.push(UfRow {
                    arguments: arguments
                        .iter()
                        .map(|&argument| self.bit_vector_value(argument))
                        .collect::<Result<_, _>>()?,
                    result: self.bit_vector_value(*result)?,
                });
            }
            let position =
                u32::try_from(signatures.len()).map_err(|_| ModelError::IdentityExhausted)?;
            positions.insert(interpretation.declaration, position);
            signatures.push(UfSignature {
                name: self
                    .snapshot
                    .declaration(interpretation.declaration)
                    .ok_or(ModelError::UnknownDeclaration(interpretation.declaration))?
                    .name
                    .clone(),
                arguments: sorts,
                result: captured_sort(&self.snapshot, interpretation.result)?,
            });
            functions.push(UfInterpretation {
                rows,
                default: self.bit_vector_value(interpretation.default)?,
            });
        }
        let mut nodes = Vec::with_capacity(builder.nodes.len());
        let mut arrays = vec![None; builder.nodes.len()];
        for (index, node) in builder.nodes.into_iter().enumerate() {
            control.poll().map_err(FunctionFailure::Stopped)?;
            let position = index;
            let index = u32::try_from(index).map_err(|_| ModelError::IdentityExhausted)?;
            if let Some((array, declaration)) = builder.arrays.remove(&index) {
                if array.kind == ArrayKind::Variable {
                    let declaration = declaration.ok_or(ModelError::UnknownValue)?;
                    let tables = self.array_tables().ok_or(ModelError::UnknownValue)?;
                    arrays[position] = Some(match tables.values.get(&declaration) {
                        Some(value) => value.clone(),
                        None => ArrayValue {
                            default: zero_value(array.sort.element),
                            rows: Default::default(),
                        },
                    });
                }
                nodes.push(UfNode::Array(array));
                continue;
            }
            nodes.push(match builder.applications.remove(&index) {
                Some((declaration, args, sort)) => UfNode::Apply {
                    function: *positions
                        .get(&declaration)
                        .ok_or(ModelError::UnknownDeclaration(declaration))?,
                    sort,
                    args,
                },
                // Two Booleans are distinct when they differ; three or more never are.
                None => match builder.boolean_distinct.remove(&index).as_deref() {
                    Some(&[first, second]) => UfNode::Bv(BvNode::op(
                        BvKind::Xor,
                        BvSort::Boolean,
                        &[first, second],
                        BvPayload::None,
                    )),
                    Some(&[first, ..]) => UfNode::Bv(BvNode::op(
                        BvKind::Xor,
                        BvSort::Boolean,
                        &[first, first],
                        BvPayload::None,
                    )),
                    _ => UfNode::Bv(node),
                },
            });
        }
        let query = UfQuery {
            nodes,
            assertions,
            assumptions,
            signatures,
        };
        let model = UfModel {
            values: builder.values,
            functions,
        };
        evaluate_original_with_arrays(&query, &model, &arrays, control, usize::MAX).map_err(
            |error| match error {
                UfError::False { occurrence } => FunctionFailure::False(occurrence),
                UfError::Stopped(reason) => FunctionFailure::Stopped(reason),
                UfError::Incomplete { .. } => FunctionFailure::Incomplete,
                UfError::Artifact { .. } => FunctionFailure::Artifact(ModelError::UnknownValue),
            },
        )
    }
}

/// A lifted function table: its rows of argument values and result, and its default result.
pub(crate) type LiftedTable = (Vec<(Vec<Value>, Value)>, Value);

/// Certifies a lifted model with function tables and arrays: it holds one interpretation per live
/// declaration other than an array role or array constant, each array constant's value beside
/// them, and its own interpretations and arrays make every assertion and assumption true.
pub(crate) fn certify_array_bit_vector(
    snapshot: QuerySnapshot,
    roles: Vec<crate::engine::bv_query::CapturedArray>,
    arrays: FxHashMap<Declaration, ArrayValue>,
    constants: FxHashMap<Declaration, Value>,
    tables: FxHashMap<Declaration, LiftedTable>,
    control: &CheckControl,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    array_bit_vector_model(
        snapshot,
        ArrayTables {
            roles,
            values: arrays,
        },
        constants,
        tables,
        control,
        true,
    )
}

pub(super) fn quantified_interpretation_model(
    snapshot: QuerySnapshot,
    interpretation: &crate::certify::quantified_eval::bit_vector::Interpretation,
    control: &CheckControl,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    let roles = snapshot.captured_arrays().to_vec();
    array_bit_vector_model(
        snapshot,
        ArrayTables {
            roles,
            values: interpretation
                .arrays
                .iter()
                .map(|(&declaration, value)| (declaration, value.clone()))
                .collect(),
        },
        interpretation
            .constants
            .iter()
            .map(|(&declaration, value)| (declaration, value.clone()))
            .collect(),
        interpretation
            .functions
            .iter()
            .map(|(&declaration, value)| {
                (
                    declaration,
                    (
                        value
                            .rows
                            .iter()
                            .map(|row| (row.arguments.clone(), row.result.clone()))
                            .collect(),
                        value.default.clone(),
                    ),
                )
            })
            .collect(),
        control,
        false,
    )
}

fn array_bit_vector_model(
    snapshot: QuerySnapshot,
    array_tables: ArrayTables,
    mut constants: FxHashMap<Declaration, Value>,
    mut tables: FxHashMap<Declaration, LiftedTable>,
    control: &CheckControl,
    check_ground_roots: bool,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    let artifact = |error| ProducerFailure::Invalid(BitVectorModelError::Artifact(error));
    let ArrayTables {
        roles,
        values: arrays,
    } = array_tables;
    let mut model = bit_vector_model(snapshot).map_err(artifact)?;
    let array_sorts: Vec<Sort> = roles.iter().map(|captured| captured.roles.array).collect();
    let skipped = |declaration: Declaration, signature: &crate::query::SnapshotDeclaration| {
        roles.iter().any(|captured| {
            captured.roles.select == declaration || captured.roles.store == declaration
        }) || (signature.arguments.is_empty() && array_sorts.contains(&signature.result))
    };
    if !roles.is_empty() {
        model
            .bit_vectors
            .as_mut()
            .ok_or_else(|| artifact(ModelError::UnknownValue))?
            .arrays = Some(ArrayTables {
            roles: roles.clone(),
            values: arrays,
        });
    }
    let mut interpretations = Vec::new();
    for (declaration, signature) in model.snapshot.live_declarations() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        if skipped(declaration, signature) {
            continue;
        }
        let zero = zero_value(captured_sort(&model.snapshot, signature.result).map_err(artifact)?);
        let (rows, default) = if signature.arguments.is_empty() {
            (Vec::new(), constants.remove(&declaration).unwrap_or(zero))
        } else {
            tables.remove(&declaration).unwrap_or((Vec::new(), zero))
        };
        let default = model
            .intern_bit_vector_value(signature.result, default)
            .map_err(artifact)?;
        let mut interpretation = Interpretation {
            declaration,
            arguments: signature.arguments.clone(),
            result: signature.result,
            rows: Vec::new(),
            row_index: FxHashMap::default(),
            default,
        };
        for (arguments, result) in rows {
            control.poll().map_err(ProducerFailure::Stopped)?;
            if arguments.len() != signature.arguments.len() {
                return Err(artifact(ModelError::InvalidRow(declaration)));
            }
            let arguments = arguments
                .into_iter()
                .zip(&signature.arguments)
                .map(|(value, &sort)| model.intern_bit_vector_value(sort, value))
                .collect::<Result<Vec<_>, _>>()
                .map_err(artifact)?;
            let result = model
                .intern_bit_vector_value(signature.result, result)
                .map_err(artifact)?;
            interpretation.insert(arguments, result).map_err(artifact)?;
        }
        interpretations.push(interpretation);
    }
    if let Some(&declaration) = constants.keys().chain(tables.keys()).next() {
        return Err(artifact(ModelError::UnknownDeclaration(declaration)));
    }
    for interpretation in interpretations {
        let presentation = model.presentation_mut();
        presentation.interpretation_index.insert(
            interpretation.declaration,
            presentation.interpretations.len(),
        );
        presentation.interpretations.push(interpretation);
    }
    let table = model.snapshot.term_table();
    let mut builder = TableBuilder::default();
    for id in 0..table.query_len() as u32 {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let term = table.node(id).term;
        let node = model
            .snapshot
            .term(term)
            .ok_or_else(|| artifact(ModelError::InvalidGroundTerm(term)))?;
        if model
            .push_array_term(&mut builder, term, node)
            .map_err(artifact)?
        {
            continue;
        }
        let sort = captured_sort(&model.snapshot, node.sort).map_err(artifact)?;
        let descriptor = match node.operator {
            Operator::BitVector(operation) => Some(
                model
                    .snapshot
                    .bit_vector_descriptor(operation)
                    .ok_or_else(|| artifact(ModelError::InvalidBitVector(term)))?,
            ),
            _ => None,
        };
        builder
            .push(term, node, sort, descriptor, |declaration| {
                model.bit_vector_value(model.apply(declaration, &[])?)
            })
            .map_err(artifact)?;
    }
    let roots = |roots: Vec<Term>| -> Vec<BvRoot> {
        roots
            .iter()
            .enumerate()
            .map(|(position, term)| BvRoot::new(builder.ids[term], position as u32))
            .collect()
    };
    let assertions = roots(if check_ground_roots {
        model
            .snapshot
            .assertions()
            .iter()
            .map(|root| root.term)
            .collect()
    } else {
        Vec::new()
    });
    let assumptions = roots(if check_ground_roots {
        model
            .snapshot
            .assumptions()
            .iter()
            .map(|root| root.term)
            .collect()
    } else {
        Vec::new()
    });
    let values = model
        .function_values(builder, assertions, assumptions, control)
        .map_err(|failure| match failure {
            FunctionFailure::False(occurrence) => {
                ProducerFailure::Invalid(BitVectorModelError::Veto(occurrence))
            }
            FunctionFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            FunctionFailure::Incomplete => {
                ProducerFailure::Invalid(BitVectorModelError::Incomplete)
            }
            FunctionFailure::Artifact(error) => artifact(error),
        })?;
    let mut query_values = Vec::with_capacity(values.len());
    for (id, value) in values.into_iter().enumerate() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let sort = model.snapshot.term_table().node(id as u32).sort;
        // An array-valued node has no scalar value; its constants are in the array tables.
        if array_sorts.contains(&sort) {
            query_values.push(model.boolean(false));
            continue;
        }
        query_values.push(
            model
                .intern_bit_vector_value(sort, value)
                .map_err(artifact)?,
        );
    }
    model.presentation_mut().query_values = query_values;
    Ok(model)
}
