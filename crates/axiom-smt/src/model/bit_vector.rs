use std::sync::Mutex;

use rug::Integer;

use super::*;
use crate::certify::bv_eval::{
    self, BvEvalResult, BvKind, BvNode, BvOccurrence, BvPayload, BvProblem, BvRoot, BvSort, Value,
    Word,
};
use crate::engine::bv_compose::Candidate;
use crate::engine::ir::IrId;
use crate::model_eval::ModelEvalError;
use crate::query::SnapshotTerm;
use crate::session::Session;
use crate::term::BitVectorDescriptor;
#[cfg(test)]
use crate::term::BitVectorOperator;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BitVectorModelError {
    Artifact(ModelError),
    Veto(BvOccurrence),
    Incomplete,
}

pub(super) struct BitVectorModel {
    values: Mutex<WordValues>,
    arrays: Option<ArrayTables>,
}

/// A bit-vector model's array sorts and the value of each array constant.
pub(crate) struct ArrayTables {
    pub(crate) roles: Vec<crate::engine::bv_query::CapturedArray>,
    pub(crate) values: FxHashMap<Declaration, crate::certify::bv_eval::uf::ArrayValue>,
}

#[derive(Default)]
struct WordValues {
    words: Vec<(Sort, Word)>,
    index: FxHashMap<(Sort, String), u32>,
}

impl BitVectorModel {
    pub(super) fn validate_value(&self, value: ModelValue) -> Result<(), ModelError> {
        let Element::BitVector(index) = value.element else {
            return Err(ModelError::UnknownValue);
        };
        let values = self.values.lock().expect("bit-vector model values");
        match values.words.get(index as usize) {
            Some((sort, _)) if *sort == value.sort => Ok(()),
            _ => Err(ModelError::UnknownValue),
        }
    }
}

impl FiniteModel {
    pub(crate) fn bit_vector_text(&self, value: ModelValue) -> Result<Option<String>, ModelError> {
        if !matches!(value.element, Element::BitVector(_)) {
            return Ok(None);
        }
        self.validate_value(value, value.sort)?;
        if let Value::Word(word) = self.bit_vector_value(value)? {
            let (width, integer) = word_parts(&word);
            let mut text = String::with_capacity(width as usize + 2);
            text.push_str("#b");
            for bit in (0..width).rev() {
                text.push(if integer.get_bit(bit) { '1' } else { '0' });
            }
            return Ok(Some(text));
        }
        Ok(None)
    }

    pub(crate) fn has_bit_vector_backing(&self) -> bool {
        self.bit_vectors.is_some()
    }

    pub(super) fn array_tables(&self) -> Option<&ArrayTables> {
        self.bit_vectors.as_ref()?.arrays.as_ref()
    }

    /// Whether a declaration is an array sort's select or store, which the model does not print.
    pub(crate) fn is_array_role(&self, declaration: Declaration) -> bool {
        self.array_tables().is_some_and(|tables| {
            tables.roles.iter().any(|captured| {
                captured.roles.select == declaration || captured.roles.store == declaration
            })
        })
    }

    fn array_sort(&self, sort: Sort) -> Result<Option<uf::ArraySortText>, ModelError> {
        let Some(tables) = self.array_tables() else {
            return Ok(None);
        };
        let Some(captured) = tables
            .roles
            .iter()
            .find(|captured| captured.roles.array == sort)
        else {
            return Ok(None);
        };
        let scalar = |descriptor: &crate::term::SortDescriptor| match descriptor {
            crate::term::SortDescriptor::Boolean => Ok(BvSort::Boolean),
            crate::term::SortDescriptor::BitVector(width) => {
                Ok(BvSort::BitVec { width: width.get() })
            }
            _ => Err(ModelError::UnknownSort(sort)),
        };
        Ok(Some(uf::ArraySortText {
            sort: crate::certify::bv_eval::uf::ArraySort {
                index: scalar(&captured.index)?,
                element: scalar(&captured.element)?,
            },
            roles: captured.roles,
        }))
    }

    /// Adds an array term to `builder`; false for a term over scalars only.
    fn push_array_term(
        &self,
        builder: &mut TableBuilder,
        term: Term,
        node: &SnapshotTerm,
    ) -> Result<bool, ModelError> {
        use crate::certify::bv_eval::uf::ArrayKind;
        if self.array_tables().is_none() {
            return Ok(false);
        }
        let arguments = node
            .arguments
            .iter()
            .map(|child| {
                builder
                    .ids
                    .get(child)
                    .copied()
                    .ok_or(ModelError::MissingGroundValue(*child))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let first = arguments
            .first()
            .and_then(|argument| builder.array_sorts.get(argument).copied());
        let own = self.array_sort(node.sort)?;
        let (kind, sort, declaration) = match node.operator {
            Operator::Apply(declaration) => {
                let role = self.array_tables().and_then(|tables| {
                    tables
                        .roles
                        .iter()
                        .map(|captured| captured.roles)
                        .find(|roles| roles.select == declaration || roles.store == declaration)
                });
                match (role, own, first) {
                    (Some(roles), _, Some(first)) if roles.select == declaration => {
                        (ArrayKind::Select, first, None)
                    }
                    (Some(_), Some(own), Some(_)) => (ArrayKind::Store, own.sort, None),
                    (None, Some(own), _) if arguments.is_empty() => {
                        (ArrayKind::Variable, own.sort, Some(declaration))
                    }
                    (None, None, None) => return Ok(false),
                    _ => return Err(ModelError::InvalidGroundTerm(term)),
                }
            }
            Operator::Equal => match first {
                Some(first) => (ArrayKind::Equal, first, None),
                None => return Ok(false),
            },
            Operator::Ite => match own {
                Some(own) => (ArrayKind::Ite, own.sort, None),
                None => return Ok(false),
            },
            _ if own.is_some() || first.is_some() => {
                return Err(ModelError::InvalidGroundTerm(term))
            }
            _ => return Ok(false),
        };
        let array = crate::certify::bv_eval::uf::ArrayNode {
            kind,
            sort,
            args: arguments,
        };
        let id = u32::try_from(builder.nodes.len()).map_err(|_| ModelError::IdentityExhausted)?;
        let scalar = if array.is_array() {
            builder.array_sorts.insert(id, sort);
            BvSort::Boolean
        } else if kind == ArrayKind::Select {
            sort.element
        } else {
            BvSort::Boolean
        };
        builder.arrays.insert(id, (array, declaration));
        builder.ids.insert(term, id);
        builder.nodes.push(BvNode::variable(scalar));
        builder.values.push(None);
        builder.sorts.push(scalar);
        Ok(true)
    }

    /// The printed sort and value of an array constant: rows over a typed-zero constant array.
    pub(crate) fn array_constant_text(
        &self,
        declaration: Declaration,
        sort: Sort,
    ) -> Result<Option<(String, String)>, ModelError> {
        let Some(array) = self.array_sort(sort)? else {
            return Ok(None);
        };
        let tables = self.array_tables().ok_or(ModelError::UnknownValue)?;
        let scalar_sort = |sort: BvSort| match sort {
            BvSort::Boolean => String::from("Bool"),
            BvSort::BitVec { width } => format!("(_ BitVec {width})"),
        };
        let scalar = |value: &Value| match value {
            Value::Bool(boolean) => boolean.to_string(),
            Value::Word(word) => {
                let (width, integer) = word_parts(word);
                let mut text = String::with_capacity(width as usize + 2);
                text.push_str("#b");
                for bit in (0..width).rev() {
                    text.push(if integer.get_bit(bit) { '1' } else { '0' });
                }
                text
            }
        };
        let sort_text = format!(
            "(Array {} {})",
            scalar_sort(array.sort.index),
            scalar_sort(array.sort.element)
        );
        let zero = zero_value(array.sort.element);
        let value = tables.values.get(&declaration);
        let default = value.map_or(&zero, |value| &value.default);
        let mut rows: Vec<(String, String)> = value
            .map(|value| {
                value
                    .rows
                    .iter()
                    .map(|(index, element)| (scalar(index), scalar(element)))
                    .collect()
            })
            .unwrap_or_default();
        rows.sort();
        let mut text = "(store ".repeat(rows.len());
        text.push_str(&format!("((as const {sort_text}) {})", scalar(default)));
        for (index, element) in rows {
            text.push_str(&format!(" {index} {element})"));
        }
        Ok(Some((sort_text, text)))
    }

    pub(crate) fn validate_bit_vector_original_roots(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ModelEvalError>> {
        let fallback = CheckControl::new(&crate::query::CheckLimits::default());
        let control = control.unwrap_or(&fallback);
        let snapshot = &self.snapshot;
        let mut builder = TableBuilder::default();
        for id in 0..snapshot.term_table().query_len() as u32 {
            control.poll().map_err(ProducerFailure::Stopped)?;
            let term = snapshot.term_table().node(id).term;
            let node = snapshot
                .term(term)
                .ok_or(ModelEvalError::MissingTerm(term))?;
            if self
                .push_array_term(&mut builder, term, node)
                .map_err(ModelEvalError::from)?
            {
                continue;
            }
            let sort = captured_sort(snapshot, node.sort).map_err(ModelEvalError::from)?;
            let descriptor = match node.operator {
                Operator::BitVector(operation) => Some(
                    snapshot
                        .bit_vector_descriptor(operation)
                        .ok_or(ModelError::InvalidBitVector(term))
                        .map_err(ModelEvalError::from)?,
                ),
                _ => None,
            };
            builder
                .push(term, node, sort, descriptor, |declaration| {
                    self.bit_vector_value(self.apply(declaration, &[])?)
                })
                .map_err(ModelEvalError::from)?;
        }
        let assertions = snapshot
            .assertions()
            .iter()
            .enumerate()
            .map(|(position, root)| BvRoot::new(builder.ids[&root.term], position as u32))
            .collect();
        let assumptions = snapshot
            .assumptions()
            .iter()
            .enumerate()
            .map(|(position, root)| BvRoot::new(builder.ids[&root.term], position as u32))
            .collect();
        if self.has_function_tables() {
            return match self.function_values(builder, assertions, assumptions, control) {
                Ok(_) => Ok(()),
                Err(failure) => Err(failure.into_producer(snapshot)),
            };
        }
        let problem = BvProblem::new(builder.nodes, builder.values, assertions, assumptions);
        match bv_eval::evaluate(&problem, control, usize::MAX) {
            BvEvalResult::Satisfied => Ok(()),
            BvEvalResult::False {
                occurrence: BvOccurrence::Assertion(position),
            } => Err(
                ModelEvalError::FalseAssertion(snapshot.assertions()[position as usize].id).into(),
            ),
            BvEvalResult::False {
                occurrence: BvOccurrence::Assumption(position),
            } => Err(ModelEvalError::FalseAssumption(position as usize).into()),
            BvEvalResult::Stopped(reason) => Err(ProducerFailure::Stopped(reason)),
            result => Err(evaluation_error(result).into()),
        }
    }

    fn bit_vector_value(&self, value: ModelValue) -> Result<Value, ModelError> {
        if value.model != self.identity {
            return Err(ModelError::AlienValue);
        }
        match value.element {
            Element::Bool(boolean) => Ok(Value::Bool(boolean)),
            Element::BitVector(index) => self
                .bit_vectors
                .as_ref()
                .ok_or(ModelError::UnknownValue)?
                .values
                .lock()
                .expect("bit-vector model values")
                .words
                .get(index as usize)
                .filter(|(sort, _)| *sort == value.sort)
                .map(|(_, word)| Value::Word(word.clone()))
                .ok_or(ModelError::UnknownValue),
            Element::Class(_) | Element::Fresh => Err(ModelError::UnknownValue),
        }
    }

    fn intern_bit_vector_value(&self, sort: Sort, value: Value) -> Result<ModelValue, ModelError> {
        let Value::Word(word) = value else {
            return match value {
                Value::Bool(value) if sort == self.snapshot.bool_sort() => Ok(self.boolean(value)),
                _ => Err(ModelError::UnknownSort(sort)),
            };
        };
        let (width, integer) = word_parts(&word);
        if self.snapshot.bit_vector_width(sort) != Some(width) {
            return Err(ModelError::UnknownSort(sort));
        }
        self.intern_word(sort, word, integer)
    }

    fn intern_word(
        &self,
        sort: Sort,
        word: Word,
        integer: Integer,
    ) -> Result<ModelValue, ModelError> {
        let mut values = self
            .bit_vectors
            .as_ref()
            .ok_or(ModelError::UnknownSort(sort))?
            .values
            .lock()
            .expect("bit-vector model values");
        let key = (sort, integer.to_string());
        let index = match values.index.get(&key) {
            Some(&index) => index,
            None => {
                let index =
                    u32::try_from(values.words.len()).map_err(|_| ModelError::IdentityExhausted)?;
                values.words.push((sort, word));
                values.index.insert(key, index);
                index
            }
        };
        Ok(ModelValue {
            model: self.identity,
            sort,
            element: Element::BitVector(index),
        })
    }

    pub(crate) fn evaluate_bit_vector_current(
        &self,
        session: &Session,
        root: Term,
    ) -> Result<ModelValue, ModelEvalError> {
        let support = session.live_term_support(root)?;
        let mut pending = vec![(root, false)];
        let mut entered = FxHashSet::default();
        let mut ordered = Vec::new();
        while let Some((term, ready)) = pending.pop() {
            if ready {
                ordered.push(term);
            } else if entered.insert(term) {
                let node = support
                    .get(&term)
                    .ok_or(ModelEvalError::MissingTerm(term))?;
                pending.push((term, true));
                pending.extend(node.arguments.iter().rev().map(|&term| (term, false)));
            }
        }
        let mut builder = TableBuilder::default();
        for term in &ordered {
            let node = support
                .get(term)
                .ok_or(ModelEvalError::MissingTerm(*term))?;
            if self.push_array_term(&mut builder, *term, node)? {
                continue;
            }
            let sort = if node.sort == self.snapshot.bool_sort() {
                BvSort::Boolean
            } else {
                let width = session
                    .bit_vector_width(node.sort)?
                    .ok_or(ModelError::UnknownSort(node.sort))?;
                let limit = crate::engine::bv_query::MAX_BV_WIDTH;
                if width > limit {
                    return Err(ModelEvalError::UnsupportedBitVectorWidth { width, limit });
                }
                BvSort::BitVec { width }
            };
            let descriptor = match node.operator {
                Operator::BitVector(operation) => Some(session.bit_vector_descriptor(operation)?),
                _ => None,
            };
            builder.push(*term, node, sort, descriptor.as_ref(), |declaration| {
                self.bit_vector_value(self.apply(declaration, &[])?)
            })?;
        }
        let index = builder.ids[&root] as usize;
        if builder.array_sorts.contains_key(&(index as u32)) {
            return Err(ModelError::UnknownSort(support[&root].sort).into());
        }
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let values = if !self.has_function_tables() {
            let problem = BvProblem::new(builder.nodes, builder.values, Vec::new(), Vec::new());
            bv_eval::evaluate_values(&problem, &control, usize::MAX).map_err(evaluation_error)?
        } else {
            self.function_values(builder, Vec::new(), Vec::new(), &control)
                .map_err(uf::FunctionFailure::into_eval)?
        };
        // A newly constructed width-changing expression can introduce a sort after the capture.
        self.intern_current_value(support[&root].sort, values[index].clone())
            .map_err(Into::into)
    }

    fn intern_current_value(&self, sort: Sort, value: Value) -> Result<ModelValue, ModelError> {
        if self.snapshot.sort(sort).is_some() {
            return self.intern_bit_vector_value(sort, value);
        }
        let Value::Word(word) = value else {
            return Err(ModelError::UnknownSort(sort));
        };
        let (_, integer) = word_parts(&word);
        self.intern_word(sort, word, integer)
    }
}

pub(crate) fn certify_bit_vector(
    snapshot: QuerySnapshot,
    candidate: &Candidate,
    terms: &[(Term, IrId)],
    control: &CheckControl,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    let artifact = |error| ProducerFailure::Invalid(BitVectorModelError::Artifact(error));
    let table = snapshot.term_table();
    if terms.len() != table.query_len() {
        return Err(artifact(ModelError::MissingTermValues {
            expected: table.query_len(),
            actual: terms.len(),
        }));
    }
    let sources = terms
        .iter()
        .map(|&(_, source)| source)
        .collect::<FxHashSet<_>>();
    if candidate.nodes.len() != sources.len() {
        return Err(artifact(ModelError::MissingTermValues {
            expected: sources.len(),
            actual: candidate.nodes.len(),
        }));
    }
    let mut decoded = FxHashMap::default();
    for node in &candidate.nodes {
        if decoded.insert(node.source, node).is_some() {
            return Err(artifact(ModelError::WrongCapture));
        }
    }
    let mut assignments = FxHashMap::default();
    for (index, &(term, source)) in terms.iter().enumerate() {
        let original = table.node(index as u32);
        if original.term != term {
            return Err(artifact(ModelError::WrongCapture));
        }
        let node = decoded
            .get(&source)
            .ok_or_else(|| artifact(ModelError::MissingGroundValue(term)))?;
        let width = snapshot.bit_vector_width(original.sort);
        if node.width != width || node.bits.len() != width.map_or(1, |width| width as usize) {
            return Err(artifact(ModelError::InvalidBitVector(term)));
        }
        if let Operator::Apply(declaration) = original.operator {
            let value = decode_value(width, &node.bits).map_err(artifact)?;
            if assignments
                .get(&declaration)
                .is_some_and(|previous| *previous != value)
            {
                return Err(artifact(ModelError::ConflictingRow(declaration)));
            }
            assignments.insert(declaration, value);
        }
    }
    let mut builder = TableBuilder::default();
    for id in 0..table.query_len() as u32 {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let term = table.node(id).term;
        let node = snapshot
            .term(term)
            .ok_or_else(|| artifact(ModelError::InvalidGroundTerm(term)))?;
        let sort = captured_sort(&snapshot, node.sort).map_err(artifact)?;
        let descriptor = match node.operator {
            Operator::BitVector(operation) => Some(
                snapshot
                    .bit_vector_descriptor(operation)
                    .ok_or_else(|| artifact(ModelError::InvalidBitVector(term)))?,
            ),
            _ => None,
        };
        builder
            .push(term, node, sort, descriptor, |declaration| {
                assignments
                    .get(&declaration)
                    .cloned()
                    .ok_or(ModelError::MissingGroundValue(term))
            })
            .map_err(artifact)?;
    }
    let assertions = snapshot
        .assertions()
        .iter()
        .enumerate()
        .map(|(position, root)| BvRoot::new(builder.ids[&root.term], position as u32))
        .collect();
    let assumptions = snapshot
        .assumptions()
        .iter()
        .enumerate()
        .map(|(position, root)| BvRoot::new(builder.ids[&root.term], position as u32))
        .collect();
    let problem = BvProblem::new(builder.nodes, builder.values, assertions, assumptions);
    let values =
        bv_eval::evaluate_values(&problem, control, usize::MAX).map_err(|result| match result {
            BvEvalResult::Stopped(reason) => ProducerFailure::Stopped(reason),
            BvEvalResult::False { occurrence } => {
                ProducerFailure::Invalid(BitVectorModelError::Veto(occurrence))
            }
            BvEvalResult::Incomplete { .. } => {
                ProducerFailure::Invalid(BitVectorModelError::Incomplete)
            }
            BvEvalResult::Artifact { node, reason } => {
                artifact(ModelError::BitVectorArtifact { node, reason })
            }
            BvEvalResult::Satisfied => unreachable!("satisfied evaluation returns exact values"),
        })?;
    let mut model = bit_vector_model(snapshot).map_err(artifact)?;
    let mut query_values = Vec::with_capacity(values.len());
    for (id, value) in values.into_iter().enumerate() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let sort = model.snapshot.term_table().node(id as u32).sort;
        query_values.push(
            model
                .intern_bit_vector_value(sort, value)
                .map_err(artifact)?,
        );
    }
    model.presentation_mut().query_values = query_values;
    let mut interpretations = Vec::new();
    for (declaration, signature) in model.snapshot.live_declarations() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        if !signature.arguments.is_empty() {
            return Err(artifact(ModelError::InvalidRow(declaration)));
        }
        let value = match assignments.remove(&declaration) {
            Some(value) => value,
            None => zero_value(captured_sort(&model.snapshot, signature.result).map_err(artifact)?),
        };
        let default = model
            .intern_bit_vector_value(signature.result, value)
            .map_err(artifact)?;
        interpretations.push(Interpretation {
            declaration,
            arguments: Vec::new(),
            result: signature.result,
            rows: Vec::new(),
            row_index: FxHashMap::default(),
            default,
        });
    }
    for interpretation in interpretations {
        let presentation = model.presentation_mut();
        presentation.interpretation_index.insert(
            interpretation.declaration,
            presentation.interpretations.len(),
        );
        presentation.interpretations.push(interpretation);
    }
    Ok(model)
}

pub(crate) fn certify_quantified_bit_vector(
    snapshot: QuerySnapshot,
    assignments: &std::collections::HashMap<Declaration, Value>,
    witnesses: &[Vec<Value>],
    control: &CheckControl,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    use crate::certify::quantified_eval::bit_vector as quantified;
    let evaluation = quantified::evaluate(&snapshot, assignments, control, 1_000_000, witnesses)
        .or_else(|failure| match failure {
            quantified::Failure::Budget => quantified::validate_symbolically(
                &snapshot,
                &quantified::Interpretation {
                    constants: assignments.clone(),
                    ..Default::default()
                },
                control,
                1_000_000,
            ),
            failure => Err(failure),
        })
        .map_err(|failure| match failure {
            quantified::Failure::Stopped(reason) => ProducerFailure::Stopped(reason),
            _ => ProducerFailure::Invalid(BitVectorModelError::Incomplete),
        })?;
    if let Some(index) = evaluation.roots.iter().position(|value| !*value) {
        return Err(ProducerFailure::Invalid(BitVectorModelError::Veto(
            BvOccurrence::Assertion(index as u32),
        )));
    }
    let artifact = |error| ProducerFailure::Invalid(BitVectorModelError::Artifact(error));
    let mut builder = TableBuilder::default();
    for index in 0..snapshot.term_table().query_len() as u32 {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let node = snapshot.term_table().node(index);
        let term = node.term;
        let node = snapshot
            .term(term)
            .ok_or_else(|| artifact(ModelError::InvalidGroundTerm(term)))?;
        let descriptor = match node.operator {
            Operator::BitVector(operation) => snapshot.bit_vector_descriptor(operation),
            _ => None,
        };
        builder
            .push(
                term,
                node,
                captured_sort(&snapshot, node.sort).map_err(artifact)?,
                descriptor,
                |declaration| {
                    assignments
                        .get(&declaration)
                        .cloned()
                        .ok_or(ModelError::MissingGroundValue(term))
                },
            )
            .map_err(artifact)?;
    }
    let values = bv_eval::evaluate_values(
        &BvProblem::new(builder.nodes, builder.values, Vec::new(), Vec::new()),
        control,
        usize::MAX,
    )
    .map_err(|_| ProducerFailure::Invalid(BitVectorModelError::Incomplete))?;
    let mut model = bit_vector_model(snapshot).map_err(artifact)?;
    let mut query_values = Vec::new();
    for (index, value) in values.into_iter().enumerate() {
        let sort = model.snapshot.term_table().node(index as u32).sort;
        query_values.push(
            model
                .intern_bit_vector_value(sort, value)
                .map_err(artifact)?,
        );
    }
    model.presentation_mut().query_values = query_values;
    let mut interpretations = Vec::new();
    for (declaration, signature) in model.snapshot.live_declarations() {
        if !signature.arguments.is_empty() {
            return Err(artifact(ModelError::InvalidRow(declaration)));
        }
        let value = assignments
            .get(&declaration)
            .cloned()
            .ok_or_else(|| artifact(ModelError::InvalidRow(declaration)))?;
        let default = model
            .intern_bit_vector_value(signature.result, value)
            .map_err(artifact)?;
        interpretations.push(Interpretation {
            declaration,
            arguments: Vec::new(),
            result: signature.result,
            rows: Vec::new(),
            row_index: FxHashMap::default(),
            default,
        });
    }
    for interpretation in interpretations {
        let presentation = model.presentation_mut();
        presentation.interpretation_index.insert(
            interpretation.declaration,
            presentation.interpretations.len(),
        );
        presentation.interpretations.push(interpretation);
    }
    Ok(model)
}

pub(crate) fn certify_quantified_interpretation(
    snapshot: QuerySnapshot,
    interpretation: &crate::certify::quantified_eval::bit_vector::Interpretation,
    witnesses: &[Vec<Value>],
    control: &CheckControl,
) -> Result<FiniteModel, ProducerFailure<BitVectorModelError>> {
    if matches!(
        snapshot.config().logic,
        crate::query::Logic::Bv | crate::query::Logic::QfBv
    ) {
        return certify_quantified_bit_vector(
            snapshot,
            &interpretation.constants,
            witnesses,
            control,
        );
    }
    use crate::certify::quantified_eval::bit_vector as quantified;
    let evaluation = quantified::evaluate_interpretation(
        &snapshot,
        interpretation,
        control,
        1_000_000,
        witnesses,
    )
    .or_else(|failure| match failure {
        quantified::Failure::Budget | quantified::Failure::Undetermined
            if matches!(
                snapshot.config().logic,
                crate::query::Logic::UfBv | crate::query::Logic::QfUfBv
            ) =>
        {
            quantified::validate_symbolically(&snapshot, interpretation, control, 1_000_000)
        }
        failure => Err(failure),
    })
    .map_err(|failure| match failure {
        quantified::Failure::Stopped(reason) => ProducerFailure::Stopped(reason),
        _ => ProducerFailure::Invalid(BitVectorModelError::Incomplete),
    })?;
    if let Some(index) = evaluation.roots.iter().position(|value| !*value) {
        return Err(ProducerFailure::Invalid(BitVectorModelError::Veto(
            BvOccurrence::Assertion(index as u32),
        )));
    }
    uf::quantified_interpretation_model(snapshot, interpretation, control)
}

#[cfg(test)]
#[path = "bit_vector/quantified_interpretation_tests.rs"]
mod quantified_interpretation_tests;

/// An empty bit-vector-backed model of the capture, with the Boolean domain.
fn bit_vector_model(snapshot: QuerySnapshot) -> Result<FiniteModel, ModelError> {
    let identity = NEXT_MODEL
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
            value.checked_add(1)
        })
        .map_err(|_| ModelError::IdentityExhausted)?;
    let mut model = FiniteModel {
        identity,
        snapshot,
        certified: None,
        bit_vectors: Some(Box::new(BitVectorModel {
            values: Mutex::new(WordValues::default()),
            arrays: None,
        })),
        presentation: OnceLock::from(ModelPresentation::default()),
    };
    let booleans = [false, true].map(|value| model.boolean(value));
    let bool_sort = model.snapshot.bool_sort();
    model.presentation_mut().domain_index.insert(bool_sort, 0);
    model.presentation_mut().domains.push(Domain {
        sort: bool_sort,
        membership: booleans.into_iter().collect(),
        values: booleans.to_vec(),
    });
    Ok(model)
}

fn captured_sort(snapshot: &QuerySnapshot, sort: Sort) -> Result<BvSort, ModelError> {
    if sort == snapshot.bool_sort() {
        return Ok(BvSort::Boolean);
    }
    snapshot
        .bit_vector_width(sort)
        .map(|width| BvSort::BitVec { width })
        .ok_or(ModelError::UnknownSort(sort))
}

fn zero_value(sort: BvSort) -> Value {
    match sort {
        BvSort::Boolean => Value::Bool(false),
        BvSort::BitVec { width } => {
            Value::Word(Word::try_from_u64(width, 0).expect("positive captured width"))
        }
    }
}

fn decode_value(width: Option<u32>, bits: &[bool]) -> Result<Value, ModelError> {
    let Some(width) = width else {
        return Ok(Value::Bool(bits[0]));
    };
    let mut integer = Integer::new();
    for (index, &bit) in bits.iter().enumerate() {
        if bit {
            integer.set_bit(index as u32, true);
        }
    }
    Word::try_from_int(width, integer)
        .map(Value::Word)
        .map_err(|_| ModelError::UnknownValue)
}

fn word_parts(word: &Word) -> (u32, Integer) {
    match word {
        Word::Narrow { width, bits } => (*width, Integer::from(*bits)),
        Word::Wide { width, value } => (*width, value.clone()),
    }
}

fn evaluation_error(result: BvEvalResult) -> ModelEvalError {
    match result {
        BvEvalResult::Artifact { node, reason } => {
            ModelError::BitVectorArtifact { node, reason }.into()
        }
        _ => ModelError::UnknownValue.into(),
    }
}

#[derive(Default)]
struct TableBuilder {
    nodes: Vec<BvNode>,
    values: Vec<Option<Value>>,
    ids: FxHashMap<Term, u32>,
    /// Function applications by node: their nodes stand in for the table lookup.
    applications: FxHashMap<u32, (Declaration, Vec<u32>, BvSort)>,
    sorts: Vec<BvSort>,
    /// Distinct nodes over Boolean arguments, which the function-table evaluation restates.
    boolean_distinct: FxHashMap<u32, Vec<u32>>,
    /// Array terms by node, with an array constant's declaration.
    arrays: FxHashMap<u32, (crate::certify::bv_eval::uf::ArrayNode, Option<Declaration>)>,
    /// The array sort of each array-valued node.
    array_sorts: FxHashMap<u32, crate::certify::bv_eval::uf::ArraySort>,
}

impl TableBuilder {
    fn push(
        &mut self,
        term: Term,
        node: &SnapshotTerm,
        sort: BvSort,
        descriptor: Option<&BitVectorDescriptor>,
        variable: impl FnOnce(Declaration) -> Result<Value, ModelError>,
    ) -> Result<(), ModelError> {
        let arguments = node
            .arguments
            .iter()
            .map(|child| {
                self.ids
                    .get(child)
                    .copied()
                    .ok_or(ModelError::MissingGroundValue(*child))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut value = None;
        let lowered = match node.operator {
            Operator::Apply(declaration) if !arguments.is_empty() => {
                let id =
                    u32::try_from(self.nodes.len()).map_err(|_| ModelError::IdentityExhausted)?;
                self.applications.insert(id, (declaration, arguments, sort));
                BvNode::variable(sort)
            }
            Operator::Apply(declaration) => {
                value = Some(variable(declaration)?);
                BvNode::variable(sort)
            }
            Operator::BoolConst(boolean) => {
                value = Some(Value::Bool(boolean));
                BvNode::variable(BvSort::Boolean)
            }
            Operator::BitVector(_) => descriptor_node(
                term,
                descriptor.ok_or(ModelError::InvalidBitVector(term))?,
                sort,
                &arguments,
            )?,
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
                    _ => unreachable!("operator handled above"),
                };
                if kind == BvKind::Distinct
                    && arguments
                        .first()
                        .is_some_and(|&argument| self.sorts[argument as usize] == BvSort::Boolean)
                {
                    let id = u32::try_from(self.nodes.len())
                        .map_err(|_| ModelError::IdentityExhausted)?;
                    self.boolean_distinct.insert(id, arguments.clone());
                }
                BvNode::op(kind, sort, &arguments, BvPayload::None)
            }
        };
        let id = u32::try_from(self.nodes.len()).map_err(|_| ModelError::IdentityExhausted)?;
        self.ids.insert(term, id);
        self.nodes.push(lowered);
        self.values.push(value);
        self.sorts.push(sort);
        Ok(())
    }
}

fn descriptor_node(
    term: Term,
    descriptor: &BitVectorDescriptor,
    sort: BvSort,
    arguments: &[u32],
) -> Result<BvNode, ModelError> {
    bv_eval::descriptor_node(descriptor, sort, arguments)
        .map_err(|_| ModelError::InvalidBitVector(term))
}

mod uf;

pub(crate) use uf::certify_array_bit_vector;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::bv_compose::DecodedNode;
    use crate::engine::bv_query;
    use crate::query::{CheckLimits, Logic, ProofMode, SessionConfig};

    struct Fixture {
        session: Session,
        snapshot: QuerySnapshot,
        terms: Vec<(Term, IrId)>,
        candidate: Candidate,
        x: Term,
        unused: Term,
        unused_bool: Term,
    }

    fn fixture() -> Fixture {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfBv,
            proof_mode: ProofMode::Disabled,
        })
        .unwrap();
        let sort = session.bit_vector_sort(2).unwrap();
        let x_decl = session.declare("x", &[], sort).unwrap();
        let unused_decl = session.declare("unused", &[], sort).unwrap();
        let unused_bool_decl = session
            .declare("unused_bool", &[], session.bool_sort())
            .unwrap();
        let x = session.apply(x_decl, &[]).unwrap();
        let unused = session.apply(unused_decl, &[]).unwrap();
        let unused_bool = session.apply(unused_bool_decl, &[]).unwrap();
        let one = session.bit_vector_literal("1", 2).unwrap();
        let equal = session.construct(Operator::Equal, &[x, one]).unwrap();
        session.assert(equal, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let lowered = bv_query::lower(&snapshot, &control).unwrap();
        let nodes = lowered
            .terms
            .iter()
            .map(|&(term, source)| {
                let sort = snapshot.term(term).unwrap().sort;
                let width = snapshot.bit_vector_width(sort);
                let mut bits = vec![false; width.map_or(1, |width| width as usize)];
                if term == x {
                    bits[0] = true;
                }
                DecodedNode {
                    source,
                    width,
                    bits,
                }
            })
            .collect();
        Fixture {
            session,
            snapshot,
            terms: lowered.terms,
            candidate: Candidate { nodes },
            x,
            unused,
            unused_bool,
        }
    }

    #[test]
    fn original_bv_model_recomputes_roots_and_defaults_unused_constants() {
        let mut fixture = fixture();
        let control = CheckControl::new(&CheckLimits::default());
        let model = certify_bit_vector(
            fixture.snapshot,
            &fixture.candidate,
            &fixture.terms,
            &control,
        )
        .unwrap();
        let x = model.value(fixture.x).unwrap();
        assert_eq!(model.bit_vector_text(x).unwrap().as_deref(), Some("#b01"));
        let unused =
            crate::model_eval::evaluate_current_term(&model, &fixture.session, fixture.unused)
                .unwrap();
        assert_eq!(
            model.bit_vector_text(unused).unwrap().as_deref(),
            Some("#b00")
        );
        let unused_bool =
            crate::model_eval::evaluate_current_term(&model, &fixture.session, fixture.unused_bool)
                .unwrap();
        assert_eq!(unused_bool.as_bool(), Some(false));
        let three = fixture.session.bit_vector_literal("3", 2).unwrap();
        let sum = fixture
            .session
            .bit_vector_apply(BitVectorOperator::Add, &[fixture.x, three])
            .unwrap();
        let sum = crate::model_eval::evaluate_current_term(&model, &fixture.session, sum).unwrap();
        assert_eq!(model.bit_vector_text(sum).unwrap().as_deref(), Some("#b00"));
        let extended = fixture
            .session
            .bit_vector_apply(BitVectorOperator::ZeroExtend(3), &[fixture.x])
            .unwrap();
        let extended =
            crate::model_eval::evaluate_current_term(&model, &fixture.session, extended).unwrap();
        assert_eq!(
            model.bit_vector_text(extended).unwrap().as_deref(),
            Some("#b00001")
        );
        let huge = fixture.session.bit_vector_literal("0", u32::MAX).unwrap();
        assert_eq!(
            crate::model_eval::evaluate_current_term(&model, &fixture.session, huge),
            Err(ModelEvalError::UnsupportedBitVectorWidth {
                width: u32::MAX,
                limit: crate::engine::bv_query::MAX_BV_WIDTH,
            })
        );
        assert_eq!(crate::model_eval::validate_original_roots(&model), Ok(()));
    }

    #[test]
    fn original_bv_model_vetoes_false_original_and_recovers() {
        let fixture = fixture();
        let control = CheckControl::new(&CheckLimits::default());
        let mut wrong = fixture.candidate.clone();
        let source = fixture
            .terms
            .iter()
            .find(|(term, _)| *term == fixture.x)
            .unwrap()
            .1;
        wrong
            .nodes
            .iter_mut()
            .find(|node| node.source == source)
            .unwrap()
            .bits[0] = false;
        assert!(matches!(
            certify_bit_vector(fixture.snapshot.clone(), &wrong, &fixture.terms, &control),
            Err(ProducerFailure::Invalid(BitVectorModelError::Veto(
                BvOccurrence::Assertion(0)
            )))
        ));
        assert!(certify_bit_vector(
            fixture.snapshot,
            &fixture.candidate,
            &fixture.terms,
            &control
        )
        .is_ok());
    }

    #[test]
    fn original_bv_model_rejects_malformed_completed_values_and_recovers() {
        let alien = fixture().candidate.nodes[0].clone();
        let fixture = fixture();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(fixture
            .candidate
            .nodes
            .iter()
            .all(|node| node.source != alien.source));
        for mutation in 0..4 {
            let mut wrong = fixture.candidate.clone();
            match mutation {
                0 => {
                    wrong.nodes.pop();
                }
                1 => {
                    wrong.nodes[0].width = Some(3);
                }
                2 => {
                    wrong.nodes[0].bits.push(false);
                }
                _ => wrong.nodes.push(alien.clone()),
            }
            assert!(matches!(
                certify_bit_vector(fixture.snapshot.clone(), &wrong, &fixture.terms, &control),
                Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(_)))
            ));
        }
        assert!(certify_bit_vector(
            fixture.snapshot,
            &fixture.candidate,
            &fixture.terms,
            &control
        )
        .is_ok());
    }

    #[test]
    fn original_bv_model_checks_temporary_assumptions() {
        let mut fixture = fixture();
        let control = CheckControl::new(&CheckLimits::default());
        let snapshot = fixture
            .session
            .prepare_query(&[fixture.unused_bool], CheckLimits::default())
            .unwrap();
        let lowered = bv_query::lower(&snapshot, &control).unwrap();
        let nodes = lowered
            .terms
            .iter()
            .map(|&(term, source)| {
                let width = snapshot.bit_vector_width(snapshot.term(term).unwrap().sort);
                let mut bits = vec![false; width.map_or(1, |width| width as usize)];
                if term == fixture.x {
                    bits[0] = true;
                }
                DecodedNode {
                    source,
                    width,
                    bits,
                }
            })
            .collect();
        let mut candidate = Candidate { nodes };
        assert!(matches!(
            certify_bit_vector(snapshot.clone(), &candidate, &lowered.terms, &control),
            Err(ProducerFailure::Invalid(BitVectorModelError::Veto(
                BvOccurrence::Assumption(0)
            )))
        ));
        let source = lowered
            .terms
            .iter()
            .find(|(term, _)| *term == fixture.unused_bool)
            .unwrap()
            .1;
        candidate
            .nodes
            .iter_mut()
            .find(|node| node.source == source)
            .unwrap()
            .bits[0] = true;
        assert!(certify_bit_vector(snapshot, &candidate, &lowered.terms, &control).is_ok());
    }
    #[test]
    fn quantified_model_vetoes_a_false_original_before_building_its_interpretations() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::Bv,
            ..Default::default()
        })
        .unwrap();
        let sort = session.bit_vector_sort(4).unwrap();
        let declaration = session.declare("c", &[], sort).unwrap();
        let constant = session.apply(declaration, &[]).unwrap();
        let one = session.bit_vector_literal("1", 4).unwrap();
        let equal = session
            .construct(Operator::Equal, &[constant, one])
            .unwrap();
        session.assert(equal, None).unwrap();
        let variable = session.bound_variable(0, sort).unwrap();
        let body = session
            .construct(Operator::Equal, &[variable, variable])
            .unwrap();
        let all = session.forall(sort, body).unwrap();
        session.assert(all, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut constants =
            std::collections::HashMap::from([(declaration, Value::Word(Word::from_u64(4, 0)))]);
        assert!(matches!(
            certify_quantified_bit_vector(snapshot.clone(), &constants, &[], &control),
            Err(ProducerFailure::Invalid(BitVectorModelError::Veto(
                BvOccurrence::Assertion(0)
            )))
        ));
        constants.insert(declaration, Value::Word(Word::from_u64(4, 1)));
        let model = certify_quantified_bit_vector(snapshot, &constants, &[], &control).unwrap();
        let value = model.value(constant).unwrap();
        assert_eq!(
            model.bit_vector_text(value).unwrap().as_deref(),
            Some("#b0001")
        );
    }
}
