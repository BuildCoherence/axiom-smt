use crate::check_control::{CheckControl, ProducerFailure};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::model::{FiniteModel, ModelError, ModelValue};
use crate::query::{QuerySnapshot, SnapshotTerm, TermTable};
use crate::session::{AssertionId, Session, SessionError};
use crate::term::{Arity, Operator, Sort, Term};
use std::hash::{Hash, Hasher};

const POLL_INTERVAL: usize = 1 << 12;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ModelEvalError {
    Session(SessionError),
    Model(ModelError),
    MissingTerm(Term),
    MissingChild(Term),
    MissingValues {
        expected: usize,
        actual: usize,
    },
    InconsistentValue(Term),
    Arity {
        term: Option<Term>,
        expected: Arity,
        actual: usize,
    },
    WrongSort {
        term: Option<Term>,
        expected: Sort,
        actual: Sort,
    },
    IncompatibleArguments(Option<Term>),
    ExpectedBoolean(Option<Term>),
    UnsupportedBitVectorWidth {
        width: u32,
        limit: u32,
    },
    FalseAssertion(AssertionId),
    FalseAssumption(usize),
}

impl From<SessionError> for ModelEvalError {
    fn from(error: SessionError) -> Self {
        Self::Session(error)
    }
}

impl From<ModelError> for ModelEvalError {
    fn from(error: ModelError) -> Self {
        Self::Model(error)
    }
}

pub(crate) fn validate_original_roots(model: &FiniteModel) -> Result<(), ModelEvalError> {
    match validate_original_roots_inner(model, None) {
        Ok(()) => Ok(()),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded original-root validation"),
    }
}

pub(crate) fn validate_original_roots_controlled(
    model: &FiniteModel,
    control: &CheckControl,
) -> Result<(), ProducerFailure<ModelEvalError>> {
    validate_original_roots_inner(model, Some(control))
}

fn validate_original_roots_inner(
    model: &FiniteModel,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ModelEvalError>> {
    if model.has_bit_vector_backing() {
        return model.validate_bit_vector_original_roots(control);
    }
    let snapshot = model.snapshot();
    let mut evaluator = Evaluator::new(model, |term| {
        snapshot
            .term(term)
            .cloned()
            .ok_or(ModelEvalError::MissingTerm(term))
    });
    for assertion in snapshot.assertions() {
        poll(control)?;
        if evaluator.evaluate_inner(assertion.term, control)? != model.boolean(true) {
            return Err(ModelEvalError::FalseAssertion(assertion.id).into());
        }
    }
    for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
        poll(control)?;
        if evaluator.evaluate_inner(assumption.term, control)? != model.boolean(true) {
            return Err(ModelEvalError::FalseAssumption(ordinal).into());
        }
    }
    poll(control)?;
    Ok(())
}

/// Checks one value per query term against the snapshot's own terms: each value is the one its
/// operator gives its arguments' values, applications of one function to equal arguments agree,
/// and every assertion and assumption holds. `values` covers the leading [`TermTable`] entries
/// with 0 or 1 for a Boolean term and a class ordinal otherwise, so an accepted assignment is
/// a model of the original query.
pub(crate) fn validate_term_values(
    snapshot: &QuerySnapshot,
    values: &[u32],
    control: &CheckControl,
) -> Result<(), ProducerFailure<ModelEvalError>> {
    let table: &TermTable = snapshot.term_table();
    let len = table.query_len();
    if values.len() != len {
        return Err(ModelEvalError::MissingValues {
            expected: len,
            actual: values.len(),
        }
        .into());
    }
    let mut checker = ValueChecker {
        snapshot,
        table,
        values,
        rows: FunctionRows::default(),
        scratch: Vec::new(),
    };
    for id in 0..len as u32 {
        if (id as usize).is_multiple_of(POLL_INTERVAL) {
            poll(Some(control))?;
        }
        checker.check(id)?;
    }
    let root_value = |term: Term| {
        table
            .find(term)
            .filter(|&id| (id as usize) < len)
            .map(|id| values[id as usize])
            .ok_or(ModelEvalError::MissingTerm(term))
    };
    for assertion in snapshot.assertions() {
        poll(Some(control))?;
        if root_value(assertion.term)? != 1 {
            return Err(ModelEvalError::FalseAssertion(assertion.id).into());
        }
    }
    for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
        poll(Some(control))?;
        if root_value(assumption.term)? != 1 {
            return Err(ModelEvalError::FalseAssumption(ordinal).into());
        }
    }
    Ok(())
}

struct ValueChecker<'a> {
    snapshot: &'a QuerySnapshot,
    table: &'a TermTable,
    values: &'a [u32],
    rows: FunctionRows<'a>,
    scratch: Vec<u32>,
}

impl ValueChecker<'_> {
    fn check(&mut self, id: u32) -> Result<(), ModelEvalError> {
        let table = self.table;
        let node = table.node(id);
        let args = table.args(id);
        let value = self.values[id as usize];
        let arg = |index: usize| self.values[args[index] as usize];
        // Capture supplies typed terms with arguments preceding their parents.
        let expected = match node.operator {
            Operator::BitVector(_) => return Err(ModelEvalError::InconsistentValue(node.term)),
            Operator::BoolConst(constant) => u32::from(constant),
            Operator::Not => u32::from(arg(0) == 0),
            Operator::And => u32::from(args.iter().all(|&id| self.values[id as usize] == 1)),
            Operator::Or => u32::from(args.iter().any(|&id| self.values[id as usize] == 1)),
            Operator::Implies => u32::from(arg(0) == 0 || arg(1) == 1),
            Operator::Xor => u32::from(arg(0) != arg(1)),
            Operator::Equal => u32::from(arg(0) == arg(1)),
            Operator::Distinct => {
                self.scratch.clear();
                self.scratch
                    .extend(args.iter().map(|&argument| self.values[argument as usize]));
                self.scratch.sort_unstable();
                u32::from(self.scratch.windows(2).all(|pair| pair[0] != pair[1]))
            }
            Operator::Ite => {
                if arg(0) == 1 {
                    arg(1)
                } else {
                    arg(2)
                }
            }
            Operator::Apply(declaration) => {
                let (function, _) = self
                    .snapshot
                    .declaration_entry(declaration)
                    .ok_or(ModelError::UnknownDeclaration(declaration))?;
                if !self.rows.insert(function, args, self.values, value) {
                    return Err(ModelError::ConflictingRow(declaration).into());
                }
                value
            }
        };
        if value != expected || (node.sort == self.snapshot.bool_sort() && value > 1) {
            return Err(ModelEvalError::InconsistentValue(node.term));
        }
        Ok(())
    }
}

const INLINE_ARGUMENTS: usize = 4;

/// The value recorded for each function application's argument values, by the function's
/// snapshot declaration entry.
#[derive(Default)]
struct FunctionRows<'a> {
    constants: Vec<Option<u32>>,
    inline: FxHashMap<(u32, [u32; INLINE_ARGUMENTS]), u32>,
    spilled: FxHashMap<(u32, FunctionArguments<'a>), u32>,
}

struct FunctionArguments<'a> {
    indices: &'a [u32],
    values: &'a [u32],
}

impl Hash for FunctionArguments<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.indices.len().hash(state);
        for &argument in self.indices {
            self.values[argument as usize].hash(state);
        }
    }
}

impl PartialEq for FunctionArguments<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.indices.len() == other.indices.len()
            && self
                .indices
                .iter()
                .zip(other.indices)
                .all(|(&left, &right)| self.values[left as usize] == other.values[right as usize])
    }
}

impl Eq for FunctionArguments<'_> {}

impl<'a> FunctionRows<'a> {
    /// Records `value` for `args`' values; false when an earlier application of the same
    /// function to equal values has another value. One function's applications share an arity.
    fn insert(&mut self, function: u32, args: &'a [u32], values: &'a [u32], value: u32) -> bool {
        let recorded = if args.is_empty() {
            let index = function as usize;
            if self.constants.len() <= index {
                self.constants.resize(index + 1, None);
            }
            *self.constants[index].get_or_insert(value)
        } else if args.len() <= INLINE_ARGUMENTS {
            let mut key = [0; INLINE_ARGUMENTS];
            for (slot, &argument) in key.iter_mut().zip(args) {
                *slot = values[argument as usize];
            }
            *self.inline.entry((function, key)).or_insert(value)
        } else {
            let key = FunctionArguments {
                indices: args,
                values,
            };
            *self.spilled.entry((function, key)).or_insert(value)
        };
        recorded == value
    }
}

pub(crate) fn evaluate_current_term(
    model: &FiniteModel,
    session: &Session,
    root: Term,
) -> Result<ModelValue, ModelEvalError> {
    session.ensure_current_model_query(model.snapshot())?;
    if model.has_bit_vector_backing() {
        return model.evaluate_bit_vector_current(session, root);
    }
    let support = session.live_term_support(root)?;
    Evaluator::new(model, |term| {
        support
            .get(&term)
            .cloned()
            .ok_or(ModelEvalError::MissingTerm(term))
    })
    .evaluate(root)
}

struct Evaluator<'a, F> {
    model: &'a FiniteModel,
    load: F,
    nodes: FxHashMap<Term, SnapshotTerm>,
    values: FxHashMap<Term, ModelValue>,
}

impl<F> Evaluator<'_, F>
where
    F: FnMut(Term) -> Result<SnapshotTerm, ModelEvalError>,
{
    fn new(model: &FiniteModel, load: F) -> Evaluator<'_, F> {
        Evaluator {
            model,
            load,
            nodes: FxHashMap::default(),
            values: FxHashMap::default(),
        }
    }

    fn evaluate(&mut self, root: Term) -> Result<ModelValue, ModelEvalError> {
        match self.evaluate_inner(root, None) {
            Ok(value) => Ok(value),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded term evaluation"),
        }
    }

    fn evaluate_inner(
        &mut self,
        root: Term,
        control: Option<&CheckControl>,
    ) -> Result<ModelValue, ProducerFailure<ModelEvalError>> {
        let mut pending = vec![(root, false)];
        let mut entered = FxHashSet::default();
        while let Some((term, ready)) = pending.pop() {
            poll(control)?;
            if self.values.contains_key(&term) {
                continue;
            }
            if ready {
                let node = self
                    .nodes
                    .get(&term)
                    .ok_or(ModelEvalError::MissingTerm(term))?;
                let mut arguments = Vec::with_capacity(node.arguments.len());
                for child in &node.arguments {
                    poll(control)?;
                    arguments.push(
                        self.values
                            .get(child)
                            .copied()
                            .ok_or(ModelEvalError::MissingChild(*child))?,
                    );
                }
                let value = self.evaluate_node(term, node, &arguments, control)?;
                self.values.insert(term, value);
            } else if entered.insert(term) {
                let node = (self.load)(term)?;
                pending.push((term, true));
                for &child in node.arguments.iter().rev() {
                    poll(control)?;
                    if !self.values.contains_key(&child) {
                        pending.push((child, false));
                    }
                }
                self.nodes.insert(term, node);
            }
        }
        self.values
            .get(&root)
            .copied()
            .ok_or(ModelEvalError::MissingTerm(root).into())
    }

    fn evaluate_node(
        &self,
        term: Term,
        node: &SnapshotTerm,
        arguments: &[ModelValue],
        control: Option<&CheckControl>,
    ) -> Result<ModelValue, ProducerFailure<ModelEvalError>> {
        evaluate_value_operator(
            self.model,
            node.operator,
            node.sort,
            arguments,
            control,
            Some(term),
        )
    }
}

pub(crate) fn evaluate_value_operator(
    model: &FiniteModel,
    operator: Operator,
    expected_sort: Sort,
    arguments: &[ModelValue],
    control: Option<&CheckControl>,
    term: Option<Term>,
) -> Result<ModelValue, ProducerFailure<ModelEvalError>> {
    let bool_sort = model.snapshot().bool_sort();
    let value = match operator {
        Operator::BitVector(_) => return Err(ModelEvalError::IncompatibleArguments(term).into()),
        Operator::BoolConst(value) => {
            arity(term, arguments, Arity::Exact(0))?;
            model.boolean(value)
        }
        Operator::Apply(declaration) => match control {
            Some(control) => model
                .apply_controlled(declaration, arguments, control)
                .map_err(|error| match error {
                    ProducerFailure::Invalid(error) => {
                        ProducerFailure::Invalid(ModelEvalError::from(error))
                    }
                    ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                })?,
            None => model
                .apply(declaration, arguments)
                .map_err(ModelEvalError::from)?,
        },
        Operator::Equal => {
            arity(term, arguments, Arity::Exact(2))?;
            same_sort(term, arguments, control)?;
            model.boolean(arguments[0] == arguments[1])
        }
        Operator::Distinct => {
            arity(term, arguments, Arity::AtLeast(2))?;
            same_sort(term, arguments, control)?;
            let mut distinct = FxHashSet::default();
            let mut all_distinct = true;
            for &value in arguments {
                poll(control)?;
                if !distinct.insert(value) {
                    all_distinct = false;
                    break;
                }
            }
            model.boolean(all_distinct)
        }
        Operator::Not => {
            arity(term, arguments, Arity::Exact(1))?;
            model.boolean(!boolean(term, arguments[0], bool_sort)?)
        }
        Operator::And => {
            arity(term, arguments, Arity::AtLeast(2))?;
            let mut all = true;
            for &value in arguments {
                poll(control)?;
                all &= boolean(term, value, bool_sort)?;
            }
            model.boolean(all)
        }
        Operator::Or => {
            arity(term, arguments, Arity::AtLeast(2))?;
            let mut any = false;
            for &value in arguments {
                poll(control)?;
                any |= boolean(term, value, bool_sort)?;
            }
            model.boolean(any)
        }
        Operator::Implies => {
            arity(term, arguments, Arity::Exact(2))?;
            model.boolean(
                !boolean(term, arguments[0], bool_sort)? || boolean(term, arguments[1], bool_sort)?,
            )
        }
        Operator::Xor => {
            arity(term, arguments, Arity::Exact(2))?;
            model.boolean(
                boolean(term, arguments[0], bool_sort)? != boolean(term, arguments[1], bool_sort)?,
            )
        }
        Operator::Ite => {
            arity(term, arguments, Arity::Exact(3))?;
            if arguments[1].sort() != arguments[2].sort() {
                return Err(ModelEvalError::IncompatibleArguments(term).into());
            }
            if boolean(term, arguments[0], bool_sort)? {
                arguments[1]
            } else {
                arguments[2]
            }
        }
    };
    if value.sort() != expected_sort {
        return Err(ModelEvalError::WrongSort {
            term,
            expected: expected_sort,
            actual: value.sort(),
        }
        .into());
    }
    Ok(value)
}

fn arity<T>(term: Option<Term>, arguments: &[T], expected: Arity) -> Result<(), ModelEvalError> {
    let valid = match expected {
        Arity::Exact(count) => arguments.len() == count,
        Arity::AtLeast(count) => arguments.len() >= count,
    };
    if valid {
        Ok(())
    } else {
        Err(ModelEvalError::Arity {
            term,
            expected,
            actual: arguments.len(),
        })
    }
}

fn same_sort(
    term: Option<Term>,
    arguments: &[ModelValue],
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ModelEvalError>> {
    for value in arguments {
        poll(control)?;
        if value.sort() != arguments[0].sort() {
            return Err(ModelEvalError::IncompatibleArguments(term).into());
        }
    }
    Ok(())
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

fn boolean(term: Option<Term>, value: ModelValue, bool_sort: Sort) -> Result<bool, ModelEvalError> {
    if value.sort() != bool_sort {
        return Err(ModelEvalError::ExpectedBoolean(term));
    }
    value.as_bool().ok_or(ModelEvalError::ExpectedBoolean(term))
}

#[cfg(test)]
mod value_tests {
    use super::*;
    use crate::query::{CancellationToken, CheckLimits};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    /// One value per query term of `snapshot`, from `(term, value)` pairs; others stay 0.
    fn term_values(snapshot: &QuerySnapshot, assigned: &[(Term, u32)]) -> Vec<u32> {
        let table = snapshot.term_table();
        let mut values = vec![0; table.query_len()];
        for &(term, value) in assigned {
            values[table.find(term).unwrap() as usize] = value;
        }
        values
    }

    #[test]
    fn term_value_validator_accepts_models_and_rejects_wrong_ones() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], u).unwrap();
        let b_decl = session.declare("b", &[], u).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let a_is_b = session.construct(Operator::Equal, &[a, b]).unwrap();
        let fa_is_fb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
        let fa_differs = session.construct(Operator::Not, &[fa_is_fb]).unwrap();
        let first = session.assert(a_is_b, None).unwrap();
        let control = CheckControl::new(&CheckLimits::default());

        let satisfiable = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let model = term_values(&satisfiable, &[(a, 0), (b, 0), (a_is_b, 1)]);
        assert_eq!(validate_term_values(&satisfiable, &model, &control), Ok(()));
        let false_root = term_values(&satisfiable, &[(a, 0), (b, 1), (a_is_b, 0)]);
        assert_eq!(
            validate_term_values(&satisfiable, &false_root, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::FalseAssertion(
                first
            )))
        );
        let wrong_equality = term_values(&satisfiable, &[(a, 0), (b, 1), (a_is_b, 1)]);
        assert_eq!(
            validate_term_values(&satisfiable, &wrong_equality, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::InconsistentValue(
                a_is_b
            )))
        );
        assert_eq!(
            validate_term_values(&satisfiable, &model[1..], &control),
            Err(ProducerFailure::Invalid(ModelEvalError::MissingValues {
                expected: model.len(),
                actual: model.len() - 1,
            }))
        );

        session.assert(fa_differs, None).unwrap();
        let unsatisfiable = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let functions_disagree = term_values(
            &unsatisfiable,
            &[
                (a, 0),
                (b, 0),
                (fa, 1),
                (fb, 2),
                (a_is_b, 1),
                (fa_is_fb, 0),
                (fa_differs, 1),
            ],
        );
        assert_eq!(
            validate_term_values(&unsatisfiable, &functions_disagree, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::Model(
                ModelError::ConflictingRow(f)
            )))
        );
    }

    #[test]
    fn term_value_validator_checks_unselected_branches_and_each_boolean_operator() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], u).unwrap();
        let b_decl = session.declare("b", &[], u).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let t = session.bool_const(true).unwrap();
        let f = session.bool_const(false).unwrap();
        let equal = session.construct(Operator::Equal, &[a, b]).unwrap();
        let distinct = session.construct(Operator::Distinct, &[a, b]).unwrap();
        let not = session.construct(Operator::Not, &[equal]).unwrap();
        let and = session
            .construct(Operator::And, &[t, not, distinct])
            .unwrap();
        let or = session.construct(Operator::Or, &[f, and]).unwrap();
        let implies = session.construct(Operator::Implies, &[equal, f]).unwrap();
        let xor = session
            .construct(Operator::Xor, &[equal, distinct])
            .unwrap();
        let ite = session.construct(Operator::Ite, &[t, or, xor]).unwrap();
        let u_ite = session.construct(Operator::Ite, &[equal, a, b]).unwrap();
        let ite_equal = session.construct(Operator::Equal, &[u_ite, b]).unwrap();
        for root in [ite, implies, ite_equal, ite] {
            session.assert(root, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let values = term_values(
            &snapshot,
            &[
                (a, 2),
                (b, 3),
                (t, 1),
                (f, 0),
                (equal, 0),
                (distinct, 1),
                (not, 1),
                (and, 1),
                (or, 1),
                (implies, 1),
                (xor, 1),
                (ite, 1),
                (u_ite, 3),
                (ite_equal, 1),
            ],
        );
        assert_eq!(validate_term_values(&snapshot, &values, &control), Ok(()));
        for id in 0..snapshot.term_table().query_len() as u32 {
            if !(snapshot.term_table().node(id).sort == snapshot.bool_sort()) {
                continue;
            }
            let mut corrupt = values.clone();
            corrupt[id as usize] ^= 1;
            assert!(validate_term_values(&snapshot, &corrupt, &control).is_err());
        }
        let mut corrupt = values;
        corrupt[snapshot.term_table().find(u_ite).unwrap() as usize] = 2;
        assert_eq!(
            validate_term_values(&snapshot, &corrupt, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::InconsistentValue(
                u_ite
            ))),
        );
    }

    #[test]
    fn term_value_validator_compares_argument_values_at_every_function_arity() {
        for arity in 0..=8 {
            let mut session = Session::new();
            let u = session.declare_sort("U").unwrap();
            let a_decl = session.declare("a", &[], u).unwrap();
            let b_decl = session.declare("b", &[], u).unwrap();
            let a = session.apply(a_decl, &[]).unwrap();
            let b = session.apply(b_decl, &[]).unwrap();
            let same_input = session.construct(Operator::Equal, &[a, b]).unwrap();
            let f = session.declare("f", &vec![u; arity], u).unwrap();
            let g = session.declare("g", &vec![u; arity], u).unwrap();
            let fa = session.apply(f, &vec![a; arity]).unwrap();
            let fb = session.apply(f, &vec![b; arity]).unwrap();
            let gb = session.apply(g, &vec![b; arity]).unwrap();
            let equality = session.construct(Operator::Equal, &[fa, fb]).unwrap();
            let different_function = session.construct(Operator::Distinct, &[fa, gb]).unwrap();
            session.assert(equality, None).unwrap();
            session.assert(different_function, None).unwrap();
            session.assert(same_input, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let control = CheckControl::new(&CheckLimits::default());
            let mut values = term_values(
                &snapshot,
                &[
                    (a, 5),
                    (b, 5),
                    (fa, 7),
                    (fb, 7),
                    (gb, 9),
                    (equality, 1),
                    (different_function, 1),
                    (same_input, 1),
                ],
            );
            assert_eq!(validate_term_values(&snapshot, &values, &control), Ok(()));
            if arity == 0 {
                continue;
            }
            values[snapshot.term_table().find(fb).unwrap() as usize] = 8;
            assert_eq!(
                validate_term_values(&snapshot, &values, &control),
                Err(ProducerFailure::Invalid(ModelEvalError::Model(
                    ModelError::ConflictingRow(f)
                ))),
            );
            let last = session
                .apply(f, &[vec![b; arity - 1], vec![a]].concat())
                .unwrap();
            let distinct = session.construct(Operator::Distinct, &[fb, last]).unwrap();
            session.assert(distinct, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let values = term_values(
                &snapshot,
                &[
                    (a, 5),
                    (b, 6),
                    (fa, 7),
                    (fb, 8),
                    (gb, 9),
                    (last, 7),
                    (equality, 0),
                    (different_function, 1),
                    (distinct, 1),
                    (same_input, 0),
                ],
            );
            assert!(matches!(
                validate_term_values(&snapshot, &values, &control),
                Err(ProducerFailure::Invalid(ModelEvalError::FalseAssertion(_))),
            ));
        }
    }

    #[test]
    fn term_value_validator_checks_assumptions_and_stops_inside_the_dag() {
        let mut session = Session::new();
        let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let snapshot = session
            .prepare_query(&[p, p], CheckLimits::default())
            .unwrap();
        let values = term_values(&snapshot, &[(p, 0)]);
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            validate_term_values(&snapshot, &values, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::FalseAssumption(0))),
        );
        assert_eq!(validate_term_values(&snapshot, &[1], &control), Ok(()));
        assert_eq!(
            validate_term_values(&snapshot, &[2], &control),
            Err(ProducerFailure::Invalid(ModelEvalError::InconsistentValue(
                p
            ))),
        );
        let mut term = p;
        let mut assigned = vec![(p, 1)];
        for depth in 1..=POLL_INTERVAL * 2 {
            term = session.construct(Operator::Not, &[term]).unwrap();
            assigned.push((term, u32::from(depth % 2 == 0)));
        }
        session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let values = term_values(&snapshot, &assigned);
        assert_eq!(validate_term_values(&snapshot, &values, &control), Ok(()));
        let token = CancellationToken::new();
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() == 2 {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        assert_eq!(
            validate_term_values(&snapshot, &values, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::Cancelled
            )),
        );
        assert_eq!(calls.get(), 2);
    }
}

#[cfg(all(test, feature = "proofs"))]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;
    use std::sync::Arc;
    use std::time::Duration;

    use crate::check_control::{ProducerFailure, StopReason};
    use crate::elaboration::elaborate;
    use crate::encoding::{Encoding, Variable};
    use crate::encoding_check::check;
    use crate::model_candidate::SmtCandidate;
    use crate::query::{CancellationToken, CheckLimits};
    use crate::reader::{ReadOutcome, SExpr, SExprReader};
    use crate::term::TermError;

    fn form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("model-value.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected form, got {other:?}"),
        }
    }

    fn empty_model() -> (
        Session,
        FiniteModel,
        Sort,
        crate::term::Declaration,
        crate::term::Declaration,
        crate::term::Declaration,
    ) {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], u).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let model = model_for(&mut session);
        (session, model, u, a, f, p)
    }

    fn model_for(session: &mut Session) -> FiniteModel {
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let candidate =
            SmtCandidate::from_partition(checked, HashMap::new(), HashMap::new()).unwrap();
        FiniteModel::from_candidate(candidate).unwrap()
    }

    #[test]
    fn evaluates_every_operator_on_new_terms_and_frozen_defaults() {
        let (mut session, model, u, a_decl, f, p) = empty_model();
        let a = session.apply(a_decl, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let pfa = session.apply(p, &[fa]).unwrap();
        let t = session.bool_const(true).unwrap();
        let f_literal = session.bool_const(false).unwrap();
        let not_p = session.construct(Operator::Not, &[pfa]).unwrap();
        let equal = session.construct(Operator::Equal, &[a, fa]).unwrap();
        let distinct = session.construct(Operator::Distinct, &[a, fa, a]).unwrap();
        let and = session
            .construct(Operator::And, &[t, not_p, equal])
            .unwrap();
        let or = session.construct(Operator::Or, &[f_literal, pfa]).unwrap();
        let implies = session
            .construct(Operator::Implies, &[t, f_literal])
            .unwrap();
        let xor = session.construct(Operator::Xor, &[t, f_literal]).unwrap();
        let bool_ite = session.construct(Operator::Ite, &[not_p, xor, or]).unwrap();
        let u_ite = session.construct(Operator::Ite, &[not_p, fa, a]).unwrap();
        let u0 = model.domain(u).unwrap()[0];
        for (term, expected) in [
            (a, u0),
            (fa, u0),
            (pfa, model.boolean(false)),
            (t, model.boolean(true)),
            (f_literal, model.boolean(false)),
            (not_p, model.boolean(true)),
            (equal, model.boolean(true)),
            (distinct, model.boolean(false)),
            (and, model.boolean(true)),
            (or, model.boolean(false)),
            (implies, model.boolean(false)),
            (xor, model.boolean(true)),
            (bool_ite, model.boolean(true)),
            (u_ite, u0),
        ] {
            assert_eq!(evaluate_current_term(&model, &session, term), Ok(expected));
        }
        assert_eq!(evaluate_current_term(&model, &session, fa), Ok(u0));
        assert_eq!(model.apply(f, &[u0]), Ok(u0));
        assert!(matches!(
            session.construct(Operator::And, &[a, t]),
            Err(SessionError::Term(TermError::SortMismatch { .. }))
        ));
        assert_eq!(evaluate_current_term(&model, &session, fa), Ok(u0));
    }

    #[test]
    fn current_term_requires_same_live_session_and_capture() {
        let (mut session, model, _, a_decl, _, _) = empty_model();
        let term = session.apply(a_decl, &[]).unwrap();
        let before = evaluate_current_term(&model, &session, term).unwrap();
        let mut foreign = Session::new();
        let foreign_term = foreign.bool_const(true).unwrap();
        assert_eq!(
            evaluate_current_term(&model, &foreign, foreign_term),
            Err(ModelEvalError::Session(SessionError::ForeignQuery))
        );
        assert!(matches!(
            evaluate_current_term(&model, &session, foreign_term),
            Err(ModelEvalError::Session(SessionError::Term(
                TermError::ForeignContext
            )))
        ));
        assert_eq!(evaluate_current_term(&model, &session, term), Ok(before));
        session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            evaluate_current_term(&model, &session, term),
            Err(ModelEvalError::Session(SessionError::StaleQuery))
        );
    }

    #[test]
    fn retired_and_stale_terms_leave_current_model_usable() {
        let mut session = Session::new();
        session.push(1).unwrap();
        let retired_sort = session.declare_sort("Retired").unwrap();
        let retired_declaration = session.declare("retired", &[], retired_sort).unwrap();
        let retired_term = session.apply(retired_declaration, &[]).unwrap();
        session.pop(1).unwrap();
        let model = model_for(&mut session);
        let current = session.bool_const(true).unwrap();
        assert_eq!(
            evaluate_current_term(&model, &session, retired_term),
            Err(ModelEvalError::Session(SessionError::RetiredSort))
        );
        assert_eq!(
            evaluate_current_term(&model, &session, current),
            Ok(model.boolean(true))
        );

        session.reset().unwrap();
        let new_model = model_for(&mut session);
        assert!(matches!(
            evaluate_current_term(&new_model, &session, current),
            Err(ModelEvalError::Session(SessionError::Term(
                TermError::StaleHandle
            )))
        ));
        let fresh = session.bool_const(false).unwrap();
        assert_eq!(
            evaluate_current_term(&new_model, &session, fresh),
            Ok(new_model.boolean(false))
        );
    }

    #[test]
    fn textual_let_and_native_terms_share_original_evaluation() {
        let (mut session, model, u, a_decl, f, _) = empty_model();
        let a = session.apply(a_decl, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let native = session.construct(Operator::Equal, &[fa, fa]).unwrap();
        let textual = elaborate(&mut session, form("(let ((x (f a))) (= x (f a)))")).unwrap();
        assert_eq!(textual.term, native);
        assert_eq!(
            evaluate_current_term(&model, &session, textual.term),
            Ok(model.boolean(true))
        );
        let nested = elaborate(&mut session, form("(f (ite true a (f a)))")).unwrap();
        assert_eq!(
            evaluate_current_term(&model, &session, nested.term),
            Ok(model.domain(u).unwrap()[0])
        );
        for (source, expected) in [
            ("(=> true false true)", true),
            ("(xor true true false)", false),
            ("(= true true true)", true),
            ("(distinct true false true)", false),
        ] {
            let text = elaborate(&mut session, form(source)).unwrap();
            assert_eq!(
                evaluate_current_term(&model, &session, text.term),
                Ok(model.boolean(expected)),
                "{source}"
            );
        }
        assert!(elaborate(&mut session, form("(and a true)")).is_err());
        assert_eq!(
            evaluate_current_term(&model, &session, native),
            Ok(model.boolean(true))
        );
    }

    #[test]
    fn deep_dag_evaluation_uses_iterative_traversal() {
        let (mut session, model, _, _, _, _) = empty_model();
        let mut term = session.bool_const(true).unwrap();
        for _ in 0..4_096 {
            term = session.construct(Operator::Not, &[term]).unwrap();
        }
        assert_eq!(
            evaluate_current_term(&model, &session, term),
            Ok(model.boolean(true))
        );
    }

    #[test]
    fn original_root_control_stops_inside_deep_dag_without_affecting_current_terms() {
        let mut session = Session::new();
        let mut term = session.bool_const(true).unwrap();
        let mut values = HashMap::from([(term, true)]);
        for depth in 1..=1_024 {
            term = session.construct(Operator::Not, &[term]).unwrap();
            values.insert(term, depth % 2 == 0);
        }
        session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let required: HashSet<_> = checked
            .encoding()
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(
                checked
                    .encoding()
                    .assertions()
                    .iter()
                    .map(|assertion| assertion.selector.variable),
            )
            .collect();
        let assignment = required
            .into_iter()
            .map(|variable| {
                let value = match variable {
                    Variable::Selector(_) => true,
                    Variable::Definition(term) => values[&term],
                    other => panic!("unexpected variable {other:?}"),
                };
                (variable, value)
            })
            .collect();
        let candidate = SmtCandidate::from_partition(checked, assignment, HashMap::new()).unwrap();
        let model = FiniteModel::from_candidate(candidate).unwrap();
        assert_eq!(validate_original_roots(&model), Ok(()));
        let calls = Rc::new(Cell::new(0));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                Duration::ZERO
            }
        });
        assert_eq!(validate_original_roots_controlled(&model, &control), Ok(()));
        assert!(calls.get() > 1_024);

        let token = CancellationToken::new();
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let count = calls.get() + 1;
                    calls.set(count);
                    if count == 256 {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        assert_eq!(
            validate_original_roots_controlled(&model, &control),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        );
        assert_eq!(calls.get(), 256);
        assert_eq!(
            evaluate_current_term(&model, &session, term),
            Ok(model.boolean(true))
        );
    }
}
