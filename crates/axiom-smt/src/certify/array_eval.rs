//! Independent evaluation of original array models.
//!
//! Given the original assertion and assumption terms, a role table naming each array sort's
//! `select` and `store`, and a model that assigns a value to every constant, this recomputes
//! every original term and reports true only when every original is true. It shares nothing
//! with the solver: it reads terms from the term vocabulary and the value of a scalar from the
//! certifier's value type, and it never repairs a model it will not evaluate.

use crate::check_control::{CheckControl, StopReason};
use crate::term::{Context, Declaration, Operator, Sort, Term, TermView};

use super::candidate::ExactValue;
use super::hash::IdHashMap;

/// The poll interval copied from the sibling evaluator: every this many evaluated terms the
/// evaluator asks the check control whether the run was stopped.
const POLL_INTERVAL: usize = 1024;

/// The value of an index-sort or element-sort position: a Boolean, or one member of an
/// uninterpreted sort by its ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ScalarValue {
    Boolean(bool),
    Uninterpreted(ExactValue),
}

/// A row in a producer-supplied array value sample.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ArrayRow {
    pub index: ScalarValue,
    pub element: ScalarValue,
}

/// The value of an array-sorted constant in the model: one default and a finite row sample. The
/// evaluator's kernel keeps store results in its own arena; this type carries only the producer's
/// sample.
#[derive(Clone, Debug)]
pub struct ArrayValue {
    default: ScalarValue,
    rows: IdHashMap<ScalarValue, ScalarValue>,
    raw: Box<[ArrayRow]>,
}

impl ArrayValue {
    /// A producer-supplied array value: one default and a finite row sample. A row equal to the
    /// default is the same as no row, and a row given twice is one row. Two rows that give one
    /// index different elements are refused when the value is read as a constant's value.
    pub fn from_sample(default: ScalarValue, rows: &[ArrayRow]) -> Self {
        let mut normalized: IdHashMap<ScalarValue, ScalarValue> = IdHashMap::default();
        for row in rows {
            if row.element != default {
                normalized.insert(row.index, row.element);
            }
        }
        Self {
            default,
            rows: normalized,
            raw: rows.to_vec().into_boxed_slice(),
        }
    }

    pub(crate) fn sample_default(&self) -> &ScalarValue {
        &self.default
    }

    fn sample_rows(&self) -> &IdHashMap<ScalarValue, ScalarValue> {
        &self.rows
    }

    pub(crate) fn raw_rows(&self) -> &[ArrayRow] {
        &self.raw
    }
    fn same_sample(&self, other: &Self) -> bool {
        self.default == other.default && self.rows == other.rows
    }
}

/// The value of any term under the model.
#[derive(Clone, Debug)]
pub enum EvalValue {
    Scalar(ScalarValue),
    Array(ArrayValue),
}

impl PartialEq for EvalValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Scalar(left), Self::Scalar(right)) => left == right,
            (Self::Array(left), Self::Array(right)) => left.same_sample(right),
            _ => false,
        }
    }
}

impl Eq for EvalValue {}

/// The role of one array sort: which declared sort stands for it, its index and element sorts,
/// and which declarations are its `select` and `store`.
#[derive(Clone, Copy, Debug)]
pub struct ArrayRole {
    pub array_sort: Sort,
    pub index_sort: Sort,
    pub element_sort: Sort,
    pub select: Declaration,
    pub store: Declaration,
    /// A `(as const d)` constructor for the sort, if the producer admits one.
    pub const_array: Option<Declaration>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RoleKind {
    Select,
    Store,
    ConstArray,
}

/// The role table: which declared sort is which array sort, and which symbols are select and
/// store. The reduction has its own table; the two are not shared.
pub struct RoleTable {
    roles: Vec<ArrayRole>,
    by_declaration: IdHashMap<Declaration, (usize, RoleKind)>,
    by_array_sort: IdHashMap<Sort, usize>,
}

impl RoleTable {
    pub fn new(roles: Vec<ArrayRole>) -> Self {
        let mut by_declaration = IdHashMap::default();
        let mut by_array_sort = IdHashMap::default();
        for (index, role) in roles.iter().enumerate() {
            by_array_sort.insert(role.array_sort, index);
            by_declaration.insert(role.select, (index, RoleKind::Select));
            by_declaration.insert(role.store, (index, RoleKind::Store));
            if let Some(const_array) = role.const_array {
                by_declaration.insert(const_array, (index, RoleKind::ConstArray));
            }
        }
        Self {
            roles,
            by_declaration,
            by_array_sort,
        }
    }

    fn declaration(&self, declaration: Declaration) -> Option<(usize, RoleKind)> {
        self.by_declaration.get(&declaration).copied()
    }

    fn role_for_array_sort(&self, sort: Sort) -> Option<usize> {
        self.by_array_sort.get(&sort).copied()
    }
}

/// The value of one constant under the model.
#[derive(Clone, Debug)]
pub struct ModelEntry {
    pub constant: Term,
    pub value: EvalValue,
}

/// The model: the value of every constant, a truth value for each Boolean constant and an
/// array value for each array-sorted constant.
#[derive(Clone, Debug)]
pub struct ArrayModel {
    constants: IdHashMap<Term, EvalValue>,
}

impl ArrayModel {
    pub fn new(entries: Vec<ModelEntry>) -> Self {
        Self {
            constants: entries
                .into_iter()
                .map(|entry| (entry.constant, entry.value))
                .collect(),
        }
    }

    pub(crate) fn value(&self, constant: Term) -> Option<&EvalValue> {
        self.constants.get(&constant)
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &EvalValue> {
        self.constants.values()
    }
}

/// A bound the evaluator may exhaust before it reports `Incomplete`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Bound {
    /// The number of distinct original terms evaluated.
    Nodes,
}

/// An unfinished evaluation: the exhausted bound and the term at the frontier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Incomplete {
    pub bound: Bound,
    pub operation: Term,
}

/// The node budget for one evaluation.
#[derive(Clone, Copy, Debug)]
pub struct EvaluationBudget {
    /// The most distinct original terms the evaluator evaluates before it reports `Incomplete`.
    pub nodes: usize,
}

impl Default for EvaluationBudget {
    fn default() -> Self {
        Self { nodes: usize::MAX }
    }
}

/// A typed refusal: the evaluator never returns a value for an input it will not evaluate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// A `(as const d)` term.
    ConstantArrayTerm(Term),
    /// A declared function applied with arguments other than a role's `select` or `store`.
    ForeignFunction(Term),
    /// A term whose array sort the role table does not name.
    UnnamedArraySort { term: Term, sort: Sort },
    /// A `select` or `store` whose argument sorts do not fit its role.
    RoleMismatch(Term),
    /// A constant with no value in the model.
    MissingConstantValue(Term),
    /// An array value whose row's sorts do not fit the role.
    RowSortMismatch(Term),
    /// An array value with two rows that give one index different elements.
    ConflictingRows(Term),
    /// A constant whose value's sort does not fit its declared sort.
    ValueSortMismatch { term: Term, sort: Sort },
}

/// The verdict over one original query and its temporary assumptions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Every original assertion and temporary assumption holds.
    Valid,
    /// The first original assertion that is false, with its position among the assertions.
    FalseAssertion {
        position: usize,
    },
    /// The first temporary assumption that is false, with its position among the assumptions.
    FalseAssumption {
        position: usize,
    },
    Incomplete(Incomplete),
    Stopped(StopReason),
    Refused(Refusal),
}

/// Evaluates original array terms against a model.
pub struct ArrayEvaluator<'a> {
    context: &'a Context,
    roles: RoleTable,
    model: ArrayModel,
}

impl<'a> ArrayEvaluator<'a> {
    pub(crate) fn into_model(self) -> ArrayModel {
        self.model
    }

    pub fn new(context: &'a Context, roles: RoleTable, model: ArrayModel) -> Self {
        Self {
            context,
            roles,
            model,
        }
    }

    /// Recomputes every original term and reports the first false original, an unfinished
    /// evaluation, a stop, or a refusal.
    pub fn evaluate(
        &self,
        assertions: &[Term],
        assumptions: &[Term],
        budget: EvaluationBudget,
        control: &CheckControl,
    ) -> Verdict {
        let mut machine = self.machine(budget, control);
        match machine.run(assertions, assumptions) {
            Ok(()) => Verdict::Valid,
            Err(Outcome::FalseAssertion(position)) => Verdict::FalseAssertion { position },
            Err(Outcome::FalseAssumption(position)) => Verdict::FalseAssumption { position },
            Err(Outcome::Incomplete(incomplete)) => Verdict::Incomplete(incomplete),
            Err(Outcome::Stopped(reason)) => Verdict::Stopped(reason),
            Err(Outcome::Refused(refusal)) => Verdict::Refused(refusal),
        }
    }

    pub(crate) fn value(&self, term: Term, control: &CheckControl) -> Result<EvalValue, Verdict> {
        let mut machine = self.machine(EvaluationBudget::default(), control);
        match machine.value(term) {
            Ok(()) => match *machine.child_value(term) {
                KernelValue::Scalar(value) => Ok(EvalValue::Scalar(value)),
                KernelValue::Array(array) => {
                    let (default, rows) = machine.canonical(array);
                    let rows = rows
                        .into_iter()
                        .map(|(index, element)| ArrayRow { index, element })
                        .collect::<Vec<_>>();
                    Ok(EvalValue::Array(ArrayValue::from_sample(default, &rows)))
                }
            },
            Err(Outcome::Refused(refusal)) => Err(Verdict::Refused(refusal)),
            Err(Outcome::Stopped(reason)) => Err(Verdict::Stopped(reason)),
            Err(Outcome::Incomplete(incomplete)) => Err(Verdict::Incomplete(incomplete)),
            Err(Outcome::FalseAssertion(_) | Outcome::FalseAssumption(_)) => unreachable!(),
        }
    }

    fn machine<'b>(&'b self, budget: EvaluationBudget, control: &'b CheckControl) -> Machine<'b> {
        Machine {
            context: self.context,
            roles: &self.roles,
            model: &self.model,
            control,
            budget_nodes: budget.nodes,
            arena: Vec::new(),
            constant_arrays: IdHashMap::default(),
            memo: IdHashMap::default(),
            evaluated: 0,
            poll_remaining: 0,
        }
    }
}

enum Outcome {
    FalseAssertion(usize),
    FalseAssumption(usize),
    Incomplete(Incomplete),
    Stopped(StopReason),
    Refused(Refusal),
}

/// The kernel's array value: an index into the [`Machine`]'s arena. Both the walk and the drop
/// are iterative, so a store chain of any depth stays off the call stack.
#[derive(Clone, Copy, Debug)]
struct Arr(usize);

/// One node in the array arena: a base sample, or one store over an earlier node.
#[derive(Debug)]
enum ArrayNode {
    Base {
        default: ScalarValue,
        rows: IdHashMap<ScalarValue, ScalarValue>,
    },
    Store {
        base: usize,
        index: ScalarValue,
        element: ScalarValue,
    },
}

/// The kernel's value of a term: a scalar, or an array held in the arena.
#[derive(Clone, Copy, Debug)]
enum KernelValue {
    Scalar(ScalarValue),
    Array(Arr),
}

struct Machine<'a> {
    context: &'a Context,
    roles: &'a RoleTable,
    model: &'a ArrayModel,
    control: &'a CheckControl,
    budget_nodes: usize,
    arena: Vec<ArrayNode>,
    constant_arrays: IdHashMap<Term, Arr>,
    memo: IdHashMap<Term, KernelValue>,
    evaluated: usize,
    poll_remaining: usize,
}

impl<'a> Machine<'a> {
    fn run(&mut self, assertions: &[Term], assumptions: &[Term]) -> Result<(), Outcome> {
        // A control already stopped gives Stopped, never a budget.
        self.poll()?;
        for (position, &term) in assertions.iter().enumerate() {
            self.value(term)?;
            if self.root_is_false(term)? {
                return Err(Outcome::FalseAssertion(position));
            }
        }
        for (position, &term) in assumptions.iter().enumerate() {
            self.value(term)?;
            if self.root_is_false(term)? {
                return Err(Outcome::FalseAssumption(position));
            }
        }
        Ok(())
    }

    fn poll(&mut self) -> Result<(), Outcome> {
        if self.poll_remaining == 0 {
            self.control.poll().map_err(Outcome::Stopped)?;
            self.poll_remaining = POLL_INTERVAL;
        }
        self.poll_remaining -= 1;
        Ok(())
    }

    /// Evaluates `root` and every term it reaches, bottom-up, memoized by term. A shared
    /// subterm is evaluated once, and a store chain of any depth is walked on the heap, never on
    /// the call stack.
    fn value(&mut self, root: Term) -> Result<(), Outcome> {
        let mut stack: Vec<(Term, usize)> = vec![(root, 0)];
        while let Some(&(term, next)) = stack.last() {
            let view = self
                .context
                .term(term)
                .expect("original terms belong to the evaluator's context");
            let argument_count = view.argument_indices().len();
            if next >= argument_count {
                stack.pop();
                let value = self.compute(term, &view)?;
                self.memo.insert(term, value);
            } else {
                let child = view.argument(next);
                if self.memo.contains_key(&child) {
                    stack.pop();
                    stack.push((term, next + 1));
                } else {
                    stack.push((child, 0));
                }
            }
        }
        Ok(())
    }

    fn compute(&mut self, term: Term, view: &TermView<'_>) -> Result<KernelValue, Outcome> {
        self.poll()?;
        if self.evaluated >= self.budget_nodes {
            return Err(Outcome::Incomplete(Incomplete {
                bound: Bound::Nodes,
                operation: term,
            }));
        }
        let value = self.compute_value(term, view)?;
        self.evaluated += 1;
        Ok(value)
    }

    fn compute_value(&mut self, term: Term, view: &TermView<'_>) -> Result<KernelValue, Outcome> {
        let arguments = view.argument_indices();
        Ok(match view.operator {
            Operator::BitVector(_) => return Err(Outcome::Refused(Refusal::ForeignFunction(term))),
            Operator::BoolConst(value) => KernelValue::Scalar(ScalarValue::Boolean(value)),
            Operator::Apply(declaration) => self.apply(term, view, declaration)?,
            // `=`, SMT-LIB: at an array sort this is equality of functions, decided by the
            // arena; elsewhere it is value equality.
            Operator::Equal => {
                let left = self.child_value(view.argument(0));
                let right = self.child_value(view.argument(1));
                KernelValue::Scalar(ScalarValue::Boolean(self.values_equal(left, right)))
            }
            Operator::Distinct => {
                let children: Vec<&KernelValue> = (0..arguments.len())
                    .map(|i| self.child_value(view.argument(i)))
                    .collect();
                let mut distinct = true;
                // `distinct`, SMT-LIB: every pair is unequal, not just adjacent pairs.
                'outer: for a in 0..arguments.len() {
                    for b in a + 1..arguments.len() {
                        if self.values_equal(children[a], children[b]) {
                            distinct = false;
                            break 'outer;
                        }
                    }
                }
                KernelValue::Scalar(ScalarValue::Boolean(distinct))
            }
            Operator::Not => KernelValue::Scalar(ScalarValue::Boolean(
                !self.child_boolean(term, view.argument(0))?,
            )),
            Operator::And => {
                let mut result = true;
                for i in 0..arguments.len() {
                    result &= self.child_boolean(term, view.argument(i))?;
                }
                KernelValue::Scalar(ScalarValue::Boolean(result))
            }
            Operator::Or => {
                let mut result = false;
                for i in 0..arguments.len() {
                    result |= self.child_boolean(term, view.argument(i))?;
                }
                KernelValue::Scalar(ScalarValue::Boolean(result))
            }
            Operator::Implies => KernelValue::Scalar(ScalarValue::Boolean(
                !self.child_boolean(term, view.argument(0))?
                    || self.child_boolean(term, view.argument(1))?,
            )),
            Operator::Xor => KernelValue::Scalar(ScalarValue::Boolean(
                self.child_boolean(term, view.argument(0))?
                    ^ self.child_boolean(term, view.argument(1))?,
            )),
            // `ite`, SMT-LIB: an array-sorted ite selects a whole branch.
            Operator::Ite => {
                if self.child_boolean(term, view.argument(0))? {
                    *self.child_value(view.argument(1))
                } else {
                    *self.child_value(view.argument(2))
                }
            }
        })
    }

    fn apply(
        &mut self,
        term: Term,
        view: &TermView<'_>,
        declaration: Declaration,
    ) -> Result<KernelValue, Outcome> {
        let arguments = view.argument_indices();
        let (role_index, kind) = match self.roles.declaration(declaration) {
            Some(reference) => reference,
            None => {
                if arguments.is_empty() {
                    return self.constant(term, view);
                }
                return Err(Outcome::Refused(Refusal::ForeignFunction(term)));
            }
        };
        let role = &self.roles.roles[role_index];
        match kind {
            RoleKind::ConstArray => Err(Outcome::Refused(Refusal::ConstantArrayTerm(term))),
            RoleKind::Select => {
                if arguments.len() != 2 {
                    return Err(Outcome::Refused(Refusal::RoleMismatch(term)));
                }
                let array_term = view.argument(0);
                let index_term = view.argument(1);
                if self.sort_of(array_term) != role.array_sort
                    || self.sort_of(index_term) != role.index_sort
                {
                    return Err(Outcome::Refused(Refusal::RoleMismatch(term)));
                }
                let array = self.array_value(array_term)?;
                let index = self.scalar_value(index_term)?;
                Ok(KernelValue::Scalar(self.select_array(array, &index)))
            }
            RoleKind::Store => {
                if arguments.len() != 3 {
                    return Err(Outcome::Refused(Refusal::RoleMismatch(term)));
                }
                let array_term = view.argument(0);
                let index_term = view.argument(1);
                let element_term = view.argument(2);
                if self.sort_of(array_term) != role.array_sort
                    || self.sort_of(index_term) != role.index_sort
                    || self.sort_of(element_term) != role.element_sort
                {
                    return Err(Outcome::Refused(Refusal::RoleMismatch(term)));
                }
                let array = self.array_value(array_term)?;
                let index = self.scalar_value(index_term)?;
                let element = self.scalar_value(element_term)?;
                Ok(KernelValue::Array(self.store_array(array, index, element)))
            }
        }
    }

    fn constant(&mut self, term: Term, view: &TermView<'_>) -> Result<KernelValue, Outcome> {
        let Some(value) = self.model.value(term) else {
            return Err(Outcome::Refused(Refusal::MissingConstantValue(term)));
        };
        self.check_constant_sort(term, view.sort, value)?;
        Ok(match value {
            EvalValue::Scalar(scalar) => KernelValue::Scalar(*scalar),
            EvalValue::Array(sample) => {
                let arr = if let Some(cached) = self.constant_arrays.get(&term) {
                    *cached
                } else {
                    let interned = self.intern_sample(sample);
                    self.constant_arrays.insert(term, interned);
                    interned
                };
                KernelValue::Array(arr)
            }
        })
    }

    fn check_constant_sort(
        &self,
        term: Term,
        declared: Sort,
        value: &EvalValue,
    ) -> Result<(), Outcome> {
        match value {
            EvalValue::Array(array) => {
                let Some(role_index) = self.roles.role_for_array_sort(declared) else {
                    return Err(Outcome::Refused(Refusal::UnnamedArraySort {
                        term,
                        sort: declared,
                    }));
                };
                self.check_array_rows(term, &self.roles.roles[role_index], array)
            }
            EvalValue::Scalar(scalar) => {
                if scalar_fits(scalar, declared, self.context) {
                    Ok(())
                } else {
                    Err(Outcome::Refused(Refusal::ValueSortMismatch {
                        term,
                        sort: declared,
                    }))
                }
            }
        }
    }

    fn check_array_rows(
        &self,
        term: Term,
        role: &ArrayRole,
        array: &ArrayValue,
    ) -> Result<(), Outcome> {
        // The default is an element value and every row is an index value mapped to an element
        // value; any mismatch is refused.
        if !scalar_fits(array.sample_default(), role.element_sort, self.context) {
            return Err(Outcome::Refused(Refusal::RowSortMismatch(term)));
        }
        for row in array.raw_rows() {
            if !scalar_fits(&row.index, role.index_sort, self.context)
                || !scalar_fits(&row.element, role.element_sort, self.context)
            {
                return Err(Outcome::Refused(Refusal::RowSortMismatch(term)));
            }
        }
        // A value that gives one index two elements depends on the order of its rows: it is no
        // function, and reading it either way would be a guess.
        let mut seen: IdHashMap<ScalarValue, ScalarValue> = IdHashMap::default();
        for row in array.raw_rows() {
            if seen
                .insert(row.index, row.element)
                .is_some_and(|earlier| earlier != row.element)
            {
                return Err(Outcome::Refused(Refusal::ConflictingRows(term)));
            }
        }
        Ok(())
    }

    fn array_value(&self, term: Term) -> Result<Arr, Outcome> {
        match self.child_value(term) {
            KernelValue::Array(array) => Ok(*array),
            _ => Err(Outcome::Refused(Refusal::ValueSortMismatch {
                term,
                sort: self.sort_of(term),
            })),
        }
    }

    fn scalar_value(&self, term: Term) -> Result<ScalarValue, Outcome> {
        match self.child_value(term) {
            KernelValue::Scalar(scalar) => Ok(*scalar),
            KernelValue::Array(_) => Err(Outcome::Refused(Refusal::ValueSortMismatch {
                term,
                sort: self.sort_of(term),
            })),
        }
    }

    fn child_value(&self, term: Term) -> &KernelValue {
        self.memo
            .get(&term)
            .expect("post-order evaluates children before their parent")
    }

    fn child_boolean(&self, term: Term, child: Term) -> Result<bool, Outcome> {
        match self.child_value(child) {
            KernelValue::Scalar(ScalarValue::Boolean(value)) => Ok(*value),
            _ => Err(Outcome::Refused(Refusal::ValueSortMismatch {
                term,
                sort: self.sort_of(child),
            })),
        }
    }

    fn sort_of(&self, term: Term) -> Sort {
        self.context
            .term(term)
            .expect("original terms belong to the evaluator's context")
            .sort
    }

    fn root_is_false(&self, term: Term) -> Result<bool, Outcome> {
        match self.child_value(term) {
            KernelValue::Scalar(ScalarValue::Boolean(false)) => Ok(true),
            KernelValue::Scalar(ScalarValue::Boolean(true)) => Ok(false),
            _ => Err(Outcome::Refused(Refusal::ValueSortMismatch {
                term,
                sort: self.sort_of(term),
            })),
        }
    }

    /// Interns a model sample as a base array node.
    fn intern_sample(&mut self, sample: &ArrayValue) -> Arr {
        self.arena.push(ArrayNode::Base {
            default: *sample.sample_default(),
            rows: sample.sample_rows().clone(),
        });
        Arr(self.arena.len() - 1)
    }

    /// `store(a, i, e)`, SMT-LIB `store(a, i, e)`: one arena node over `a`. A later store wins
    /// over an earlier one at the same index value; two index terms with one value are one row.
    fn store_array(&mut self, base: Arr, index: ScalarValue, element: ScalarValue) -> Arr {
        self.arena.push(ArrayNode::Store {
            base: base.0,
            index,
            element,
        });
        Arr(self.arena.len() - 1)
    }

    /// `select(a, i)`, SMT-LIB `a(i)`: `a`'s row at `i`'s value, else `a`'s default. The store
    /// frames are walked newest first, so a later store wins.
    fn select_array(&self, array: Arr, index: &ScalarValue) -> ScalarValue {
        let mut current = array.0;
        loop {
            match &self.arena[current] {
                ArrayNode::Store {
                    base,
                    index: store_index,
                    element,
                } => {
                    if *store_index == *index {
                        return *element;
                    }
                    current = *base;
                }
                ArrayNode::Base { default, rows } => {
                    return rows.get(index).copied().unwrap_or(*default);
                }
            }
        }
    }

    /// The canonical (default, rows) of an array value: newest frames first, so the first value
    /// at an index is the live one, and a row equal to the default is the same as no row.
    fn canonical(&self, array: Arr) -> (ScalarValue, IdHashMap<ScalarValue, ScalarValue>) {
        let mut values: IdHashMap<ScalarValue, ScalarValue> = IdHashMap::default();
        let mut current = array.0;
        let default = loop {
            match &self.arena[current] {
                ArrayNode::Store {
                    base,
                    index,
                    element,
                } => {
                    values.entry(*index).or_insert(*element);
                    current = *base;
                }
                ArrayNode::Base { default, rows } => {
                    for (&index, &element) in rows.iter() {
                        values.entry(index).or_insert(element);
                    }
                    break *default;
                }
            }
        };
        let drop: Vec<ScalarValue> = values
            .iter()
            .filter(|&(_, element)| *element == default)
            .map(|(&index, _)| index)
            .collect();
        for index in drop {
            values.remove(&index);
        }
        (default, values)
    }

    /// `a = b`, SMT-LIB equality of functions over an infinite index sort: equal exactly when the
    /// defaults are equal and every row of either agrees with the other's value at that index. A
    /// partial sample of indices never decides an equality.
    fn arrays_equal(&self, left: Arr, right: Arr) -> bool {
        self.canonical(left) == self.canonical(right)
    }

    fn values_equal(&self, left: &KernelValue, right: &KernelValue) -> bool {
        match (left, right) {
            (KernelValue::Scalar(left), KernelValue::Scalar(right)) => left == right,
            (KernelValue::Array(left), KernelValue::Array(right)) => {
                self.arrays_equal(*left, *right)
            }
            _ => false,
        }
    }
}

fn scalar_fits(value: &ScalarValue, sort: Sort, context: &Context) -> bool {
    match value {
        ScalarValue::Boolean(_) => sort == context.bool_sort(),
        ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
            sort: value_sort, ..
        }) => *value_sort == sort,
        ScalarValue::Uninterpreted(ExactValue::Bool(_)) => sort == context.bool_sort(),
    }
}

#[cfg(test)]
#[path = "array_eval_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "array_eval_deep_tests.rs"]
mod deep_tests;
