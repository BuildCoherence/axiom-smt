use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::engine::euf::NodeId;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{AtomId, AtomKind, IrId, RealProblem, RealSourceNode};
use crate::engine::lit::Lit;
use crate::engine::lra::atoms::solver::{
    AtomSolver, Check, DifferenceIncomplete, DisequalityTest, Model,
};
use crate::engine::lra::atoms::{normalize, Expression, Literal, Normalized, Relation};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::Sort;

use super::plugin::*;

/// The arithmetic plugin's identity in the combined Hub it is built into.
pub(super) const ARITHMETIC: PluginId = PluginId::new(1);

#[derive(Clone)]
pub(super) enum Form {
    Term(Expression),
    Atom(Expression, Relation, Expression),
}

pub(super) struct Input {
    pub(super) arena: std::cell::RefCell<crate::engine::ir::IrArena>,
    pub(super) real: Sort,
    pub(super) boolean: Sort,
    pub(super) variables: Vec<IrId>,
    pub(super) terms: Vec<IrId>,
    pub(super) forms: FxHashMap<IrId, Form>,
    pub(super) atoms: Vec<(AtomId, AtomKind)>,
    pub(super) fresh: Vec<(AtomId, AtomKind)>,
    pub(super) boolean_nodes: Vec<IrId>,
    pub(super) integer_vars: BTreeSet<u32>,
    pub(super) branch_budget: usize,
    pub(super) integer_branching: integer_join::Branching,
    /// Disequalities split only once the model takes their excluded value: a search for models.
    pub(super) lazy_disequalities: bool,
}

fn affine_form(input: &Input, node: IrId) -> Result<Form, HubError> {
    let mut arena = input.arena.borrow_mut();
    arena.view(node).map_err(|_| HubError::UnknownTerm(node))?;
    if let Some(form) = input.forms.get(&node) {
        return Ok(form.clone());
    }
    #[cfg(test)]
    COLD_FORMS.with(|count| count.set(count.get() + 1));
    let frozen = arena
        .freeze_real_problem(&[node])
        .map_err(|_| HubError::UnknownTerm(node))?;
    let source: FxHashMap<_, _> = frozen.nodes().iter().map(|node| (node.id, node)).collect();
    drop(arena);
    let variable = |at: IrId| input.variables.iter().position(|&id| id == at);
    let mut cache = FxHashMap::<IrId, Form>::default();
    build_forms(&source, &variable, input.real, node, &mut cache)?;
    cache.remove(&node).ok_or(HubError::UnknownTerm(node))
}

#[cfg(test)]
thread_local! {
    /// Forms built by `affine_form` without forms given: each freezes its node's cone again.
    pub(super) static COLD_FORMS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The forms of `wanted` from one frozen problem: one walk over its nodes with a cache every wanted node shares and
/// an index of `variables`. A wanted node without a form is left out, so `affine_form` reports it as before.
pub(super) fn problem_forms(
    problem: &RealProblem,
    real: Sort,
    variables: &[IrId],
    wanted: &[IrId],
) -> FxHashMap<IrId, Form> {
    let source: FxHashMap<_, _> = problem.nodes().iter().map(|node| (node.id, node)).collect();
    let mut index = FxHashMap::default();
    for (position, &id) in variables.iter().enumerate() {
        index.entry(id).or_insert(position);
    }
    let variable = |at: IrId| index.get(&at).copied();
    let mut cache = FxHashMap::<IrId, Form>::default();
    for &node in wanted {
        let _ = build_forms(&source, &variable, real, node, &mut cache);
    }
    wanted
        .iter()
        .filter_map(|node| Some((*node, cache.get(node)?.clone())))
        .collect()
}

/// Adds the form of `node` and of every node under it to `cache`, reading nodes from `source` and a declared
/// variable's column from `variable`.
fn build_forms(
    source: &FxHashMap<IrId, &RealSourceNode>,
    variable: &dyn Fn(IrId) -> Option<usize>,
    real: Sort,
    node: IrId,
    cache: &mut FxHashMap<IrId, Form>,
) -> Result<(), HubError> {
    use crate::engine::ir::{IrKind, RealComparison, RealKind};
    use crate::term::Operator;

    enum Operation {
        Constant(ExactRational),
        Variable(u32),
        Sum,
        Difference,
        Scale(ExactRational),
        Comparison(Relation),
        Branch,
    }

    let mut pending = vec![(node, None::<(Operation, Vec<IrId>)>)];
    while let Some((at, ready)) = pending.pop() {
        if cache.contains_key(&at) {
            continue;
        }
        let (operation, arguments) = if let Some(ready) = ready {
            ready
        } else {
            let view = source.get(&at).ok_or(HubError::UnknownTerm(at))?;
            let mut arguments = view.arguments.to_vec();
            let operation = match view.kind {
                IrKind::Real(RealKind::Constant(_)) => {
                    Operation::Constant(view.constant.clone().ok_or(HubError::UnknownTerm(at))?)
                }
                IrKind::Ground(Operator::Apply(_)) if view.sort == real && arguments.is_empty() => {
                    let index = variable(at).ok_or(HubError::UnknownTerm(at))?;
                    Operation::Variable(u32::try_from(index).expect("variable capacity"))
                }
                IrKind::Real(RealKind::Add) => Operation::Sum,
                IrKind::Real(RealKind::Subtract) => Operation::Difference,
                IrKind::Real(RealKind::Negate) => Operation::Scale(rational(-1)),
                IrKind::Real(RealKind::Scale(_)) => {
                    Operation::Scale(view.factor.clone().ok_or(HubError::UnknownTerm(at))?)
                }
                IrKind::Real(RealKind::Compare(comparison)) => {
                    Operation::Comparison(match comparison {
                        RealComparison::Le => Relation::LessEqual,
                        RealComparison::Lt => Relation::Less,
                        RealComparison::Ge => Relation::GreaterEqual,
                        RealComparison::Gt => Relation::Greater,
                    })
                }
                IrKind::Ground(Operator::Equal | Operator::Distinct) => {
                    if arguments.len() != 2
                        || arguments
                            .iter()
                            .any(|id| source.get(id).is_none_or(|view| view.sort != real))
                    {
                        return Err(HubError::UnknownTerm(at));
                    }
                    Operation::Comparison(if view.kind == IrKind::Ground(Operator::Equal) {
                        Relation::Equal
                    } else {
                        Relation::Distinct
                    })
                }
                IrKind::Ground(Operator::Ite) if view.sort == real => {
                    let condition = source
                        .get(&arguments[0])
                        .ok_or(HubError::UnknownTerm(arguments[0]))?;
                    let branch = match condition.kind {
                        IrKind::Ground(Operator::BoolConst(value)) => {
                            arguments[if value { 1 } else { 2 }]
                        }
                        _ if arguments[1] == arguments[2] => arguments[1],
                        _ => return Err(HubError::UnknownTerm(at)),
                    };
                    arguments = vec![branch];
                    Operation::Branch
                }
                _ => return Err(HubError::UnknownTerm(at)),
            };
            pending.push((at, Some((operation, arguments.clone()))));
            for &argument in arguments.iter().rev() {
                if !cache.contains_key(&argument) {
                    pending.push((argument, None));
                }
            }
            continue;
        };
        let term = |id: IrId| match cache.get(&id) {
            Some(Form::Term(term)) => Ok(term.clone()),
            _ => Err(HubError::UnknownTerm(id)),
        };
        let form = match operation {
            Operation::Constant(value) => Form::Term(Expression {
                terms: Vec::new(),
                constant: value,
            }),
            Operation::Variable(index) => Form::Term(Expression {
                terms: vec![(index, rational(1))],
                constant: rational(0),
            }),
            Operation::Sum => {
                let terms: Result<Vec<_>, _> = arguments.iter().map(|&id| term(id)).collect();
                Form::Term(sum_expressions(&terms?))
            }
            Operation::Difference => Form::Term(sum_expressions(&[
                term(arguments[0])?,
                scale_expression(&term(arguments[1])?, &rational(-1)),
            ])),
            Operation::Scale(factor) => Form::Term(scale_expression(&term(arguments[0])?, &factor)),
            Operation::Comparison(relation) => {
                Form::Atom(term(arguments[0])?, relation, term(arguments[1])?)
            }
            Operation::Branch => Form::Term(term(arguments[0])?),
        };
        cache.insert(at, form);
    }
    Ok(())
}

fn rational(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

fn sum_expressions(expressions: &[Expression]) -> Expression {
    let mut terms = BTreeMap::<u32, ExactRational>::new();
    let mut constant = rational(0);
    for expression in expressions {
        constant = constant.add(&expression.constant);
        for (variable, coefficient) in &expression.terms {
            let sum = terms.get(variable).unwrap_or(&rational(0)).add(coefficient);
            if sum == rational(0) {
                terms.remove(variable);
            } else {
                terms.insert(*variable, sum);
            }
        }
    }
    Expression {
        terms: terms.into_iter().collect(),
        constant,
    }
}

fn scale_expression(expression: &Expression, factor: &ExactRational) -> Expression {
    Expression {
        terms: expression
            .terms
            .iter()
            .filter_map(|(variable, coefficient)| {
                let coefficient = coefficient.mul(factor);
                (coefficient != rational(0)).then_some((*variable, coefficient))
            })
            .collect(),
        constant: expression.constant.mul(factor),
    }
}

fn comparison(
    input: &Input,
    kind: AtomKind,
) -> Result<(Expression, Relation, Expression), HubError> {
    match kind {
        AtomKind::Boolean(node) => match affine_form(input, node)? {
            Form::Atom(left, relation, right) => Ok((left, relation, right)),
            Form::Term(_) => Err(HubError::UnknownTerm(node)),
        },
        AtomKind::Equality(left, right) => {
            match (affine_form(input, left)?, affine_form(input, right)?) {
                (Form::Term(left), Form::Term(right)) => Ok((left, Relation::Equal, right)),
                _ => Err(HubError::UnknownTerm(left)),
            }
        }
    }
}

pub(super) fn form_term(expression: Expression) -> Form {
    Form::Term(expression)
}

pub(super) fn form_atom(left: Expression, relation: Relation, right: Expression) -> Form {
    Form::Atom(left, relation, right)
}

#[derive(Default, Debug)]
struct Cost {
    checks: usize,
    pivots: usize,
    conflicts: usize,
    accepted: usize,
    splits: usize,
    branches: usize,
    disequality: usize,
    bound_clauses: usize,
    checked_clauses: usize,
    budget: usize,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Binding {
    local: Literal,
    physical: Lit,
}

pub(super) struct LraPlugin {
    id: PluginId,
    input: Rc<Input>,
    solver: Box<AtomSolver>,
    pub(super) prepared: FxHashMap<AtomId, Literal>,
    bindings: FxHashMap<AtomId, Binding>,
    physical: BTreeMap<u32, Lit>,
    /// The bound atoms and the local atoms given a physical literal, each in the order it
    /// first was: the checked certificates read only the ones added since their last call.
    binding_order: Vec<AtomId>,
    physical_order: Vec<u32>,
    terms: FxHashMap<IrId, Expression>,
    real_nodes: FxHashSet<NodeId>,
    incomplete: Option<IncompleteKind>,
    interrupted: Option<IncompleteKind>,
    solve_control: Option<Rc<crate::check_control::CheckControl>>,
    marks: Vec<Option<IncompleteKind>>,
    emitted_splits: BTreeSet<Vec<Literal>>,
    pivot_budget: usize,
    attempt_pivot_budget: Option<usize>,
    model_phases: bool,
    cost: Cost,
    calls: [std::cell::Cell<usize>; 11],
    checked: Option<Box<checked::Certificates>>,
    pub(in crate::engine::theory) propagation: Option<Box<propagation::BoundPropagation>>,
    #[cfg(not(feature = "certify"))]
    path_reasons: Vec<Vec<Lit>>,
    #[cfg(not(feature = "certify"))]
    path_marks: Vec<usize>,
    dynamic_atoms: bool,
    model_suggestions: Option<combination::Suggestions>,
    suggestion_turn: bool,
    integer_mode: bool,
    integer_patching: bool,
    integer_flags: Vec<bool>,
    integer_bounds: Option<super::lia::DirectBounds>,
    integer_records: BTreeMap<u32, super::lia::IntegerAtom>,
    combination_splits: Vec<(Literal, Literal)>,
    branch_remaining: usize,
    confirmed: bool,
    /// The integral point the integer lane confirmed: a point it checked against every asserted
    /// literal, or the solver's own integral model; published instead of rebuilding the solver's
    /// model while the check it was found in stays confirmed.
    integer_point: Option<Model>,
    /// The asserted literal the last rounded relaxation point broke; the next rounding checks it first.
    rounding_violation: Option<crate::engine::lra::atoms::Literal>,
    /// The draws that choose a split when no fractional integer variable has both bounds.
    split_draws: super::lia::SplitDraws,
    /// The clauses of integer cut conflicts, by explanation key below `CUT_REASON_BIT`.
    cut_reasons: Vec<Vec<crate::engine::lra::atoms::Literal>>,
    bound_pairs: BTreeSet<(u32, u32)>,
    split_admissions: Vec<(u32, u32, u8)>,
    fresh_forms: FreshForms,
    synthetic_base: Option<AtomId>,
    synthetic_next: u32,
    synthetic_kind: AtomKind,
}

/// The census's fresh atoms by normalized form, read in census order only as far as a lookup
/// needs: each form and its complement map to the first fresh atom that has it.
#[derive(Default)]
struct FreshForms {
    read: usize,
    first: BTreeMap<Normalized, (usize, bool)>,
}

impl FreshForms {
    /// The position of the first fresh atom whose normalized form is `target`, or whose
    /// complement is, and whether its own form is `target`.
    fn find(
        &mut self,
        input: &Input,
        variables: u32,
        target: &Normalized,
    ) -> Option<(usize, bool)> {
        while !self.first.contains_key(target) && self.read < input.fresh.len() {
            let (left, relation, right) = comparison(input, input.fresh[self.read].1).unwrap();
            let normalized = normalize(&left, relation, &right, variables).unwrap();
            let complement = normalized.complement();
            self.first.entry(normalized).or_insert((self.read, true));
            self.first.entry(complement).or_insert((self.read, false));
            self.read += 1;
        }
        self.first.get(target).copied()
    }
}

impl LraPlugin {
    pub(super) fn assertion_count(&self) -> usize {
        self.solver.assertion_order().len()
    }

    pub(super) fn model_phases_enabled(&self) -> bool {
        self.model_phases
    }

    pub(super) fn preferred_phase(&self, atom: AtomId) -> Option<bool> {
        if !self.model_phases {
            return None;
        }
        let binding = self.bindings.get(&atom)?;
        self.solver
            .preferred_phase(binding.local)
            .map(|phase| phase != binding.physical.is_negated())
    }

    fn physical(&self, literal: Literal) -> Lit {
        let positive = self.physical[&literal.atom()];
        if literal.positive() {
            positive
        } else {
            !positive
        }
    }

    pub(super) fn levels(&self) -> usize {
        self.solver.levels()
    }

    /// The point a satisfiable check publishes: the integer lane's checked integral point when
    /// the confirmed check found one, otherwise the solver's model.
    pub(super) fn point(&self) -> Result<Model, crate::engine::lra::atoms::solver::Error> {
        match &self.integer_point {
            Some(point) if self.confirmed => Ok(point.clone()),
            _ => self.solver.model(),
        }
    }

    fn called(&self, call: usize) {
        self.calls[call].set(self.calls[call].get() + 1);
    }

    fn bind(&mut self, view: AtomView, local: Literal) -> Result<(), HubError> {
        let binding = Binding {
            local,
            physical: view.lit,
        };
        if let Some(previous) = self.bindings.get(&view.id) {
            if *previous != binding {
                return Err(HubError::AtomIdentityConflict(view.id));
            }
            return Ok(());
        }
        let positive = if local.positive() {
            view.lit
        } else {
            !view.lit
        };
        if self
            .physical
            .get(&local.atom())
            .is_some_and(|held| *held != positive)
        {
            return Err(HubError::LocalAtomIdentityConflict(view.lit));
        }
        let added = self.physical.insert(local.atom(), positive).is_none();
        self.bindings.insert(view.id, binding);
        if added {
            self.physical_order.push(local.atom());
        }
        self.binding_order.push(view.id);
        Ok(())
    }

    fn bind_split(&mut self, local: Literal, cx: &mut PluginCtx<'_, '_>) {
        if self.checked.is_none() && self.dynamic_atoms {
            self.alloc_physical(local, cx);
            return;
        }
        if self.physical.contains_key(&local.atom()) {
            return;
        }
        let target = self.solver.table().normalized(local).unwrap();
        let variables = self.solver.table().problem_variables();
        let (position, same) = self
            .fresh_forms
            .find(&self.input, variables, &target)
            .expect("strict split node belongs to the prepared census");
        let (id, kind) = self.input.fresh[position];
        let typed = if same { local } else { local.complement() };
        let guard = cx.global_guard().unwrap();
        let variable = cx.new_atom(Some(guard)).unwrap();
        let physical = variable.lit(!typed.positive());
        let view = AtomView {
            id,
            kind,
            lit: physical,
            owner: self.id,
        };
        self.bind(view, typed).unwrap();
        cx.bind_fresh_atom(view);
    }

    fn validate_split(&self, clause: &[Literal]) {
        assert_eq!(clause.len(), 3);
        let normalized: Vec<_> = clause
            .iter()
            .map(|lit| self.solver.table().normalized(*lit).unwrap())
            .collect();
        assert_eq!(normalized[0].relation, Relation::Less);
        assert_eq!(normalized[1].relation, Relation::Greater);
        assert_eq!(normalized[2].relation, Relation::Equal);
        for atom in &normalized[1..] {
            assert_eq!(atom.terms, normalized[0].terms);
            assert_eq!(atom.value, normalized[0].value);
        }
    }
}

impl TheoryPlugin for LraPlugin {
    fn id(&self) -> PluginId {
        self.called(0);
        self.id
    }

    fn internalize_atom(
        &mut self,
        atom: AtomView,
        cx: &mut PluginBuildCtx,
    ) -> Result<AtomInterest, HubError> {
        self.called(1);
        assert_eq!(cx.plugin(), self.id);
        let input = cx
            .arithmetic
            .as_ref()
            .expect("arithmetic term data bound before internalization");
        assert!(Rc::ptr_eq(input, &self.input));
        let local = match self.prepared.get(&atom.id) {
            Some(&prepared) => prepared,
            None => {
                let (left, relation, right) = comparison(input, atom.kind)?;
                self.solver
                    .intern(&left, relation, &right)
                    .expect("rows prepared before search")
            }
        };
        self.bind(atom, local)?;
        Ok(AtomInterest::Observe)
    }

    fn internalize_shared_term(
        &mut self,
        term: SharedTermView,
        cx: &mut PluginBuildCtx,
    ) -> Result<(), HubError> {
        self.called(2);
        assert_eq!(cx.plugin(), self.id);
        assert!(cx.shared_terms.contains(&term));
        if term.sort != self.input.real {
            return Ok(());
        }
        let Form::Term(expression) = affine_form(cx.arithmetic.as_ref().unwrap(), term.id)? else {
            return Err(HubError::UnknownTerm(term.id));
        };
        self.terms.insert(term.id, expression);
        self.real_nodes.insert(term.node);
        Ok(())
    }

    fn assert_fact(&mut self, atom: AtomId, value: bool, cx: &mut PluginCtx<'_, '_>) {
        self.called(3);
        self.bind_solve_control(cx);
        self.confirmed = false;
        assert_eq!(self.levels(), usize::try_from(cx.level()).unwrap());
        if self.interrupted.is_some() {
            return;
        }
        let binding = self.bindings[&atom];
        let true_atom = value != binding.physical.is_negated();
        let literal = if true_atom {
            binding.local
        } else {
            binding.local.complement()
        };
        let previous = self.solver.assertion_order().len();
        self.solver.assert(literal).unwrap();
        if self.solver.assertion_order().len() != previous {
            if let Some(bounds) = &mut self.integer_bounds {
                bounds.assert(self.solver.table(), literal);
            }
        }
    }

    fn on_merge(&mut self, event: MergeEvent, _cx: &mut PluginCtx<'_, '_>) {
        self.called(4);
        if self.real_nodes.contains(&event.left) || self.real_nodes.contains(&event.right) {
            self.incomplete = Some(IncompleteKind::RealMerge);
        }
    }

    fn on_disequality(&mut self, event: DisequalityEvent, _cx: &mut PluginCtx<'_, '_>) {
        self.called(5);
        if self.real_nodes.contains(&event.left) || self.real_nodes.contains(&event.right) {
            self.incomplete = Some(IncompleteKind::RealDisequality);
        }
    }

    fn check(&mut self, effort: CheckEffort, cx: &mut PluginCtx<'_, '_>) -> PluginCheck {
        self.called(6);
        self.bind_solve_control(cx);
        self.confirmed = false;
        assert_eq!(self.levels(), usize::try_from(cx.level()).unwrap());
        if let Some(kind) = self.interrupted {
            return PluginCheck::Incomplete(kind);
        }
        if let Some(kind) = self.incomplete {
            return PluginCheck::Incomplete(kind);
        }
        if self
            .checked
            .as_ref()
            .is_some_and(|checked| checked.recovery.is_some())
        {
            let mut checked = self.checked.take().unwrap();
            let replayed = checked.replay_splits(self, cx);
            self.checked = Some(checked);
            match replayed {
                Ok(true) => return PluginCheck::Progress,
                Ok(false) => {}
                Err(reason) => return self.certificate_stop(reason),
            }
        }
        self.cost.checks += 1;
        let test = if effort == CheckEffort::Final {
            DisequalityTest::Model
        } else {
            DisequalityTest::SplitOnly
        };
        let pivot_budget = self
            .attempt_pivot_budget
            .map_or(self.pivot_budget, |limit| {
                self.pivot_budget
                    .min(limit.saturating_sub(self.cost.pivots))
            });
        let result = self
            .solver
            .check_with(cx.check_control(), pivot_budget, test)
            .unwrap();
        self.cost.pivots += self.solver.pivots();
        match result {
            Check::Feasible => self.finish_feasible(effort, cx),
            Check::Conflict { key, explanation } => {
                if self.propagation.is_some() {
                    assert!(key < propagation::REASON_TAG);
                }
                #[cfg(test)]
                if !self.certified() {
                    self.recheck_unchecked_conflict(&explanation);
                }
                assert_eq!(self.solver.explain(key).unwrap(), &explanation);
                let clause: Vec<_> = explanation
                    .clause
                    .iter()
                    .map(|lit| self.physical(*lit))
                    .collect();
                if let Some(mut checked) = self.checked.take() {
                    let result = checked.conflict(self, &explanation, ExplanationKey(key), &clause);
                    self.checked = Some(checked);
                    if let Err(reason) = result {
                        return self.certificate_stop(reason);
                    }
                }
                let key = ExplanationKey(key);
                let mut explained = Vec::new();
                self.explain(key, &mut explained);
                assert_eq!(explained, clause);
                self.cost.conflicts += 1;
                self.cost.accepted += 1;
                cx.conflict_with_key(key, &clause);
                PluginCheck::Progress
            }
            Check::SplitNeeded { clause } => {
                match self.repair_difference_model(cx.check_control()) {
                    Ok(true) => return self.finish_feasible(effort, cx),
                    Ok(false) => {}
                    Err(reason) => return self.certificate_stop(reason),
                }
                self.validate_split(&clause);
                if !self.emitted_splits.insert(clause.clone()) {
                    return if effort == CheckEffort::Final {
                        PluginCheck::Incomplete(IncompleteKind::LraUnresolvedSplit)
                    } else {
                        PluginCheck::Done
                    };
                }
                if self.integer_mode && self.integer_records.contains_key(&clause[2].complement().0)
                {
                    self.cost.splits += 1;
                    if let Err(reason) = self.lia_trichotomy(&clause, cx) {
                        self.emitted_splits.remove(&clause);
                        return self.certificate_stop(reason);
                    }
                    return PluginCheck::Progress;
                }
                for &literal in &clause {
                    self.bind_split(literal, cx);
                }
                let physical: Vec<_> = clause.iter().map(|lit| self.physical(*lit)).collect();
                if let Some(mut checked) = self.checked.take() {
                    let result = checked.split(self, &clause, &physical);
                    self.checked = Some(checked);
                    if let Err(reason) = result {
                        self.emitted_splits.remove(&clause);
                        return self.certificate_stop(reason);
                    }
                }
                let guard = cx.global_guard().unwrap();
                cx.add_guarded_clause(Some(guard), &physical).unwrap();
                self.cost.splits += 1;
                if let Err(reason) = self.lia_trichotomy(&clause, cx) {
                    return self.certificate_stop(reason);
                }
                PluginCheck::Progress
            }
            Check::DifferenceIncomplete(reason) => self.difference_incomplete(reason),
            Check::Stopped(reason) => {
                let kind = IncompleteKind::LraStopped(reason);
                self.interrupted = Some(kind);
                PluginCheck::Incomplete(kind)
            }
            Check::Incomplete { pivot_budget } => {
                let kind = IncompleteKind::LraPivotBudget { pivot_budget };
                self.interrupted = Some(kind);
                PluginCheck::Incomplete(kind)
            }
        }
    }

    fn explain(&mut self, reason: ExplanationKey, out: &mut Vec<Lit>) {
        self.called(7);
        if let Some(propagation) = self.propagation.as_ref() {
            if propagation::is_propagation_key(reason) {
                propagation.explain(reason, out);
                return;
            }
        }
        #[cfg(not(feature = "certify"))]
        if self.explain_difference(reason, out) {
            return;
        }
        if let Some(clause) = self.cut_reason(reason) {
            out.extend(clause.iter().map(|literal| self.physical(*literal)));
            return;
        }
        let explanation = self.solver.explain(reason.0).unwrap();
        out.extend(
            explanation
                .clause
                .iter()
                .map(|literal| self.physical(*literal)),
        );
    }

    fn value(&self, term: IrId) -> Option<TheoryValue> {
        self.called(8);
        if self.incomplete.is_some() || self.interrupted.is_some() {
            return None;
        }
        if self.integer_mode && !self.confirmed {
            return None;
        }
        let expression = self.terms.get(&term)?;
        // Model readout asks once per term: the confirmed point is borrowed, not rebuilt.
        let rebuilt;
        let model = match &self.integer_point {
            Some(point) if self.confirmed => point,
            _ => {
                rebuilt = self.point().ok()?;
                &rebuilt
            }
        };
        Some(TheoryValue {
            sort: self.input.real,
            kind: TheoryValueKind::Real(model.evaluate(expression).unwrap()),
        })
    }

    fn push_level(&mut self) {
        self.called(9);
        if let Some(propagation) = self.propagation.as_mut() {
            propagation.push();
        }
        #[cfg(not(feature = "certify"))]
        self.push_difference_level();
        self.marks.push(self.incomplete);
        self.solver.push();
        if let Some(bounds) = &mut self.integer_bounds {
            bounds.push();
        }
        assert_eq!(self.marks.len(), self.levels());
    }

    fn pop_levels(&mut self, levels: u32) {
        self.called(10);
        let count = usize::try_from(levels).unwrap();
        if count != 0 {
            #[cfg(not(feature = "certify"))]
            self.pop_difference_levels(count);
            self.incomplete = self.marks[self.marks.len() - count];
            self.marks.truncate(self.marks.len() - count);
        }
        self.solver.pop(levels).unwrap();
        if let Some(propagation) = self.propagation.as_mut() {
            propagation.pop(count, self.solver.assertion_order().len());
        }
        if let Some(bounds) = &mut self.integer_bounds {
            bounds.pop(levels);
        }
        assert_eq!(self.marks.len(), self.levels());
        self.confirmed = false;
    }
}

impl LraPlugin {
    pub(super) fn atom_count(&self) -> usize {
        self.solver.table().atom_count()
    }

    pub(super) fn physical_input_atom(&self, atom: AtomId) -> Lit {
        self.physical(self.prepared[&atom])
    }
}

#[cfg(test)]
mod tests;

pub(crate) mod original;

mod script;

mod checked;

pub(in crate::engine::theory) mod propagation;

#[cfg(all(test, feature = "certify"))]
pub(crate) fn inclusive_propagation_endpoint_for_test() -> impl Drop {
    propagation::test_fault::inclusive_endpoint()
}

mod integer;
mod integer_combinations;

impl LraPlugin {
    pub(super) fn theory_witness_record_for_clause(
        &self,
        clause: &[Lit],
    ) -> Option<crate::engine::theory::TheoryWitnessRecord> {
        let record = self
            .checked
            .as_ref()
            .and_then(|checked| checked.witness_record(clause));
        record
    }

    /// Whether a certificate checks this plugin's conflicts.
    fn certified(&self) -> bool {
        self.checked.is_some()
    }
}

#[cfg(test)]
impl LraPlugin {
    /// The independent Farkas cross-check of a conflict no certificate checks:
    /// a test oracle, run only while the test-recompute switch is off.
    fn recheck_unchecked_conflict(
        &self,
        explanation: &crate::engine::lra::atoms::solver::Explanation,
    ) {
        if crate::engine::recompute_switch::gate_farkas_recheck() {
            assert!(
                crate::engine::lra::atoms::tests::accepts(&self.solver, explanation),
                "arithmetic conflict fails independent Farkas check"
            );
        }
    }
}

pub(crate) mod pipeline;

pub(crate) mod graph;

pub(crate) mod join;

#[cfg(test)]
mod protocol_tests;

pub(crate) mod integer_join;

pub(crate) mod problem;

pub(crate) mod combination;
mod runtime;

#[cfg(test)]
mod runtime_tests;

mod difference;
