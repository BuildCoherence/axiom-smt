//! The join: a lowered real problem into the solver's problem, then to a
//! decision on one route. The checked route admits
//! every step and conflict with the certifier; the uncertified route trusts
//! the solver's refutation. On both, a model counts only after the exact
//! evaluation of the original assertions.
//!
//! The lowered arena is the checked path's arena: its roots are the original
//! assertions the certifier admits every gate against and the evaluator
//! judges every model on. The arithmetic atoms (comparisons, real equalities,
//! binary real distincts) are linearized in one forward pass over the frozen
//! problem; every other Boolean node is one gate of the graph encoding.

use std::cell::RefCell;
use std::rc::Rc;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{
    AtomId, AtomKind, IrArena, IrId, IrKind, RealComparison, RealKind, RealProblem, RealSourceNode,
};
use crate::engine::lra::atoms::normalize::{Expression, Relation};
use crate::term::{Operator, Sort};

use super::graph::{BooleanGraph, Definition, Gate};
use super::original::DeclaredConstant;
use super::Input;

#[derive(Clone, Copy, Default)]
pub(crate) struct SearchPolicy {
    pub(crate) first_attempt_allowance: Option<usize>,
    pub(crate) model_phases: bool,
    pub(crate) bound_propagation: bool,
    /// A model-phase search still selects the checked difference graph when the atoms' profile admits it.
    pub(crate) difference_graph: bool,
    /// Disequalities split only once the model takes their excluded value: a search for models, whose refutations
    /// come later.
    pub(crate) lazy_disequalities: bool,
}

impl SearchPolicy {
    pub(super) fn first_search(self, pivots: Option<usize>) -> super::runtime::Search {
        #[cfg(test)]
        policy_test::first(self);
        if self.model_phases && self.difference_graph {
            super::runtime::Search::DifferenceModelPhases(pivots)
        } else if self.model_phases {
            super::runtime::Search::ModelPhases(pivots)
        } else {
            super::runtime::Search::LeastFill(pivots)
        }
    }
}

/// Wider input forms allow fewer pivots before fresh first-eligible search.
/// Count both sides without normalizing or allocating another expression.
fn first_attempt_pivots<'a>(
    forms: impl Iterator<Item = &'a super::Form>,
    allowance: Option<usize>,
) -> Option<usize> {
    allowance.map(|work| {
        let width = forms
            .map(|form| match form {
                super::Form::Term(term) => term.terms.len(),
                super::Form::Atom(left, _, right) => left.terms.len() + right.terms.len(),
            })
            .max()
            .unwrap_or(0)
            .max(1);
        (work / width).max(usize::from(work > 0))
    })
}

#[cfg(test)]
#[test]
fn first_attempt_allowance_scales_by_the_widest_form() {
    use super::Form;
    use crate::exact::{ExactInteger, ExactRational};
    let term = |width| Expression {
        terms: (0..width)
            .map(|id| (id, ExactRational::from_integer(ExactInteger::from(1))))
            .collect(),
        constant: ExactRational::from_integer(ExactInteger::from(0)),
    };
    let forms = [
        Form::Term(term(3)),
        Form::Atom(term(2), Relation::Less, term(4)),
    ];
    assert_eq!(first_attempt_pivots(forms.iter(), None), None);
    assert_eq!(first_attempt_pivots(forms.iter(), Some(0)), Some(0));
    assert_eq!(first_attempt_pivots(forms.iter(), Some(1)), Some(1));
    assert_eq!(first_attempt_pivots(forms.iter(), Some(60)), Some(10));
    assert_eq!(first_attempt_pivots(forms[..1].iter(), Some(60)), Some(20));
    assert_eq!(first_attempt_pivots([].iter(), Some(60)), Some(60));
    assert_eq!(
        first_attempt_pivots([Form::Term(term(0))].iter(), Some(60)),
        Some(60)
    );
}

/// The typed decision for one file.
#[derive(Debug)]
pub(crate) enum Decision {
    /// The evaluator accepted the model on the original assertions.
    CheckedSat,
    /// Every theory conflict was checked.
    CheckedUnsat,
    /// The uncertified route's refutation: no certificate checked it.
    UncertifiedUnsat,
    /// Search or evaluation ended without a conclusive, checked answer.
    Incomplete(String),
    /// A form the checked path does not build.
    Refused(String),
    /// The caller's stop control fired in the named phase.
    Stopped(Phase, StopReason),
    /// The model rejected the original assertions: a wrong model, never expected.
    Rejected(String),
}

/// The phases of one decision, in order; a stop in any of them is the one
/// `Stopped` outcome with the phase it stopped in.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Phase {
    /// The commands read and every term prepared.
    Reader,
    /// The prepared terms lowered and frozen.
    Lowering,
    /// The checked problem built, the originals captured, every gate and
    /// atom admitted.
    Setup,
    /// The search, its theory checks, and the refutation's conclusion.
    Solve,
    /// The model read back for the originals.
    Model,
    /// The originals evaluated on the model.
    Evaluation,
}

/// A declared constant of the lowered problem: its name, its node, and its
/// sort (real or Boolean).
pub(crate) struct Declared {
    pub(crate) name: String,
    pub(crate) node: IrId,
    pub(crate) real: bool,
}

/// A form of the lowered problem the checked path has no gate or atom for.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum JoinRefusal {
    NoReal,
    /// No assertion: nothing for the certifier to admit.
    NoAssertion,
    Unknown(IrId),
    UnknownVariable(IrId),
    Malformed(IrId),
    /// A real `ite` whose condition is not a constant and whose branches
    /// differ: not a linear term.
    RealIte(IrId),
    /// A real `distinct` of more than two operands: no arithmetic atom and
    /// no certifier gate holds it.
    NaryRealDistinct(IrId),
    /// A Boolean node of a kind or arity no certifier gate admits.
    Gate(IrId),
    /// The arena refused an atom it froze.
    Arena(IrId),
}

#[path = "join_forms.rs"]
mod forms;

use forms::{real_forms, relation, Forms, POLL_INTERVAL};

/// The checked problem built from the lowered arena: the graph, the atoms
/// with their forms, and the split companions of equalities and distincts.
pub(crate) struct Joined {
    pub(crate) graph: BooleanGraph,
    pub(crate) atoms: Vec<(AtomId, AtomKind)>,
    pub(crate) fresh: Vec<(AtomId, AtomKind)>,
    pub(super) forms: FxHashMap<IrId, super::Form>,
    /// The `ite` columns, in column order past the declared variables.
    pub(crate) ites: Vec<IrId>,
}

struct Builder<'a> {
    arena: &'a mut IrArena,
    source: FxHashMap<IrId, &'a RealSourceNode>,
    forms: Forms,
    real: Sort,
    joined: Joined,
    /// Each original atom's position in `atoms`: two nodes the arena interns
    /// as one atom share it.
    atom_positions: FxHashMap<AtomId, usize>,
    fresh_atoms: FxHashSet<AtomId>,
}

impl Builder<'_> {
    fn entry(&self, node: IrId) -> Result<&RealSourceNode, JoinRefusal> {
        self.source
            .get(&node)
            .copied()
            .ok_or(JoinRefusal::Unknown(node))
    }

    fn form(&self, node: IrId) -> Result<Expression, JoinRefusal> {
        match self.forms.get(&node) {
            Some(Ok(form)) => Ok(form.clone()),
            Some(Err(JoinRefusal::RealIte(at))) => Err(JoinRefusal::RealIte(*at)),
            Some(Err(JoinRefusal::UnknownVariable(at))) => Err(JoinRefusal::UnknownVariable(*at)),
            Some(Err(_)) => Err(JoinRefusal::Malformed(node)),
            None => Err(JoinRefusal::Unknown(node)),
        }
    }

    fn is_real(&self, node: IrId) -> Result<bool, JoinRefusal> {
        Ok(self.entry(node)?.sort == self.real)
    }

    /// One arithmetic atom: its forms, its atom id in the arena, and for an
    /// equality or a distinct the strict companions its split needs.
    fn atom(
        &mut self,
        node: IrId,
        left: IrId,
        relation: Relation,
        right: IrId,
    ) -> Result<usize, JoinRefusal> {
        use super::{form_atom, form_term};
        let left_form = self.form(left)?;
        let right_form = self.form(right)?;
        // A cancelled false equality has no nonzero coefficient with which
        // the checker can normalize its orientation. Keep its source atom.
        let shared_equality = relation == Relation::Equal
            && (left_form.terms != right_form.terms || left_form.constant == right_form.constant);
        let (id, kind) = if shared_equality {
            let id = self
                .arena
                .intern_equality_atom(left, right)
                .map_err(|_| JoinRefusal::Arena(node))?;
            self.joined.forms.insert(left, form_term(left_form.clone()));
            self.joined
                .forms
                .insert(right, form_term(right_form.clone()));
            (id, AtomKind::Equality(left, right))
        } else {
            let id = self
                .arena
                .intern_boolean_atom(node)
                .map_err(|_| JoinRefusal::Arena(node))?;
            self.joined.forms.insert(
                node,
                form_atom(left_form.clone(), relation, right_form.clone()),
            );
            (id, AtomKind::Boolean(node))
        };
        if let Some(&index) = self.atom_positions.get(&id) {
            return Ok(index);
        }
        let index = self.joined.atoms.len();
        self.joined.atoms.push((id, kind));
        self.atom_positions.insert(id, index);
        if matches!(relation, Relation::Equal | Relation::Distinct) {
            for (comparison, strict) in [
                (RealComparison::Lt, Relation::Less),
                (RealComparison::Gt, Relation::Greater),
            ] {
                let companion = self
                    .arena
                    .intern_real_compare(comparison, left, right)
                    .map_err(|_| JoinRefusal::Arena(node))?;
                let id = self
                    .arena
                    .intern_boolean_atom(companion)
                    .map_err(|_| JoinRefusal::Arena(node))?;
                self.joined.forms.insert(
                    companion,
                    form_atom(left_form.clone(), strict, right_form.clone()),
                );
                if self.fresh_atoms.insert(id) {
                    self.joined.fresh.push((id, AtomKind::Boolean(companion)));
                }
            }
        }
        Ok(index)
    }

    /// The gate of one Boolean node whose Boolean arguments already have
    /// graph positions.
    fn gate(
        &mut self,
        node: IrId,
        positions: &FxHashMap<IrId, usize>,
    ) -> Result<Gate, JoinRefusal> {
        let (kind, arguments) = {
            let entry = self.entry(node)?;
            (entry.kind, entry.arguments.to_vec())
        };
        let at = |index: usize| -> Result<usize, JoinRefusal> {
            positions
                .get(&arguments[index])
                .copied()
                .ok_or(JoinRefusal::Unknown(arguments[index]))
        };
        let binary = arguments.len() == 2;
        Ok(match kind {
            IrKind::Real(RealKind::Compare(comparison)) => {
                Gate::Atom(self.atom(node, arguments[0], relation(comparison), arguments[1])?)
            }
            IrKind::Ground(Operator::Equal) if binary && self.is_real(arguments[0])? => {
                Gate::Atom(self.atom(node, arguments[0], Relation::Equal, arguments[1])?)
            }
            IrKind::Ground(Operator::Distinct) if binary && self.is_real(arguments[0])? => {
                Gate::Atom(self.atom(node, arguments[0], Relation::Distinct, arguments[1])?)
            }
            IrKind::Ground(Operator::Distinct) if self.is_real(arguments[0])? => {
                return Err(JoinRefusal::NaryRealDistinct(node))
            }
            IrKind::Ground(Operator::Equal) if binary => Gate::Equal(at(0)?, at(1)?),
            IrKind::Ground(Operator::Distinct) if binary => Gate::Distinct(at(0)?, at(1)?),
            IrKind::Ground(Operator::Ite) if arguments.len() == 3 => {
                Gate::Ite(at(0)?, at(1)?, at(2)?)
            }
            IrKind::Ground(Operator::Apply(_)) if arguments.is_empty() => Gate::Variable,
            IrKind::Ground(Operator::BoolConst(value)) => Gate::Constant(value),
            IrKind::Ground(Operator::Not) if arguments.len() == 1 => Gate::Not(at(0)?),
            IrKind::Ground(Operator::And) => {
                Gate::And((0..arguments.len()).map(at).collect::<Result<_, _>>()?)
            }
            IrKind::Ground(Operator::Or) => {
                Gate::Or((0..arguments.len()).map(at).collect::<Result<_, _>>()?)
            }
            IrKind::Ground(Operator::Implies) if binary => Gate::Implies(at(0)?, at(1)?),
            IrKind::Ground(Operator::Xor) if binary => Gate::Xor(at(0)?, at(1)?),
            _ => return Err(JoinRefusal::Gate(node)),
        })
    }

    /// The Boolean arguments a node's gate reads; an atom reads none.
    fn boolean_arguments(&self, node: IrId) -> Result<Vec<IrId>, JoinRefusal> {
        let entry = self.entry(node)?;
        Ok(match entry.kind {
            IrKind::Real(RealKind::Compare(_)) => Vec::new(),
            IrKind::Ground(Operator::Equal | Operator::Distinct)
                if entry.arguments.first().map(|&first| self.is_real(first)) == Some(Ok(true)) =>
            {
                Vec::new()
            }
            _ => entry.arguments.to_vec(),
        })
    }

    /// The graph in dependency order: a post-order walk on an explicit stack
    /// from every root, each Boolean node one position; then each `ite`
    /// column's condition and its four defining inequalities.
    fn graph(
        &mut self,
        roots: &[IrId],
        control: &CheckControl,
    ) -> Result<Result<(), JoinRefusal>, StopReason> {
        let mut positions = FxHashMap::<IrId, usize>::default();
        let mut work = 0usize;
        for &root in roots {
            match self.visit(root, &mut positions, &mut work, control)? {
                Ok(position) => self.joined.graph.assertions.push(position),
                Err(refusal) => return Ok(Err(refusal)),
            }
        }
        for ite in self.joined.ites.clone() {
            control.poll()?;
            let arguments = match self.entry(ite) {
                Ok(entry) => entry.arguments.to_vec(),
                Err(refusal) => return Ok(Err(refusal)),
            };
            let condition = match self.visit(arguments[0], &mut positions, &mut work, control)? {
                Ok(position) => position,
                Err(refusal) => return Ok(Err(refusal)),
            };
            if let Err(refusal) = self.definitions(ite, condition, &arguments) {
                return Ok(Err(refusal));
            }
        }
        Ok(Ok(()))
    }

    /// One Boolean node and everything under it, its graph position.
    fn visit(
        &mut self,
        root: IrId,
        positions: &mut FxHashMap<IrId, usize>,
        work: &mut usize,
        control: &CheckControl,
    ) -> Result<Result<usize, JoinRefusal>, StopReason> {
        let mut pending = vec![(root, false)];
        while let Some((node, ready)) = pending.pop() {
            if work.is_multiple_of(POLL_INTERVAL) {
                control.poll()?;
            }
            *work += 1;
            if positions.contains_key(&node) {
                continue;
            }
            if !ready {
                pending.push((node, true));
                let arguments = match self.boolean_arguments(node) {
                    Ok(arguments) => arguments,
                    Err(refusal) => return Ok(Err(refusal)),
                };
                pending.extend(arguments.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let gate = match self.gate(node, positions) {
                Ok(gate) => gate,
                Err(refusal) => return Ok(Err(refusal)),
            };
            positions.insert(node, self.joined.graph.nodes.len());
            self.joined.graph.nodes.push((node, gate));
        }
        Ok(Ok(positions[&root]))
    }

    /// The four defining inequalities of one `ite` column `d`:
    /// `d <= a` and `d >= a` under the condition, `d <= b` and `d >= b`
    /// under its negation, each an atom the certifier sources from the node.
    fn definitions(
        &mut self,
        ite: IrId,
        condition: usize,
        arguments: &[IrId],
    ) -> Result<(), JoinRefusal> {
        use super::{form_atom, form_term};
        let column = self.form(ite)?;
        self.joined.forms.insert(ite, form_term(column.clone()));
        for (branch, selected) in [(true, arguments[1]), (false, arguments[2])] {
            let selected_form = self.form(selected)?;
            for (comparison, relation) in [
                (RealComparison::Le, Relation::LessEqual),
                (RealComparison::Ge, Relation::GreaterEqual),
            ] {
                let node = self
                    .arena
                    .intern_real_compare(comparison, ite, selected)
                    .map_err(|_| JoinRefusal::Arena(ite))?;
                let atom = self
                    .arena
                    .intern_boolean_atom(node)
                    .map_err(|_| JoinRefusal::Arena(ite))?;
                self.joined.forms.insert(
                    node,
                    form_atom(column.clone(), relation, selected_form.clone()),
                );
                if !self.atom_positions.contains_key(&atom) {
                    self.atom_positions.insert(atom, self.joined.atoms.len());
                    self.joined.atoms.push((atom, AtomKind::Boolean(node)));
                }
                self.joined.graph.definitions.push(Definition {
                    ite,
                    condition,
                    branch,
                    relation,
                    atom,
                });
            }
        }
        Ok(())
    }
}

/// The graph and the atoms of the lowered problem: the real forms in one
/// forward pass, then the Boolean graph from the roots.
pub(crate) fn join(
    arena: &mut IrArena,
    roots: &[IrId],
    indices: &FxHashMap<IrId, u32>,
    frozen: &RealProblem,
    control: &CheckControl,
) -> Result<Result<Joined, JoinRefusal>, StopReason> {
    let real = match arena.real_sort() {
        Some(real) => real,
        None => return Ok(Err(JoinRefusal::NoReal)),
    };
    let (forms, ites) = real_forms(frozen, real, indices, control)?;
    let mut builder = Builder {
        arena,
        source: frozen.nodes().iter().map(|node| (node.id, node)).collect(),
        forms,
        real,
        joined: Joined {
            graph: BooleanGraph::default(),
            atoms: Vec::new(),
            fresh: Vec::new(),
            forms: FxHashMap::default(),
            ites,
        },
        atom_positions: FxHashMap::default(),
        fresh_atoms: FxHashSet::default(),
    };
    if let Err(refusal) = builder.graph(roots, control)? {
        return Ok(Err(refusal));
    }
    let mut joined = builder.joined;
    // A companion that is also an original atom is bound as the original.
    let originals: FxHashSet<AtomId> = joined.atoms.iter().map(|&(id, _)| id).collect();
    joined.fresh.retain(|(id, _)| !originals.contains(id));
    Ok(Ok(joined))
}

/// The solver's problem built from the lowered arena: the input, whose real
/// variables are the `declared` real constants followed by the `ite`
/// columns in node order (as the certifier numbers its columns), every
/// declared constant, and the graph over the input's atoms.
pub(super) struct Built {
    pub(super) input: Rc<Input>,
    pub(super) declared: usize,
    pub(super) constants: Vec<DeclaredConstant>,
    pub(super) graph: BooleanGraph,
}

/// The lowered arena as the solver's problem; a form with no gate or atom
/// is a typed refusal, a stop is `Err` inside it.
pub(super) fn build(
    boolean: Sort,
    mut arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: &CheckControl,
) -> Result<Result<Built, StopReason>, JoinRefusal> {
    let real = arena.real_sort().ok_or(JoinRefusal::NoReal)?;
    let mut variables = Vec::new();
    let mut constants = Vec::new();
    for constant in declared {
        let sort = if constant.real {
            variables.push(constant.node);
            real
        } else {
            boolean
        };
        constants.push(DeclaredConstant {
            name: constant.name.clone(),
            node: constant.node,
            sort,
        });
    }
    let indices: FxHashMap<IrId, u32> = variables
        .iter()
        .enumerate()
        .map(|(index, &node)| (node, u32::try_from(index).expect("variable capacity")))
        .collect();
    let Joined {
        graph,
        atoms,
        fresh,
        forms,
        ites,
    } = match join(&mut arena, roots, &indices, frozen, control) {
        Ok(joined) => joined?,
        Err(reason) => return Ok(Err(reason)),
    };
    let declared = variables.len();
    variables.extend(ites);
    let boolean_nodes: Vec<IrId> = graph.nodes.iter().map(|&(node, _)| node).collect();
    // No real term is shared with another theory here: one shared term is
    // what the plugin's construction reads, where every variable as a shared
    // term costs the hub a scan of the shared terms per term.
    let terms = variables.first().copied().into_iter().collect();
    let input = Input::pure_real(
        RefCell::new(arena),
        real,
        boolean,
        variables,
        terms,
        forms,
        atoms,
        fresh,
        boolean_nodes,
    );
    Ok(Ok(Built {
        input: Rc::new(input),
        declared,
        constants,
        graph,
    }))
}

/// The certified decision: the lowered arena becomes the checked path's
/// arena, its roots the original assertions; a form with no gate or atom is
/// a typed refusal, a stop in any phase is `Stopped`.
pub(crate) fn check_lowered(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Decision, JoinRefusal> {
    checked::check_lowered_as(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        checked::Mode::Faithful,
    )
}

/// `check_lowered` with the model the originals were evaluated true on,
/// beside a `CheckedSat` decision.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_lowered_model(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    policy: SearchPolicy,
) -> Result<(Decision, Option<crate::certify::real_eval::RealModel>), JoinRefusal> {
    checked::check_lowered_as_model(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        checked::Mode::Faithful,
        policy,
    )
}

#[path = "join_checked.rs"]
mod checked;
#[cfg(feature = "certify")]
pub(crate) use checked::check_lowered_for_core;
pub(crate) use checked::check_lowered_refinement_model;
#[cfg(test)]
#[cfg(feature = "certify")]
pub(crate) use checked::{check_lowered_all_integer, check_lowered_columns_reversed};

#[path = "join_default.rs"]
mod default;
pub(crate) use default::check_lowered_default_model;
#[cfg(test)]
pub(crate) use default::{check_lowered_default_planted, Plant};

#[cfg(test)]
pub(crate) mod policy_test {
    use super::SearchPolicy;
    use std::cell::RefCell;

    #[derive(Clone, Copy, Debug)]
    pub(crate) struct Policy {
        pub(crate) bounded: bool,
        pub(crate) propagation: bool,
        pub(crate) model_phases: bool,
    }

    struct State {
        policies: Vec<Policy>,
        attempts: usize,
        before: Option<Box<dyn Fn()>>,
        optional_work: usize,
    }

    thread_local! {
        static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
    }

    pub(super) fn first(policy: SearchPolicy) {
        let before = STATE.with(|state| {
            let mut state = state.borrow_mut();
            let state = state.as_mut()?;
            state.policies.push(Policy {
                bounded: policy.first_attempt_allowance.is_some(),
                propagation: policy.bound_propagation,
                model_phases: policy.model_phases,
            });
            state.before.take()
        });
        if let Some(before) = before {
            before();
        }
    }

    pub(super) fn attempt() {
        STATE.with(|state| {
            if let Some(state) = state.borrow_mut().as_mut() {
                state.attempts += 1;
            }
        });
    }

    pub(crate) fn optional_work() -> usize {
        STATE.with(|state| {
            state
                .borrow()
                .as_ref()
                .map_or(16_000_000, |s| s.optional_work)
        })
    }

    pub(crate) fn record<T>(
        before: Option<Box<dyn Fn()>>,
        optional_work: usize,
        run: impl FnOnce() -> T,
    ) -> (T, Vec<Policy>, usize) {
        struct Restore(Option<State>);
        impl Drop for Restore {
            fn drop(&mut self) {
                STATE.with(|state| *state.borrow_mut() = self.0.take());
            }
        }
        let _restore = Restore(STATE.with(|state| {
            state.replace(Some(State {
                policies: Vec::new(),
                attempts: 0,
                before,
                optional_work,
            }))
        }));
        let result = run();
        STATE.with(|state| {
            let mut state = state.borrow_mut();
            let state = state.as_mut().unwrap();
            (result, std::mem::take(&mut state.policies), state.attempts)
        })
    }
}
