//! The entry to the Hub's integer path for callers outside the theory
//! module: a linear integer problem with its Boolean structure in; an
//! integral model, unsat, or the typed incompleteness out. The problem is
//! assembled as the arithmetic plugin takes it: one Real-sorted constant
//! per variable, every variable integer, one Boolean constant per atom and
//! the Boolean structure as clauses. A step of the assembly that fails is
//! the typed `Other`, never a panic.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use crate::certify::{TransientCertificateSink, TransientEvidence};
use crate::check_control::CheckControl;
use crate::engine::euf::FuncId;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{AtomId, AtomKind, IrArena};
use crate::engine::lit::{Lit, Var};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::certificate::{NoLrat, ProofPolicy};
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::engine::theory::hub::{Combined, TheoryHub};
use crate::engine::theory::lra::{form_atom, form_term, Input, LraPlugin};
use crate::engine::theory::plugin::{IncompleteKind, PluginId, PluginSlot};
use crate::engine::theory::{ENodeRole, TheoryValueKind};
use crate::exact::{ExactInteger, ExactRational};
use crate::session::Session;

/// The arithmetic plugin's slot in the one-plugin Hub.
const ID: PluginId = PluginId::new(1);

/// The integer path's certificate sink: it certifies nothing, and its
/// search propagates outside the section placed for the primary search.
struct UnplacedSink;

impl TransientCertificateSink for UnplacedSink {
    type Failure = std::convert::Infallible;
    const CHECK_TRANSIENT: bool = false;
    const PLACED_PROPAGATION: bool = false;

    fn check_transient(&mut self, _evidence: TransientEvidence) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl ProofPolicy for UnplacedSink {
    type ProofClauses = NoLrat;
}

/// One node of the problem's Boolean structure over its atoms; the
/// operands name earlier nodes.
#[derive(Clone, Copy, Debug)]
pub(crate) enum IntegerNode {
    Atom(u32),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
}

/// Integer variables `0..variables`, linear atoms over them, the
/// Boolean structure over the atoms, and the asserted nodes.
#[derive(Clone, Debug, Default)]
pub(crate) struct IntegerProblem {
    pub(crate) variables: u32,
    pub(crate) atoms: Vec<(Expression, Relation, Expression)>,
    pub(crate) nodes: Vec<IntegerNode>,
    pub(crate) assertions: Vec<usize>,
}

/// The entering-variable order for one integer model search.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum IntegerPolicy {
    #[default]
    LeastFill,
    FirstEligible,
}

/// Why the integer path gave no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IntegerIncomplete {
    BranchBudget,
    PivotBudget,
    Stopped,
    Other,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum IntegerOutcome {
    /// One value per variable, every assertion true.
    Model(Vec<ExactRational>),
    Unsat,
    Incomplete(IntegerIncomplete),
}

/// Solves the problem by branch and bound in the Hub's arithmetic
/// plugin, every variable integer, at most `branch_budget` branches.
pub(crate) fn solve_integer_problem(
    problem: &IntegerProblem,
    branch_budget: usize,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
) -> IntegerOutcome {
    let pivots = problem
        .nodes
        .len()
        .saturating_add(problem.atoms.len())
        .max(1);
    solve_growing(problem, branch_budget, policy, control, pivots)
}

fn solve_growing(
    problem: &IntegerProblem,
    branch_budget: usize,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
    mut pivots: usize,
) -> IntegerOutcome {
    let other = IntegerOutcome::Incomplete(IntegerIncomplete::Other);
    let Some(input) = input(problem, branch_budget) else {
        return other;
    };
    loop {
        let Some(mut solver) = solver(problem, input.clone(), policy, control.clone(), pivots)
        else {
            return other;
        };
        let outcome = match solver.solve(&[], &mut || control.poll().is_err()) {
            SolveResult::Sat => {
                return model_of(solver.theory(), &input).map_or(other, IntegerOutcome::Model)
            }
            SolveResult::Unsat => IntegerOutcome::Unsat,
            SolveResult::Unknown => IntegerOutcome::Incomplete(match solver.unknown_reason() {
                Some(SolveUnknown::Incomplete(reason)) => match reason.kind {
                    IncompleteKind::LiaBranchBudget { .. } => IntegerIncomplete::BranchBudget,
                    IncompleteKind::LraPivotBudget { .. } => IntegerIncomplete::PivotBudget,
                    IncompleteKind::LraStopped(_) => IntegerIncomplete::Stopped,
                    _ => IntegerIncomplete::Other,
                },
                Some(SolveUnknown::Stopped) => IntegerIncomplete::Stopped,
                _ => IntegerIncomplete::Other,
            }),
        };
        if outcome == IntegerOutcome::Incomplete(IntegerIncomplete::PivotBudget)
            && pivots < usize::MAX
        {
            if control.poll().is_err() {
                return IntegerOutcome::Incomplete(IntegerIncomplete::Stopped);
            }
            pivots = pivots.saturating_mul(2).max(1);
        } else {
            return outcome;
        }
    }
}

fn rational(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

/// The plugin's input: a Real constant per variable, a Boolean constant
/// per atom, and for each equality or disequality its two strict sides as
/// fresh atoms; every variable integer.
fn input(problem: &IntegerProblem, branch_budget: usize) -> Option<Rc<Input>> {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let real = session.declare_sort("Real").ok()?;
    let mut arena = IrArena::try_new(boolean).ok()?;
    let mut forms = FxHashMap::default();
    let mut variables = Vec::with_capacity(usize::try_from(problem.variables).ok()?);
    for index in 0..problem.variables {
        let declaration = session.declare(format!("x{index}"), &[], real).ok()?;
        let node = arena.intern_application(declaration, &[], real, &[]).ok()?;
        forms.insert(
            node,
            form_term(Expression {
                terms: vec![(index, rational(1))],
                constant: rational(0),
            }),
        );
        variables.push(node);
    }
    let mut next = 0usize;
    let mut register =
        |left: &Expression, relation: Relation, right: &Expression| -> Option<(AtomId, AtomKind)> {
            let declaration = session.declare(format!("p{next}"), &[], boolean).ok()?;
            next += 1;
            let node = arena
                .intern_application(declaration, &[], boolean, &[])
                .ok()?;
            forms.insert(node, form_atom(left.clone(), relation, right.clone()));
            let id = arena.intern_boolean_atom(node).ok()?;
            Some((id, arena.atom(id).ok()?))
        };
    let mut atoms = Vec::with_capacity(problem.atoms.len());
    for (left, relation, right) in &problem.atoms {
        atoms.push(register(left, *relation, right)?);
    }
    let mut fresh = Vec::new();
    for (left, relation, right) in &problem.atoms {
        if matches!(relation, Relation::Equal | Relation::Distinct) {
            for strict in [Relation::Less, Relation::Greater] {
                fresh.push(register(left, strict, right)?);
            }
        }
    }
    let integer_vars: BTreeSet<u32> = (0..problem.variables).collect();
    Some(Rc::new(Input {
        arena: RefCell::new(arena),
        real,
        boolean,
        variables: variables.clone(),
        terms: variables,
        forms,
        atoms,
        fresh,
        boolean_nodes: Vec::new(),
        integer_vars,
        branch_budget,
        integer_branching: crate::engine::theory::lra::integer_join::Branching::Combinations,
        lazy_disequalities: false,
    }))
}

/// The one-plugin Hub over the input: every variable a shared term, every
/// atom claimed by the plugin.
fn hub_of(
    input: Rc<Input>,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
    pivots: usize,
) -> Option<TheoryHub<Combined>> {
    let mut plugin = LraPlugin::new(ID, input.clone(), pivots);
    if policy == IntegerPolicy::FirstEligible {
        plugin.use_blands_rule();
    }
    let mut hub =
        TheoryHub::<Combined>::new_combined(vec![PluginSlot::Lra(Box::new(plugin))]).ok()?;
    hub.bind_arithmetic(input.clone(), control);
    for (index, &term) in input.terms.iter().enumerate() {
        let func = FuncId(u32::try_from(index).ok()?);
        hub.intern_term(term, input.real, ENodeRole::Shared, func, &[])
            .ok()?;
    }
    for &term in &input.terms {
        hub.internalize_shared_term(ID, term).ok()?;
    }
    for &(atom, kind) in &input.atoms {
        let local = *hub.arithmetic(ID).prepared.get(&atom)?;
        let literal = Var(local.atom()).lit(!local.positive());
        hub.claim_atom(atom, kind, literal, ID).ok()?;
        hub.internalize_atom(ID, atom).ok()?;
    }
    Some(hub)
}

/// The solver over the Hub: one theory variable per plugin atom, then the
/// Boolean structure as clauses and each assertion as a unit.
fn solver(
    problem: &IntegerProblem,
    input: Rc<Input>,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
    pivots: usize,
) -> Option<Solver<TheoryHub<Combined>, UnplacedSink>> {
    let hub = hub_of(input.clone(), policy, control, pivots)?;
    let count = hub.arithmetic(ID).atom_count();
    let atoms: Vec<Lit> = input
        .atoms
        .iter()
        .map(|&(atom, _)| hub.arithmetic(ID).physical_input_atom(atom))
        .collect();
    let mut solver = Solver::new_with_certificate(hub, UnplacedSink);
    for index in 0..count {
        let variable = solver.new_var();
        if variable != Var(u32::try_from(index).ok()?) {
            return None;
        }
        solver.set_theory_var(variable);
    }
    let lookup = |values: &[Lit], index: u32| values.get(usize::try_from(index).ok()?).copied();
    let mut values: Vec<Lit> = Vec::with_capacity(problem.nodes.len());
    for node in &problem.nodes {
        let literal = match *node {
            IntegerNode::Atom(atom) => lookup(&atoms, atom)?,
            IntegerNode::Not(index) => !lookup(&values, index)?,
            IntegerNode::And(a, b) | IntegerNode::Or(a, b) => {
                let output = solver.new_var().pos();
                let (a, b) = (lookup(&values, a)?, lookup(&values, b)?);
                if matches!(node, IntegerNode::And(..)) {
                    solver.add_clause(&[!output, a]);
                    solver.add_clause(&[!output, b]);
                    solver.add_clause(&[output, !a, !b]);
                } else {
                    solver.add_clause(&[output, !a]);
                    solver.add_clause(&[output, !b]);
                    solver.add_clause(&[!output, a, b]);
                }
                output
            }
        };
        values.push(literal);
    }
    for &assertion in &problem.assertions {
        solver.add_clause(&[*values.get(assertion)?]);
    }
    Some(solver)
}

/// The model's exact value of every variable; a value that is not a Real
/// of the input's sort is no model.
fn model_of(hub: &TheoryHub<Combined>, input: &Input) -> Option<Vec<ExactRational>> {
    let mut values = Vec::with_capacity(input.variables.len());
    for &term in &input.variables {
        let value = hub.value(term).ok()?;
        if value.sort != input.real {
            return None;
        }
        let TheoryValueKind::Real(value) = value.kind else {
            return None;
        };
        values.push(value);
    }
    Some(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn candidate_problem() -> IntegerProblem {
        let zero = Expression {
            terms: Vec::new(),
            constant: rational(0),
        };
        let atom = |terms: &[(u32, i64)], relation, value| {
            (
                Expression {
                    terms: terms.iter().map(|&(v, c)| (v, rational(c))).collect(),
                    constant: rational(0),
                },
                relation,
                Expression {
                    terms: Vec::new(),
                    constant: rational(value),
                },
            )
        };
        let mut atoms = vec![
            atom(&[(0, 1), (1, 1)], Relation::GreaterEqual, 1),
            atom(&[(0, 1), (2, 1)], Relation::GreaterEqual, 0),
            atom(&[(0, 2), (2, 1)], Relation::GreaterEqual, 0),
            atom(&[(0, 1)], Relation::GreaterEqual, 0),
            atom(&[(1, 1)], Relation::GreaterEqual, 0),
        ];
        atoms.push((
            Expression {
                terms: vec![(2, rational(1))],
                constant: rational(0),
            },
            Relation::Equal,
            zero,
        ));
        IntegerProblem {
            variables: 3,
            nodes: (0..atoms.len() as u32).map(IntegerNode::Atom).collect(),
            assertions: (0..atoms.len()).collect(),
            atoms,
        }
    }

    #[test]
    fn length_integer_candidates_select_the_first_eligible_vertex() {
        let problem = candidate_problem();
        let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
        assert_eq!(
            solve_integer_problem(&problem, 100, IntegerPolicy::FirstEligible, control),
            IntegerOutcome::Model(vec![rational(1), rational(0), rational(0)])
        );
    }

    #[test]
    fn ordinary_integer_candidates_keep_least_fill() {
        let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
        assert_eq!(
            solve_integer_problem(&candidate_problem(), 100, IntegerPolicy::LeastFill, control),
            IntegerOutcome::Model(vec![rational(0), rational(1), rational(0)])
        );
    }

    #[test]
    fn exhausted_pivot_slices_grow_until_the_integer_model_finishes() {
        for initial in [0, 1, 2] {
            let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
            assert_eq!(
                solve_growing(
                    &candidate_problem(),
                    100,
                    IntegerPolicy::FirstEligible,
                    control,
                    initial
                ),
                IntegerOutcome::Model(vec![rational(1), rational(0), rational(0)])
            );
        }
    }

    #[test]
    fn length_integer_candidate_policy_preserves_infeasibility_and_stops() {
        let mut problem = candidate_problem();
        let index = problem.atoms.len() as u32;
        problem.atoms.push((
            Expression {
                terms: vec![(0, rational(1)), (1, rational(1))],
                constant: rational(0),
            },
            Relation::LessEqual,
            Expression {
                terms: Vec::new(),
                constant: rational(0),
            },
        ));
        problem.nodes.push(IntegerNode::Atom(index));
        problem.assertions.push(problem.nodes.len() - 1);
        let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
        assert_eq!(
            solve_integer_problem(&problem, 100, IntegerPolicy::FirstEligible, control),
            IntegerOutcome::Unsat
        );
        let cancellation = crate::query::CancellationToken::new();
        cancellation.cancel();
        let control = Rc::new(CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(cancellation),
            ..crate::query::CheckLimits::default()
        }));
        assert_eq!(
            solve_integer_problem(
                &candidate_problem(),
                100,
                IntegerPolicy::FirstEligible,
                control
            ),
            IntegerOutcome::Incomplete(IntegerIncomplete::Stopped)
        );
    }
}
