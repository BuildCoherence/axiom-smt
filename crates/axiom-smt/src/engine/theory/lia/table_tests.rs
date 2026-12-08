//! The harness around the Hub's integer path: the row input builder, the
//! hub and solver assembly, the model and conflict replay the tests
//! share, and the 3,600-row table run through branch and bound.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::check_control::CheckControl;
use crate::engine::euf::FuncId;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::IrArena;
use crate::engine::lit::{Lit, Var};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::engine::theory::hub::{Combined, TheoryHub};
use crate::engine::theory::plugin::{IncompleteKind, PluginId, PluginSlot};
use crate::engine::theory::{ENodeRole, TheoryValueKind};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::session::Session;

use super::super::lra::{form_atom, form_term, Input, LraPlugin};
use super::{fixture_rows, original_assertions_hold, q, InputAtom, Node, Row, GROUPS};

pub(super) const ID: PluginId = PluginId::new(1);
pub(super) const PIVOT_BUDGET: usize = 100_000;
pub(super) const BRANCH_BUDGET: usize = 1_000;

pub(super) fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

pub(super) fn input(row: &Row, branch_budget: usize) -> Rc<Input> {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let real = session.declare_sort("Real").unwrap();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let mut forms = FxHashMap::default();
    let variables: Vec<_> = (0..row.variables)
        .map(|index| {
            let declaration = session.declare(format!("x{index}"), &[], real).unwrap();
            let node = arena
                .intern_application(declaration, &[], real, &[])
                .unwrap();
            forms.insert(
                node,
                form_term(Expression {
                    terms: vec![(index, q("1"))],
                    constant: q("0"),
                }),
            );
            node
        })
        .collect();
    let mut next = 0usize;
    let mut register = |atom: &InputAtom| {
        let declaration = session.declare(format!("p{next}"), &[], boolean).unwrap();
        next += 1;
        let node = arena
            .intern_application(declaration, &[], boolean, &[])
            .unwrap();
        forms.insert(
            node,
            form_atom(atom.left.clone(), atom.relation, atom.right.clone()),
        );
        let id = arena.intern_boolean_atom(node).unwrap();
        (id, arena.atom(id).unwrap())
    };
    let atoms = row.atoms.iter().map(&mut register).collect();
    let mut fresh = Vec::new();
    for atom in &row.atoms {
        if matches!(atom.relation, Relation::Equal | Relation::Distinct) {
            for relation in [Relation::Less, Relation::Greater] {
                fresh.push(register(&InputAtom {
                    relation,
                    left: atom.left.clone(),
                    right: atom.right.clone(),
                }));
            }
        }
    }
    let integer: BTreeSet<u32> = row
        .sorts
        .iter()
        .enumerate()
        .filter(|(_, is_integer)| **is_integer)
        .map(|(index, _)| u32::try_from(index).unwrap())
        .collect();
    Rc::new(Input {
        arena: RefCell::new(arena),
        real,
        boolean,
        variables: variables.clone(),
        terms: variables,
        forms,
        atoms,
        fresh,
        boolean_nodes: Vec::new(),
        integer_vars: integer,
        branch_budget,
        integer_branching: crate::engine::theory::lra::integer_join::Branching::Combinations,
        lazy_disequalities: false,
    })
}

pub(super) fn hub_of(
    input: Rc<Input>,
    control: Rc<CheckControl>,
    budget: usize,
) -> TheoryHub<Combined> {
    let plugin = LraPlugin::new(ID, input.clone(), budget);
    let mut hub =
        TheoryHub::<Combined>::new_combined(vec![PluginSlot::Lra(Box::new(plugin))]).unwrap();
    hub.bind_arithmetic(input.clone(), control);
    for (index, &term) in input.terms.iter().enumerate() {
        hub.intern_term(
            term,
            input.real,
            ENodeRole::Shared,
            FuncId(u32::try_from(index).unwrap()),
            &[],
        )
        .unwrap();
    }
    for &term in &input.terms {
        hub.internalize_shared_term(ID, term).unwrap();
    }
    for &(atom, kind) in &input.atoms {
        let local = hub.arithmetic(ID).prepared[&atom];
        let literal = Var(local.atom()).lit(!local.positive());
        hub.claim_atom(atom, kind, literal, ID).unwrap();
        hub.internalize_atom(ID, atom).unwrap();
    }
    hub
}

pub(super) fn solver(
    row: &Row,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    budget: usize,
) -> Solver<TheoryHub<Combined>> {
    let hub = hub_of(input.clone(), control, budget);
    let count = hub.arithmetic(ID).atom_count();
    let atoms: Vec<Lit> = input
        .atoms
        .iter()
        .map(|&(atom, _)| hub.arithmetic(ID).physical_input_atom(atom))
        .collect();
    let mut solver = Solver::new(hub);
    for index in 0..count {
        let variable = solver.new_var();
        assert_eq!(variable, Var(u32::try_from(index).unwrap()));
        solver.set_theory_var(variable);
    }
    encode_nodes(&atoms, &row.nodes, &row.assertions, &mut solver);
    solver
}

fn encode_nodes(
    atoms: &[Lit],
    nodes: &[Node],
    assertions: &[usize],
    solver: &mut Solver<TheoryHub<Combined>>,
) {
    let mut values: Vec<Lit> = Vec::new();
    for node in nodes {
        let literal = match node {
            Node::Atom(atom) => atoms[usize::try_from(*atom).unwrap()],
            Node::Not(index) => !values[usize::try_from(*index).unwrap()],
            Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) | Node::Xor(a, b) => {
                let output = solver.new_var().pos();
                let a = values[usize::try_from(*a).unwrap()];
                let b = values[usize::try_from(*b).unwrap()];
                match node {
                    Node::And(..) => {
                        solver.add_clause(&[!output, a]);
                        solver.add_clause(&[!output, b]);
                        solver.add_clause(&[output, !a, !b]);
                    }
                    Node::Or(..) => {
                        solver.add_clause(&[output, !a]);
                        solver.add_clause(&[output, !b]);
                        solver.add_clause(&[!output, a, b]);
                    }
                    Node::Implies(..) => {
                        solver.add_clause(&[output, a]);
                        solver.add_clause(&[output, !b]);
                        solver.add_clause(&[!output, !a, b]);
                    }
                    _ => {
                        solver.add_clause(&[!output, a, b]);
                        solver.add_clause(&[!output, !a, !b]);
                        solver.add_clause(&[output, !a, b]);
                        solver.add_clause(&[output, a, !b]);
                    }
                }
                output
            }
        };
        values.push(literal);
    }
    for assertion in assertions {
        solver.add_clause(&[values[*assertion]]);
    }
}

pub(super) fn model_of(hub: &TheoryHub<Combined>, input: &Input) -> Vec<ExactRational> {
    input
        .variables
        .iter()
        .map(|&term| {
            let value = hub.value(term).unwrap();
            assert_eq!(value.sort, input.real);
            let TheoryValueKind::Real(value) = value.kind else {
                panic!("Real term requires exact Real value");
            };
            value
        })
        .collect()
}

pub(super) fn verify(hub: &mut TheoryHub<Combined>) {
    for (plugin, key, clause) in hub.conflict_explanations().to_vec() {
        let mut explained = Vec::new();
        hub.explain_conflict(plugin, key, &mut explained);
        assert_eq!(clause, explained);
    }
    let evidence = hub.arithmetic(ID).lia_evidence();
    assert_eq!(evidence.conflicts, evidence.accepted);
}

#[derive(Default)]
struct Tally {
    problems: usize,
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
    seconds: Duration,
    sat: usize,
    unsat: usize,
    unknown: usize,
    unknown_sat: usize,
    unknown_unsat: usize,
    wrong: usize,
}

#[test]
fn the_integer_table_runs_through_branch_and_bound() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lia/generated-problems.tsv");
    let text = std::fs::read_to_string(path).expect("fixture file");
    let header_line = text.lines().next().expect("header");
    let mut header_counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for field in header_line[2..].split(' ') {
        let (key, value) = field.split_once('=').expect("a header field");
        if key == "sat" || key == "unsat" {
            for cell in value.split(',').filter(|cell| !cell.is_empty()) {
                let (group, count) = cell.split_once(':').expect("a group count");
                header_counts.insert((group, key), count.parse().unwrap());
            }
        }
    }
    let rows = fixture_rows();
    assert_eq!(rows.len(), 3600, "row count");
    let mut groups: BTreeMap<&str, Tally> = BTreeMap::new();
    let mut models = 0usize;
    let mut slowest = (Duration::ZERO, String::new(), 0usize);
    for row in &rows {
        let start = Instant::now();
        let input = input(row, BRANCH_BUDGET);
        let mut solver = solver(row, input.clone(), control(), PIVOT_BUDGET);
        let answer = solver.solve(&[], &mut || false);
        let evidence = solver.theory().arithmetic(ID).lia_evidence();
        let expected_sat = row.status == "sat";
        let wrong = match answer {
            SolveResult::Sat => !expected_sat,
            SolveResult::Unsat => expected_sat,
            SolveResult::Unknown => false,
        };
        assert!(
            !wrong,
            "{} answered {:?}, expected {}",
            row.id, answer, row.status
        );
        if answer == SolveResult::Unknown {
            match solver.unknown_reason() {
                Some(SolveUnknown::Incomplete(reason)) => assert!(
                    matches!(reason.kind, IncompleteKind::LiaBranchBudget { .. }),
                    "{} answered unknown for a non-budget reason: {reason:?}",
                    row.id
                ),
                other => panic!("{} answered unknown without a reason: {other:?}", row.id),
            }
        }
        if answer == SolveResult::Sat {
            let model = model_of(solver.theory(), &input);
            for (is_integer, value) in row.sorts.iter().zip(&model) {
                if *is_integer {
                    assert_eq!(
                        value.denominator(),
                        ExactInteger::from(1),
                        "{}: variable {value} is not integral",
                        row.id
                    );
                }
            }
            assert!(original_assertions_hold(row, &model), "{}", row.id);
            models += 1;
        }
        assert_eq!(evidence.conflicts, evidence.accepted, "{}", row.id);
        assert_eq!(
            evidence.bound_clauses + evidence.disequality,
            evidence.checked_clauses,
            "{}",
            row.id
        );
        let elapsed = start.elapsed();
        if elapsed > slowest.0 {
            slowest = (elapsed, row.id.clone(), evidence.pivots);
        }
        let group = groups.entry(row.group.as_str()).or_default();
        group.problems += 1;
        group.checks += evidence.checks;
        group.pivots += evidence.pivots;
        group.conflicts += evidence.conflicts;
        group.accepted += evidence.accepted;
        group.splits += evidence.splits;
        group.branches += evidence.branches;
        group.disequality += evidence.disequality;
        group.bound_clauses += evidence.bound_clauses;
        group.checked_clauses += evidence.checked_clauses;
        group.budget += evidence.budget;
        group.seconds += elapsed;
        group.sat += usize::from(answer == SolveResult::Sat);
        group.unsat += usize::from(answer == SolveResult::Unsat);
        group.unknown += usize::from(answer == SolveResult::Unknown);
        if answer == SolveResult::Unknown {
            if expected_sat {
                group.unknown_sat += 1;
            } else {
                group.unknown_unsat += 1;
            }
        }
        group.wrong += usize::from(wrong);
    }
    let mut total = Tally::default();
    for group in GROUPS {
        let cost = &groups[group];
        assert_eq!(cost.problems, 400, "{group}");
        assert_eq!(cost.wrong, 0, "{group}");
        assert_eq!(
            cost.sat + cost.unknown_sat,
            header_counts.get(&(group, "sat")).copied().unwrap_or(0),
            "{group} sat rows"
        );
        assert_eq!(
            cost.unsat + cost.unknown_unsat,
            header_counts.get(&(group, "unsat")).copied().unwrap_or(0),
            "{group} unsat rows"
        );
        total.problems += cost.problems;
        total.checks += cost.checks;
        total.pivots += cost.pivots;
        total.conflicts += cost.conflicts;
        total.accepted += cost.accepted;
        total.splits += cost.splits;
        total.branches += cost.branches;
        total.disequality += cost.disequality;
        total.bound_clauses += cost.bound_clauses;
        total.checked_clauses += cost.checked_clauses;
        total.budget += cost.budget;
        total.seconds += cost.seconds;
        total.sat += cost.sat;
        total.unsat += cost.unsat;
        total.unknown += cost.unknown;
        total.wrong += cost.wrong;
        println!(
            "group={group} problems={} sat={} unsat={} unknown={} bound_clauses={} branches={} disequality={} splits={} conflicts={} accepted={} pivots={} seconds={:.6}",
            cost.problems,
            cost.sat,
            cost.unsat,
            cost.unknown,
            cost.bound_clauses,
            cost.branches,
            cost.disequality,
            cost.splits,
            cost.conflicts,
            cost.accepted,
            cost.pivots,
            cost.seconds.as_secs_f64()
        );
    }
    assert_eq!(total.problems, 3600);
    assert_eq!(total.sat, models);
    assert_eq!(total.conflicts, total.accepted);
    assert!(total.bound_clauses > 0);
    assert!(total.branches > 0);
    assert!(total.disequality > 0);
    assert_eq!(total.wrong, 0);
    assert!(
        total.unknown <= 24,
        "{} unknown integer rows",
        total.unknown
    );
    assert_eq!(
        total.unknown, total.budget,
        "one branch-budget stop per unknown row"
    );
    println!(
        "table problems=3600 groups=9 sat={} models={} unsat={} unknown={} bound_clauses={} branches={} disequality={} splits={} conflicts={} accepted={} pivots={} seconds={:.6} slowest={} slowest_pivots={}",
        total.sat,
        models,
        total.unsat,
        total.unknown,
        total.bound_clauses,
        total.branches,
        total.disequality,
        total.splits,
        total.conflicts,
        total.accepted,
        total.pivots,
        total.seconds.as_secs_f64(),
        slowest.1,
        slowest.2
    );
}
