use std::cell::{Cell, RefCell};
use std::path::Path;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::euf::FuncId;
use crate::engine::ir::IrArena;
use crate::engine::lit::{LBool, Var};
use crate::engine::lra::atoms::loop_tests::{
    encode_boolean_problem, measured_loop, original_assertions_hold, parse_problem, InputAtom,
    Problem,
};
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::exact::ExactRational;
use crate::query::{CancellationToken, CheckLimits};
use crate::session::Session;

use super::super::hub::{Combined, TheoryHub};
use super::super::{FinalCheck, Theory, TheoryCtx, TheoryRequests};
use super::*;

pub(super) const ID: PluginId = super::ARITHMETIC;
pub(super) const PIVOT_BUDGET: usize = 100_000;

fn constant(value: &str) -> Expression {
    Expression {
        terms: Vec::new(),
        constant: ExactRational::parse(value).unwrap(),
    }
}

fn variable(index: u32) -> Expression {
    Expression {
        terms: vec![(index, ExactRational::parse("1").unwrap())],
        constant: ExactRational::parse("0").unwrap(),
    }
}

fn input(problem: &Problem) -> Rc<Input> {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let real = session.declare_sort("Real").unwrap();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let mut forms = FxHashMap::default();
    let variables: Vec<_> = (0..problem.variables)
        .map(|index| {
            let declaration = session.declare(format!("x{index}"), &[], real).unwrap();
            let node = arena
                .intern_application(declaration, &[], real, &[])
                .unwrap();
            forms.insert(node, Form::Term(variable(index)));
            node
        })
        .collect();
    let declaration = session.declare("affine", &[], real).unwrap();
    let affine = arena
        .intern_application(declaration, &[], real, &[])
        .unwrap();
    forms.insert(
        affine,
        Form::Term(Expression {
            terms: vec![
                (0, ExactRational::parse("2").unwrap()),
                (1, ExactRational::parse("-3").unwrap()),
            ],
            constant: constant("7/11").constant,
        }),
    );
    let mut terms = variables.clone();
    terms.push(affine);
    let mut next = 0usize;
    let mut register = |atom: &InputAtom| {
        let declaration = session.declare(format!("p{next}"), &[], boolean).unwrap();
        next += 1;
        let node = arena
            .intern_application(declaration, &[], boolean, &[])
            .unwrap();
        forms.insert(
            node,
            Form::Atom(atom.left.clone(), atom.relation, atom.right.clone()),
        );
        let id = arena.intern_boolean_atom(node).unwrap();
        (id, arena.atom(id).unwrap())
    };
    let atoms = problem.atoms.iter().map(&mut register).collect();
    let mut fresh = Vec::new();
    for atom in &problem.atoms {
        if matches!(atom.relation, Relation::Equal | Relation::Distinct) {
            for relation in [Relation::Less, Relation::Greater] {
                fresh.push(register(&InputAtom {
                    relation,
                    ..atom.clone()
                }));
            }
        }
    }
    Rc::new(Input::pure_real(
        RefCell::new(arena),
        real,
        boolean,
        variables,
        terms,
        forms,
        atoms,
        fresh,
        Vec::new(),
    ))
}

pub(super) fn hub(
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

pub(super) fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn solver(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    budget: usize,
) -> Solver<TheoryHub<Combined>> {
    let hub = hub(input.clone(), control, budget);
    let count = hub.arithmetic(ID).solver.table().atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| {
            hub.arithmetic(ID)
                .physical(hub.arithmetic(ID).prepared[atom])
        })
        .collect();
    let mut solver = Solver::new(hub);
    for index in 0..count {
        let variable = solver.new_var();
        assert_eq!(variable, Var(u32::try_from(index).unwrap()));
        solver.set_theory_var(variable);
    }
    if input.boolean_nodes.is_empty() {
        encode_boolean_problem(problem, &atoms, &mut solver);
    } else {
        let decoded = read_boolean_problem(&input, problem, &input.boolean_nodes);
        encode_boolean_problem(&decoded, &atoms, &mut solver);
    }
    solver
}

fn model(hub: &TheoryHub<Combined>, input: &Input) -> Vec<ExactRational> {
    input
        .variables
        .iter()
        .map(|&term| {
            let value = hub.value(term).unwrap();
            assert_eq!(value.sort, input.real);
            let TheoryValueKind::Real(value) = value.kind else {
                panic!("Real term requires exact Real value")
            };
            value
        })
        .collect()
}

fn verify_conflicts(hub: &mut TheoryHub<Combined>) {
    for (plugin, key, clause) in hub.conflict_explanations().to_vec() {
        let mut explained = Vec::new();
        hub.explain_conflict(plugin, key, &mut explained);
        assert_eq!(clause, explained);
    }
    let cost = &hub.arithmetic(ID).cost;
    assert_eq!(cost.conflicts, cost.accepted);
    assert_eq!(cost.conflicts, hub.conflict_explanations().len());
}

fn directed(line: &str) -> (Problem, Rc<Input>) {
    let problem = parse_problem(line);
    let input = node_input(&problem);
    (problem, input)
}

#[test]
fn hub_conflict_clause_and_explanation_keep_every_premise() {
    let (problem, input) = directed("conflict\tconjunctions\t2\tL:1,0:0:0,0:0;L:0,1:0:0,0:0;G:1,1:0:0,0:1\ta,0;a,1;a,2\t0,1,2\tunsat");
    let mut solver = solver(&problem, input, control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    verify_conflicts(solver.theory_mut());
    let conflicts = solver.theory().conflict_explanations();
    assert_eq!(conflicts.len(), 1);
    assert_eq!(
        conflicts[0].2,
        vec![Var(0).neg(), Var(1).neg(), Var(2).pos()]
    );
}

#[test]
fn hub_assert_fact_preserves_signed_alias_polarity() {
    for line in [
        "positive\tconjunctions\t2\tG:1,0:0:0,0:1\ta,0\t0,0\tsat",
        "negative\tconjunctions\t2\tG:1,0:0:0,0:1\ta,0;n,0\t1,1\tsat",
        "alias\tconjunctions\t2\tL:1,0:0:0,0:0;g:1,0:0:0,0:0\ta,0;a,1;n,0\t1,2\tsat",
    ] {
        let (problem, input) = directed(line);
        let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
        assert_eq!(solver.solve(&[], &mut || false), problem.expected);
        assert!(original_assertions_hold(
            &problem,
            &model(solver.theory(), &input)
        ));
        verify_conflicts(solver.theory_mut());
    }
}

#[test]
fn hub_internalizing_one_atom_twice_keeps_one_atom() {
    let (_, input) = directed("identity\tconjunctions\t2\tL:1,1:0:0,0:1\ta,0\t0,0\tsat");
    let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let atom = input.atoms[0].0;
    let count = hub.arithmetic(ID).solver.table().atom_count();
    for _ in 0..3 {
        hub.internalize_atom(ID, atom).unwrap();
    }
    assert_eq!(hub.arithmetic(ID).bindings.len(), 1);
    assert_eq!(hub.arithmetic(ID).solver.table().atom_count(), count);
    assert_eq!(hub.atom_count(), 1);
}

#[test]
fn hub_split_keeps_equality_and_fresh_atoms_reach_plugin() {
    let (problem, input) = directed("split\tequalities\t2\tD:1,0:0:0,0:0\ta,0\t0,0\tsat");
    let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let literal = hub.atom_view(input.atoms[0].0).unwrap().lit;
    let mut values = vec![LBool::Undef; 2];
    values[literal.index()] = LBool::True;
    values[(!literal).index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 10);
    hub.assert_lits(&[literal], &mut cx);
    assert!(!cx.in_conflict());
    assert_eq!(requests.fresh_atoms(), 2);
    let clauses: Vec<_> = requests.lemmas().map(<[Lit]>::to_vec).collect();
    assert_eq!(clauses.len(), 1);
    assert_eq!(clauses[0].len(), 3);
    assert!(clauses[0].contains(&!literal));
    assert_eq!(hub.atom_count(), 3);
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(original_assertions_hold(
        &problem,
        &model(solver.theory(), &input)
    ));
    assert_eq!(solver.theory().arithmetic(ID).cost.splits, 1);
    verify_conflicts(solver.theory_mut());
}

#[test]
fn fresh_forms_find_each_fresh_atom_by_its_form_and_by_its_complement() {
    let (_, input) = directed("split\tequalities\t2\tD:1,0:0:0,0:0\ta,0\t0,0\tsat");
    let variables = u32::try_from(input.variables.len()).unwrap();
    let form = |position: usize| {
        let (left, relation, right) = comparison(&input, input.fresh[position].1).unwrap();
        normalize(&left, relation, &right, variables).unwrap()
    };
    assert!(input.fresh.len() >= 2);
    let mut forms = FreshForms::default();
    for position in 0..input.fresh.len() {
        assert_eq!(
            forms.find(&input, variables, &form(position)),
            Some((position, true))
        );
        assert_eq!(
            forms.find(&input, variables, &form(position).complement()),
            Some((position, false))
        );
    }
}

#[test]
fn hub_levels_restore_three_depths_and_root_bounds() {
    let (_, input) = directed("levels\tconjunctions\t2\tG:1,0:0:0,0:0;G:1,0:0:0,0:1;G:1,0:0:0,0:2;G:1,0:0:0,0:3;L:1,0:0:0,0:0\ta,0;a,1\t0,1\tsat");
    let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let mut values = vec![LBool::Undef; 10];
    for depth in 0..=3u32 {
        if depth != 0 {
            hub.push_level();
        }
        assert_eq!(hub.level(), depth);
        assert_eq!(hub.arithmetic(ID).levels(), usize::try_from(depth).unwrap());
        let lit = hub
            .atom_view(input.atoms[usize::try_from(depth).unwrap()].0)
            .unwrap()
            .lit;
        values[lit.index()] = LBool::True;
        values[(!lit).index()] = LBool::False;
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, depth, &mut requests, &[], 20);
        hub.assert_lits(&[lit], &mut cx);
        assert!(!cx.in_conflict());
    }
    hub.pop_levels(0);
    assert_eq!(hub.level(), 3);
    hub.pop_levels(2);
    assert_eq!(hub.level(), 1);
    assert_eq!(hub.arithmetic(ID).solver.asserted().len(), 2);
    hub.pop_levels(1);
    assert_eq!(hub.level(), 0);
    assert_eq!(hub.arithmetic(ID).solver.asserted().len(), 1);
    let lit = hub.atom_view(input.atoms[4].0).unwrap().lit;
    let mut values = vec![LBool::Undef; 10];
    for lit in [Var(0).pos(), lit] {
        values[lit.index()] = LBool::True;
        values[(!lit).index()] = LBool::False;
    }
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 20);
    hub.assert_lits(&[lit], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    let root =
        parse_problem("root\tconjunctions\t2\tG:1,0:0:0,0:0;L:1,0:0:0,0:0\ta,0;a,1\t0,1\tsat");
    assert!(original_assertions_hold(&root, &model(&hub, &input)));
    assert_eq!(model(&hub, &input)[0], ExactRational::parse("0").unwrap());
    verify_conflicts(&mut hub);
}

fn fact_batch_fixture() -> (TheoryHub<Combined>, Rc<Input>, Vec<Lit>, Vec<LBool>) {
    let (_, input) =
        directed("batch\tconjunctions\t2\tG:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tsat");
    let hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let literals: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| hub.atom_view(*atom).unwrap().lit)
        .collect();
    let capacity = 2 * (literals.iter().map(|lit| lit.var().index()).max().unwrap() + 1);
    let mut values = vec![LBool::Undef; capacity];
    for &literal in &literals {
        values[literal.index()] = LBool::True;
        values[(!literal).index()] = LBool::False;
    }
    (hub, input, literals, values)
}

#[test]
fn hub_completed_fact_batches_charge_only_new_arithmetic_assertions() {
    let (mut hub, input, literals, values) = fact_batch_fixture();
    hub.push_level();
    let parent = control();
    let outer = Rc::new(parent.within_work(3));
    let child = Rc::new(outer.within_work(1));
    hub.bind_arithmetic(input.clone(), child.clone());
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 20);
    hub.dispatch_facts_only(&literals, &mut cx);
    assert_eq!(hub.arithmetic(ID).assertion_count(), 2);
    assert!(child.work_exhausted());
    assert!(!child.work_stopped());
    assert_eq!(outer.poll(), Ok(()));
    assert!(outer.work_exhausted());
    assert_eq!(parent.poll(), Ok(()));

    let duplicate = Rc::new(parent.within_work(1));
    hub.bind_arithmetic(input, duplicate.clone());
    hub.dispatch_facts_only(&literals, &mut cx);
    assert_eq!(hub.arithmetic(ID).assertion_count(), 2);
    assert!(!duplicate.work_exhausted());
    assert_eq!(duplicate.poll(), Ok(()));
}

#[test]
fn hub_completed_rollbacks_charge_the_current_control_after_restoring_all_levels() {
    let (mut hub, input, literals, values) = fact_batch_fixture();
    hub.push_level();
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 20);
    hub.dispatch_facts_only(&literals, &mut cx);
    assert_eq!(hub.arithmetic(ID).assertion_count(), 2);
    let parent = control();
    let child = Rc::new(parent.within_work(2));
    hub.bind_arithmetic(input.clone(), child.clone());
    hub.pop_levels(1);
    assert_eq!(hub.level(), 0);
    assert_eq!(hub.arithmetic(ID).assertion_count(), 0);
    assert!(child.work_exhausted());
    assert!(!child.work_stopped());
    assert_eq!(
        child.poll(),
        Err(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Steps
        ))
    );
    assert_eq!(parent.poll(), Ok(()));

    let empty = Rc::new(parent.within_work(1));
    hub.bind_arithmetic(input, empty.clone());
    hub.pop_levels(0);
    assert!(!empty.work_exhausted());
    assert_eq!(empty.poll(), Ok(()));
}

#[test]
fn hub_zero_pivot_budget_is_typed_unknown() {
    let (problem, input) = directed("budget\tconjunctions\t2\tG:1,1:0:0,0:1\ta,0\t0,0\tsat");
    let mut solver = solver(&problem, input, control(), 0);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LraPivotBudget { pivot_budget: 0 },
        }))
    );
    assert_eq!(solver.theory().arithmetic(ID).cost.pivots, 0);
    verify_conflicts(solver.theory_mut());
}

#[test]
fn hub_caller_cancelled_control_is_typed_unknown() {
    let (problem, input) = directed("cancel\tconjunctions\t2\tG:1,1:0:0,0:1\ta,0\t0,0\tsat");
    let token = CancellationToken::new();
    token.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    }));
    let mut solver = solver(&problem, input, control, PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LraStopped(StopReason::Cancelled),
        }))
    );
    verify_conflicts(solver.theory_mut());
}

#[test]
fn hub_stop_first_middle_and_last_poll_is_typed() {
    let (_, input) = directed("polls\tconjunctions\t2\tG:1,1:0:0,0:1;G:1,0:0:0,0:0;G:0,1:0:0,0:0\ta,0;a,1;a,2\t0,1,2\tsat");
    let run = |stop: usize| {
        let polls = Rc::new(Cell::new(0usize));
        let seen = polls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let poll = seen.get() + 1;
                seen.set(poll);
                if poll >= stop {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ));
        let mut hub = hub(input.clone(), control, PIVOT_BUDGET);
        let mut values = vec![LBool::Undef; 6];
        let lits: Vec<_> = input
            .atoms
            .iter()
            .map(|(atom, _)| hub.atom_view(*atom).unwrap().lit)
            .collect();
        for &lit in &lits {
            values[lit.index()] = LBool::True;
            values[(!lit).index()] = LBool::False;
        }
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 20);
        for &(atom, _) in &input.atoms {
            let positive = !hub.atom_view(atom).unwrap().lit.is_negated();
            let mut store = ExplanationStore::default();
            let mut plugin_cx = PluginCtx::new(ID, &mut cx, &mut store);
            hub.arithmetic_mut(ID)
                .assert_fact(atom, positive, &mut plugin_cx);
        }
        let result = hub.check_plugins(CheckEffort::Full, &mut cx);
        assert!(!cx.in_conflict());
        if result == FinalCheck::Done {
            let problem = parse_problem("polls\tconjunctions\t2\tG:1,1:0:0,0:1;G:1,0:0:0,0:0;G:0,1:0:0,0:0\ta,0;a,1;a,2\t0,1,2\tsat");
            assert!(original_assertions_hold(&problem, &model(&hub, &input)));
        }
        verify_conflicts(&mut hub);
        (result, polls.get())
    };
    let (done, polls) = run(usize::MAX);
    assert_eq!(done, FinalCheck::Done);
    assert!(polls >= 3);
    for stop in [1, polls.div_ceil(2), polls] {
        let (result, observed) = run(stop);
        assert_eq!(observed, stop);
        assert_eq!(
            result,
            FinalCheck::Incomplete(HubIncompleteReason {
                plugin: ID,
                kind: IncompleteKind::LraStopped(StopReason::TimedOut)
            })
        );
    }
    println!(
        "polls={polls} first=1 middle={} last={polls}",
        polls.div_ceil(2)
    );
}

#[test]
fn hub_real_merge_and_disequality_are_typed_and_backtracked() {
    let (_, input) = directed("combination\tconjunctions\t2\tL:1,0:0:0,0:1\ta,0\t0,0\tsat");
    for (positive, expected) in [
        (true, IncompleteKind::RealMerge),
        (false, IncompleteKind::RealDisequality),
    ] {
        let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
        let left = hub
            .intern_term(
                input.variables[0],
                input.real,
                ENodeRole::Shared,
                FuncId(0),
                &[],
            )
            .unwrap();
        let right = hub
            .intern_term(
                input.variables[1],
                input.real,
                ENodeRole::Shared,
                FuncId(1),
                &[],
            )
            .unwrap();
        let atom = input
            .arena
            .borrow_mut()
            .intern_equality_atom(input.variables[0], input.variables[1])
            .unwrap();
        let kind = input.arena.borrow().atom(atom).unwrap();
        hub.register_equality_atom(atom, kind, Var(1).pos(), left, right)
            .unwrap();
        hub.push_level();
        let lit = Var(1).lit(!positive);
        let mut values = vec![LBool::Undef; 4];
        values[lit.index()] = LBool::True;
        values[(!lit).index()] = LBool::False;
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 20);
        hub.assert_lits(&[lit], &mut cx);
        assert_eq!(
            hub.final_check(&mut cx),
            FinalCheck::Incomplete(HubIncompleteReason {
                plugin: ID,
                kind: expected
            })
        );
        assert!(hub.arithmetic(ID).solver.asserted().is_empty());
        assert!(requests.is_empty());
        hub.pop_levels(1);
        let values = vec![LBool::Undef; 4];
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 20);
        assert_eq!(
            hub.check_plugins(CheckEffort::Full, &mut cx),
            FinalCheck::Done
        );
        verify_conflicts(&mut hub);
    }
}

#[test]
fn hub_real_value_substitutes_safe_delta_and_evaluates_affine_term() {
    let (problem, input) =
        directed("delta\tstrict_chains\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/100\ta,0;a,1\t0,1\tsat");
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let point = model(solver.theory(), &input);
    assert!(original_assertions_hold(&problem, &point));
    assert!(point[0] > ExactRational::parse("0").unwrap());
    assert!(point[0] < ExactRational::parse("1/100").unwrap());
    let value = solver.theory().value(*input.terms.last().unwrap()).unwrap();
    let TheoryValueKind::Real(value) = value.kind else {
        panic!("affine term requires Real value")
    };
    let independent = |value: &ExactRational| value.to_string().parse::<rug::Rational>().unwrap();
    let expected =
        independent(&point[0]) * 2 - independent(&point[1]) * 3 + rug::Rational::from((7, 11));
    assert_eq!(independent(&value), expected);
    verify_conflicts(solver.theory_mut());
}

#[test]
fn hub_registered_generated_problems_match_loop_and_original_assertions() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lra/generated-problems.tsv");
    let fixture = std::fs::read_to_string(path).unwrap();
    let mut equal = 0usize;
    let mut sat = 0usize;
    let mut unsat = 0usize;
    let mut totals = [0usize; 4];
    let mut unsat_clauses = 0usize;
    for line in fixture.lines().skip(2) {
        let problem = parse_problem(line);
        let input = input(&problem);
        let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
        let answer = solver.solve(&[], &mut || false);
        assert_eq!(
            answer,
            problem.expected,
            "{}: {:?}",
            problem.identity,
            solver.unknown_reason()
        );
        equal += 1;
        if answer == SolveResult::Sat {
            assert!(
                original_assertions_hold(&problem, &model(solver.theory(), &input)),
                "{}",
                problem.identity
            );
            sat += 1;
        } else {
            unsat += 1;
            unsat_clauses += solver.theory().arithmetic(ID).cost.conflicts;
        }
        verify_conflicts(solver.theory_mut());
        let cost = &solver.theory().arithmetic(ID).cost;
        let counts = [cost.checks, cost.pivots, cost.conflicts, cost.splits];
        let (loop_answer, loop_counts) = measured_loop(&problem);
        assert_eq!(answer, loop_answer, "{}", problem.identity);
        assert_eq!(counts, loop_counts, "{} counts", problem.identity);
        for (total, count) in totals.iter_mut().zip(counts) {
            *total += count;
        }
    }
    assert_eq!(equal, 5000);
    assert_eq!(sat, 2504);
    assert_eq!(unsat, 2496);
    assert_eq!(totals, [23875, 43015, 4745, 1605]);
    assert_eq!(unsat_clauses, 2721);
    println!("hub problems={equal} sat_original_true={sat} unsat={unsat} checks={} pivots={} conflicts={} accepted={} unsat_clauses={unsat_clauses} unsat_accepted={unsat_clauses} splits={} counts_equal=yes", totals[0], totals[1], totals[2], totals[2], totals[3]);
}

#[test]
fn hub_eleven_calls_are_exercised_with_asserted_effects() {
    let mut exercised = [false; 11];
    let mut collect = |hub: &TheoryHub<Combined>| {
        for (seen, count) in exercised.iter_mut().zip(&hub.arithmetic(ID).calls) {
            *seen |= count.get() != 0;
        }
    };
    let (problem, input) =
        directed("calls\tconjunctions\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/100\ta,0;a,1\t0,1\tsat");
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(original_assertions_hold(
        &problem,
        &model(solver.theory(), &input)
    ));
    let hub = solver.theory_mut();
    assert_eq!(hub.arithmetic(ID).bindings.len(), 2);
    assert_eq!(hub.arithmetic(ID).terms.len(), 3);
    for depth in 1..=3 {
        hub.push_level();
        assert_eq!(hub.level(), depth);
    }
    hub.pop_levels(2);
    assert_eq!(hub.level(), 1);
    hub.pop_levels(1);
    assert_eq!(hub.level(), 0);
    let left = hub
        .intern_term(
            input.variables[0],
            input.real,
            ENodeRole::Shared,
            FuncId(0),
            &[],
        )
        .unwrap();
    let right = hub
        .intern_term(
            input.variables[1],
            input.real,
            ENodeRole::Shared,
            FuncId(1),
            &[],
        )
        .unwrap();
    let atom = input
        .arena
        .borrow_mut()
        .intern_equality_atom(input.variables[0], input.variables[1])
        .unwrap();
    let kind = input.arena.borrow().atom(atom).unwrap();
    hub.register_equality_atom(atom, kind, Var(2).pos(), left, right)
        .unwrap();
    for (positive, kind) in [
        (true, IncompleteKind::RealMerge),
        (false, IncompleteKind::RealDisequality),
    ] {
        hub.push_level();
        let lit = Var(2).lit(!positive);
        let mut values = vec![LBool::Undef; 6];
        for assigned in [Var(0).neg(), Var(1).pos(), lit] {
            values[assigned.index()] = LBool::True;
            values[(!assigned).index()] = LBool::False;
        }
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 20);
        hub.assert_lits(&[lit], &mut cx);
        assert_eq!(
            hub.final_check(&mut cx),
            FinalCheck::Incomplete(HubIncompleteReason { plugin: ID, kind })
        );
        hub.pop_levels(1);
    }
    collect(hub);
    verify_conflicts(hub);
    let (problem, input) = directed("calls_conflict\tconjunctions\t2\tL:1,0:0:0,0:0;L:0,1:0:0,0:0;G:1,1:0:0,0:1\ta,0;a,1;a,2\t0,1,2\tunsat");
    let mut conflict = self::solver(&problem, input, control(), PIVOT_BUDGET);
    assert_eq!(conflict.solve(&[], &mut || false), SolveResult::Unsat);
    verify_conflicts(conflict.theory_mut());
    assert_eq!(conflict.theory().conflict_explanations()[0].2.len(), 3);
    collect(conflict.theory());
    assert_eq!(exercised.into_iter().filter(|seen| *seen).count(), 11);
    println!("plugin_calls=11 effects_asserted=11");
}

#[test]
fn hub_nonzero_pivot_budget_exhaustion_is_typed() {
    let (problem, input) = directed("budget_one\tconjunctions\t2\tG:1,1:0:0,0:1\ta,0\t0,0\tsat");
    let mut solver = solver(&problem, input, control(), 1);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LraPivotBudget { pivot_budget: 1 },
        }))
    );
    assert!(solver.theory().arithmetic(ID).cost.pivots > 0);
    verify_conflicts(solver.theory_mut());
}

#[test]
fn hub_split_survives_repeated_solves_and_assumptions() {
    let (problem, input) = directed("reuse\tboolean\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/100;D:1,0:0:0,0:1/200\ta,0;a,1;a,2\t0,1,2\tsat");
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    for _ in 0..3 {
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert!(original_assertions_hold(
            &problem,
            &model(solver.theory(), &input)
        ));
    }
    let disequality = solver.theory().atom_view(input.atoms[2].0).unwrap().lit;
    assert_eq!(
        solver.solve(&[!disequality], &mut || false),
        SolveResult::Unsat
    );
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(original_assertions_hold(
        &problem,
        &model(solver.theory(), &input)
    ));
    assert!(solver.theory().arithmetic(ID).cost.splits > 0);
    verify_conflicts(solver.theory_mut());
}

#[test]
fn hub_constant_atoms_are_decided_with_checked_conflicts() {
    for (relation, value, expected) in [
        ("l", "0", "unsat"),
        ("L", "0", "sat"),
        ("E", "1", "unsat"),
        ("D", "0", "unsat"),
        ("D", "1", "sat"),
    ] {
        let line = format!(
            "constant\tconjunctions\t2\t{relation}:0,0:0:0,0:{value}\ta,0\t0,0\t{expected}"
        );
        let (problem, input) = directed(&line);
        let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
        assert_eq!(solver.solve(&[], &mut || false), problem.expected);
        if problem.expected == SolveResult::Sat {
            assert!(original_assertions_hold(
                &problem,
                &model(solver.theory(), &input)
            ));
        }
        verify_conflicts(solver.theory_mut());
    }
}

// Keep fixture occurrence order even when the IR hash-conses equal DAG nodes.
#[test]
fn hub_boolean_nodes_are_encoded_from_ground_kinds() {
    let (problem, registered) = directed("ground_boolean\tboolean\t2\tG:1,0:0:0,0:0;G:0,1:0:0,0:0\ta,0;a,1;n,0;&,0,1;|,2,3;>,0,1;^,2,3\t4,5,6\tsat");
    let mut input = Rc::try_unwrap(registered).ok().unwrap();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(_, kind)| {
            let AtomKind::Boolean(node) = kind else {
                panic!("Boolean atom node")
            };
            *node
        })
        .collect();
    let boolean = input.arena.borrow().view(atoms[0]).unwrap().sort;
    input.boolean_nodes = boolean_nodes(&mut input.arena.borrow_mut(), boolean, &problem, &atoms);
    assert_eq!(input.boolean_nodes.len(), problem.nodes.len());
    let input = Rc::new(input);
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), problem.expected);
    assert!(original_assertions_hold(
        &problem,
        &model(solver.theory(), &input)
    ));
    verify_conflicts(solver.theory_mut());
    let (answer, counts) = measured_loop(&problem);
    let cost = &solver.theory().arithmetic(ID).cost;
    assert_eq!(answer, problem.expected);
    assert_eq!(
        [cost.checks, cost.pivots, cost.conflicts, cost.splits],
        counts
    );
}

fn boolean_nodes(
    arena: &mut IrArena,
    boolean: Sort,
    problem: &Problem,
    atoms: &[IrId],
) -> Vec<IrId> {
    use crate::engine::lra::atoms::loop_tests::Node;
    use crate::term::Operator;
    let mut nodes = Vec::new();
    for occurrence in &problem.nodes {
        let node = match *occurrence {
            Node::Atom(atom) => atoms[atom],
            Node::Not(a) => arena
                .intern_ground(Operator::Not, boolean, &[nodes[a]])
                .unwrap(),
            Node::And(a, b) => arena
                .intern_ground(Operator::And, boolean, &[nodes[a], nodes[b]])
                .unwrap(),
            Node::Or(a, b) => arena
                .intern_ground(Operator::Or, boolean, &[nodes[a], nodes[b]])
                .unwrap(),
            Node::Implies(a, b) => arena
                .intern_ground(Operator::Implies, boolean, &[nodes[a], nodes[b]])
                .unwrap(),
            Node::Xor(a, b) => arena
                .intern_ground(Operator::Xor, boolean, &[nodes[a], nodes[b]])
                .unwrap(),
        };
        nodes.push(node);
    }
    nodes
}

fn read_boolean_problem(input: &Input, problem: &Problem, nodes: &[IrId]) -> Problem {
    use crate::engine::ir::IrKind;
    use crate::engine::lra::atoms::loop_tests::Node;
    use crate::term::Operator;
    let arena = input.arena.borrow();
    let decoded = nodes
        .iter()
        .zip(&problem.nodes)
        .map(|(&id, occurrence)| {
            let view = arena.view(id).unwrap();
            let arguments: Vec<_> = view.arguments().collect();
            let pair = |a, b| {
                assert_eq!(arguments, vec![nodes[a], nodes[b]]);
                (a, b)
            };
            match (view.kind, occurrence) {
                (_, Node::Atom(atom)) => {
                    match arena.atom(input.atoms[*atom].0).unwrap() {
                        AtomKind::Boolean(node) => assert_eq!(node, id),
                        AtomKind::Equality(left, right) => {
                            assert_eq!(view.kind, IrKind::Ground(Operator::Equal));
                            assert!(
                                arguments == vec![left, right] || arguments == vec![right, left]
                            );
                        }
                    }
                    Node::Atom(*atom)
                }
                (IrKind::Ground(Operator::Not), Node::Not(a)) => {
                    assert_eq!(arguments, vec![nodes[*a]]);
                    Node::Not(*a)
                }
                (IrKind::Ground(Operator::And), Node::And(a, b)) => {
                    let (a, b) = pair(*a, *b);
                    Node::And(a, b)
                }
                (IrKind::Ground(Operator::Or), Node::Or(a, b)) => {
                    let (a, b) = pair(*a, *b);
                    Node::Or(a, b)
                }
                (IrKind::Ground(Operator::Implies), Node::Implies(a, b)) => {
                    let (a, b) = pair(*a, *b);
                    Node::Implies(a, b)
                }
                (IrKind::Ground(Operator::Xor), Node::Xor(a, b)) => {
                    let (a, b) = pair(*a, *b);
                    Node::Xor(a, b)
                }
                _ => panic!("Boolean occurrence must be decoded from its IR kind"),
            }
        })
        .collect();
    Problem {
        identity: problem.identity.clone(),
        group: problem.group.clone(),
        variables: problem.variables,
        atoms: problem.atoms.clone(),
        nodes: decoded,
        assertions: problem.assertions.clone(),
        expected: problem.expected,
    }
}

fn node_expression(
    arena: &mut IrArena,
    real: Sort,
    variables: &[IrId],
    expression: &Expression,
) -> IrId {
    let mut arguments = vec![arena
        .intern_real_constant(real, expression.constant.clone())
        .unwrap()];
    for (index, coefficient) in &expression.terms {
        let variable = variables[usize::try_from(*index).unwrap()];
        arguments.push(
            arena
                .intern_real_scale(variable, coefficient.clone())
                .unwrap(),
        );
    }
    if arguments.len() == 1 {
        arguments[0]
    } else {
        arena.intern_real_add(&arguments).unwrap()
    }
}

fn node_comparison(arena: &mut IrArena, left: IrId, relation: Relation, right: IrId) -> IrId {
    use crate::engine::ir::RealComparison;
    match relation {
        Relation::LessEqual => arena
            .intern_real_compare(RealComparison::Le, left, right)
            .unwrap(),
        Relation::Less => arena
            .intern_real_compare(RealComparison::Lt, left, right)
            .unwrap(),
        Relation::GreaterEqual => arena
            .intern_real_compare(RealComparison::Ge, left, right)
            .unwrap(),
        Relation::Greater => arena
            .intern_real_compare(RealComparison::Gt, left, right)
            .unwrap(),
        Relation::Equal => arena.intern_real_equal(left, right).unwrap(),
        Relation::Distinct => arena.intern_real_distinct(&[left, right]).unwrap(),
    }
}

pub(super) fn node_input(problem: &Problem) -> Rc<Input> {
    let mut context = crate::term::Context::new();
    let boolean = context.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let real = arena.intern_real_sort(&mut context).unwrap();
    let variables: Vec<_> = (0..problem.variables)
        .map(|index| {
            let declaration = context.declare(format!("x{index}"), &[], real).unwrap();
            arena.intern_real_variable(&context, declaration).unwrap()
        })
        .collect();
    let affine = node_expression(
        &mut arena,
        real,
        &variables,
        &Expression {
            terms: vec![
                (0, ExactRational::parse("2").unwrap()),
                (1, ExactRational::parse("-3").unwrap()),
            ],
            constant: ExactRational::parse("7/11").unwrap(),
        },
    );
    let mut terms = variables.clone();
    terms.push(affine);
    let mut atoms = Vec::new();
    let mut atom_nodes = Vec::new();
    let mut fresh = Vec::new();
    for atom in &problem.atoms {
        let left = node_expression(&mut arena, real, &variables, &atom.left);
        let right = node_expression(&mut arena, real, &variables, &atom.right);
        let node = node_comparison(&mut arena, left, atom.relation, right);
        let id = if atom.relation == Relation::Equal {
            arena.intern_equality_atom(left, right).unwrap()
        } else {
            arena.intern_boolean_atom(node).unwrap()
        };
        atoms.push((id, arena.atom(id).unwrap()));
        atom_nodes.push(node);
        if matches!(atom.relation, Relation::Equal | Relation::Distinct) {
            for relation in [Relation::Less, Relation::Greater] {
                let node = node_comparison(&mut arena, left, relation, right);
                let id = arena.intern_boolean_atom(node).unwrap();
                fresh.push((id, arena.atom(id).unwrap()));
            }
        }
    }
    let boolean_nodes = boolean_nodes(&mut arena, boolean, problem, &atom_nodes);
    let mut roots: Vec<_> = problem
        .assertions
        .iter()
        .map(|&index| boolean_nodes[index])
        .collect();
    roots.extend(terms.iter().copied());
    roots.extend(atom_nodes);
    for &(_, kind) in &fresh {
        let AtomKind::Boolean(node) = kind else {
            panic!("strict Boolean atom")
        };
        roots.push(node);
    }
    let checked = arena.freeze_real_problem(&roots).unwrap();
    checked.check_arena(&arena).unwrap();
    Rc::new(Input::pure_real(
        RefCell::new(arena),
        real,
        boolean,
        variables,
        terms,
        FxHashMap::default(),
        atoms,
        fresh,
        boolean_nodes,
    ))
}

// The existing solver helper encodes this decoded problem whenever nodes are present.
// All original assertions are still independently evaluated from the fixture input.

#[test]
fn hub_real_node_surface_values_and_original_assertions() {
    use crate::term::Operator;
    let problem = parse_problem("node_surface\tstrict_chains\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/100;E:0,1:0:0,0:0;L:1,0:0:0,0:1;G:1,0:0:0,0:0;D:1,0:0:0,0:1\ta,0;a,1;a,2;a,3;a,4;a,5\t0,1,2,3,4,5\tsat");
    let mut input = Rc::try_unwrap(node_input(&problem)).ok().unwrap();
    let x = input.variables[0];
    let y = input.variables[1];
    let boolean = input
        .arena
        .borrow()
        .view(input.boolean_nodes[0])
        .unwrap()
        .sort;
    let (affine, zero) = {
        let mut arena = input.arena.borrow_mut();
        let zero = arena
            .intern_real_constant(input.real, constant("0").constant)
            .unwrap();
        let two_y = arena.intern_real_scale(y, constant("2").constant).unwrap();
        let difference = arena.intern_real_subtract(x, two_y).unwrap();
        let negated = arena.intern_real_negate(difference).unwrap();
        let factor = arena
            .intern_real_constant(input.real, constant("3").constant)
            .unwrap();
        let three = arena.intern_real_mul(negated, factor).unwrap();
        let divisor = arena
            .intern_real_constant(input.real, constant("-3/2").constant)
            .unwrap();
        let scaled = arena.intern_real_div(three, divisor).unwrap();
        let offset = arena
            .intern_real_constant(input.real, constant("7/11").constant)
            .unwrap();
        let sum = arena.intern_real_add(&[scaled, y, offset]).unwrap();
        let yes = arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let no = arena
            .intern_ground(Operator::BoolConst(false), boolean, &[])
            .unwrap();
        let affine = arena.intern_real_ite(yes, sum, zero).unwrap();
        let zero = arena.intern_real_ite(no, sum, zero).unwrap();
        (affine, zero)
    };
    *input.terms.last_mut().unwrap() = affine;
    input.terms.push(zero);
    assert!(input.forms.is_empty());
    let input = Rc::new(input);
    let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let point = model(solver.theory(), &input);
    assert!(original_assertions_hold(&problem, &point));
    let independent = |value: &ExactRational| value.to_string().parse::<rug::Rational>().unwrap();
    let TheoryValueKind::Real(value) = solver.theory().value(affine).unwrap().kind else {
        panic!("Real affine value")
    };
    let expected =
        independent(&point[0]) * 2 - independent(&point[1]) * 3 + rug::Rational::from((7, 11));
    assert_eq!(independent(&value), expected);
    assert_eq!(
        solver.theory().value(zero).unwrap().kind,
        TheoryValueKind::Real(constant("0").constant)
    );
    verify_conflicts(solver.theory_mut());
}

#[test]
fn real_reader_handles_deep_and_shared_dags_and_rejects_non_affine_nodes() {
    let problem = parse_problem("reader\tconjunctions\t2\tG:1,0:0:0,0:0\ta,0\t0,0\tsat");
    let input = node_input(&problem);
    let x = input.variables[0];
    let y = input.variables[1];
    let (deep, shared, conditional, distinct, identical_branches) = {
        let mut arena = input.arena.borrow_mut();
        let mut deep = x;
        for _ in 0..2048 {
            deep = arena.intern_real_negate(deep).unwrap();
        }
        let mut shared = x;
        for _ in 0..100 {
            shared = arena.intern_real_add(&[shared, shared]).unwrap();
        }
        let condition = input.boolean_nodes[0];
        let conditional = arena.intern_real_ite(condition, x, y).unwrap();
        let identical_branches = arena.intern_real_ite(condition, x, x).unwrap();
        let distinct = arena.intern_real_distinct(&[x, y, deep]).unwrap();
        (deep, shared, conditional, distinct, identical_branches)
    };
    let Form::Term(deep) = affine_form(&input, deep).unwrap() else {
        panic!("deep affine term")
    };
    assert_eq!(deep, variable(0));
    let Form::Term(shared) = affine_form(&input, shared).unwrap() else {
        panic!("shared affine term")
    };
    let mut power = constant("1").constant;
    for _ in 0..100 {
        power = power.mul(&constant("2").constant);
    }
    assert_eq!(
        shared,
        Expression {
            terms: vec![(0, power)],
            constant: constant("0").constant
        }
    );
    assert!(
        matches!(affine_form(&input, conditional), Err(HubError::UnknownTerm(id)) if id == conditional)
    );
    assert!(
        matches!(affine_form(&input, distinct), Err(HubError::UnknownTerm(id)) if id == distinct)
    );
    let Form::Term(branch) = affine_form(&input, identical_branches).unwrap() else {
        panic!("equal branches are affine")
    };
    assert_eq!(branch, variable(0));
}

#[test]
fn hub_real_node_generated_problems_match_loop_and_original_assertions() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lra/generated-problems.tsv");
    let fixture = std::fs::read_to_string(path).unwrap();
    let mut equal = 0usize;
    let mut sat = 0usize;
    let mut unsat = 0usize;
    let mut totals = [0usize; 4];
    let mut unsat_clauses = 0usize;
    for line in fixture.lines().skip(2) {
        let problem = parse_problem(line);
        let input = node_input(&problem);
        assert!(input.forms.is_empty());
        for (&(_, kind), original) in input.atoms.iter().zip(&problem.atoms) {
            let (left, relation, right) = comparison(&input, kind).unwrap();
            assert_eq!(
                normalize(&left, relation, &right, problem.variables).unwrap(),
                normalize(
                    &original.left,
                    original.relation,
                    &original.right,
                    problem.variables
                )
                .unwrap(),
                "{} original arithmetic atom",
                problem.identity
            );
        }
        let mut solver = solver(&problem, input.clone(), control(), PIVOT_BUDGET);
        let answer = solver.solve(&[], &mut || false);
        assert_eq!(
            answer,
            problem.expected,
            "{}: {:?}",
            problem.identity,
            solver.unknown_reason()
        );
        equal += 1;
        if answer == SolveResult::Sat {
            assert!(
                original_assertions_hold(&problem, &model(solver.theory(), &input)),
                "{}",
                problem.identity
            );
            sat += 1;
        } else {
            unsat += 1;
            unsat_clauses += solver.theory().arithmetic(ID).cost.conflicts;
        }
        verify_conflicts(solver.theory_mut());
        let cost = &solver.theory().arithmetic(ID).cost;
        let counts = [cost.checks, cost.pivots, cost.conflicts, cost.splits];
        let (loop_answer, loop_counts) = measured_loop(&problem);
        assert_eq!(answer, loop_answer, "{}", problem.identity);
        assert_eq!(counts, loop_counts, "{} counts", problem.identity);
        for (total, count) in totals.iter_mut().zip(counts) {
            *total += count;
        }
    }
    assert_eq!(equal, 5000);
    assert_eq!(sat, 2504);
    assert_eq!(unsat, 2496);
    assert_eq!(totals, [23875, 43015, 4745, 1605]);
    assert_eq!(unsat_clauses, 2721);
    println!("hub_real_nodes problems={equal} sat_original_true={sat} unsat={unsat} checks={} pivots={} conflicts={} accepted={} unsat_clauses={unsat_clauses} unsat_accepted={unsat_clauses} splits={} counts_equal=yes", totals[0], totals[1], totals[2], totals[2], totals[3]);
}
