use std::cell::RefCell;
use std::rc::Rc;

use crate::engine::hash::FxHashMap;
use crate::engine::ir::IrArena;
use crate::session::Session;
use crate::term::Operator;

use super::{Input, LraPlugin};

#[test]
fn integer_model_patching_finds_a_checked_point_without_a_split() {
    use super::integer_join::{check_integer, check_integer_default, JoinAnswer};
    use super::problem::{InputAtom, Node, Problem};
    use crate::engine::lra::atoms::{Expression, Relation};
    use crate::engine::sat::SolveResult;
    let q = |s| crate::exact::ExactRational::parse(s).unwrap();
    let source = Problem {
        identity: "integer-point".into(),
        group: "integer".into(),
        variables: 2,
        atoms: vec![InputAtom {
            left: Expression {
                terms: vec![(0, q("2")), (1, q("-3"))],
                constant: q("0"),
            },
            relation: Relation::Equal,
            right: Expression {
                terms: Vec::new(),
                constant: q("1"),
            },
        }],
        nodes: vec![Node::Atom(0)],
        assertions: vec![0],
        expected: SolveResult::Sat,
    };
    for run in [
        check_integer(&source, super::tests::control(), 1, 100_000),
        check_integer_default(&source, super::tests::control(), 1, 100_000),
    ] {
        assert_eq!(run.raw, SolveResult::Sat);
        assert_eq!(run.costs[3], 0);
        let point = match run.answer {
            JoinAnswer::CheckedSat { values } | JoinAnswer::DefaultSat { values } => values,
            other => panic!("expected an integer model: {other:?}"),
        };
        assert_eq!(point[0].mul(&q("2")).sub(&point[1].mul(&q("3"))), q("1"));
        assert!(point
            .iter()
            .all(|value| value.denominator() == crate::exact::ExactInteger::from(1)));
    }
    let input = super::integer_join::input(&source, &super::tests::control(), false, 1)
        .unwrap_or_else(|_| panic!("arithmetic input"));
    let plugin = LraPlugin::new(super::tests::ID, input, 100_000);
    assert!(!plugin.integer_patching);
}

fn empty_input(with_boolean_node: bool) -> Rc<Input> {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let real = session.declare_sort("Real").unwrap();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let boolean_nodes = if with_boolean_node {
        vec![arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap()]
    } else {
        Vec::new()
    };
    Rc::new(Input::pure_real(
        RefCell::new(arena),
        real,
        boolean,
        Vec::new(),
        Vec::new(),
        FxHashMap::default(),
        Vec::new(),
        Vec::new(),
        boolean_nodes,
    ))
}

#[test]
fn the_constructor_accepts_empty_terms_with_boolean_nodes() {
    let plugin = LraPlugin::new(super::tests::ID, empty_input(true), 0);
    assert_eq!(plugin.atom_count(), 0);
}

#[test]
fn the_constructor_accepts_empty_terms_without_boolean_nodes() {
    let plugin = LraPlugin::new(super::tests::ID, empty_input(false), 0);
    assert_eq!(plugin.atom_count(), 0);
}

#[test]
fn selected_phases_follow_alias_bindings_and_current_arithmetic_state() {
    use super::super::hub::{Combined, TheoryHub};
    use super::super::plugin::{AtomView, CheckEffort, PluginSlot};
    use super::integer_join::input;
    use super::problem::{InputAtom, Node, Problem};
    use crate::engine::lit::{LBool, Var};
    use crate::engine::lra::atoms::{Expression, Relation};
    use crate::engine::theory::{FinalCheck, Theory, TheoryCtx, TheoryRequests};

    let q = |s| crate::exact::ExactRational::parse(s).unwrap();
    let x = Expression {
        terms: vec![(0, q("1"))],
        constant: q("0"),
    };
    let source = Problem {
        identity: "phases".into(),
        group: "native".into(),
        variables: 1,
        atoms: [Relation::LessEqual, Relation::GreaterEqual, Relation::Equal]
            .into_iter()
            .enumerate()
            .map(|(i, relation)| InputAtom {
                left: x.clone(),
                relation,
                right: Expression {
                    terms: Vec::new(),
                    constant: q(if i == 1 { "1" } else { "0" }),
                },
            })
            .collect(),
        nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
        assertions: Vec::new(),
        expected: crate::engine::sat::SolveResult::Sat,
    };
    let control = super::tests::control();
    let input = input(&source, &control, false, 0).unwrap_or_else(|_| panic!("arithmetic input"));
    let id = super::tests::ID;
    let plugin = LraPlugin::new(id, input.clone(), 100);
    let mut hub =
        TheoryHub::<Combined>::new_combined(vec![PluginSlot::Lra(Box::new(plugin))]).unwrap();
    hub.bind_arithmetic(input.clone(), control);
    let alias = input.atoms[2];
    hub.claim_atom(
        alias.0,
        alias.1,
        Var(3).pos(),
        super::super::plugin::PluginId::EUF,
    )
    .unwrap();
    for (&(atom, kind), literal) in input.atoms[..2].iter().zip([Var(3).neg(), Var(4).pos()]) {
        hub.claim_atom(atom, kind, literal, id).unwrap();
        hub.internalize_atom(id, atom).unwrap();
    }
    assert_eq!(hub.preferred_phase(Var(3)), None);
    let mut values = vec![LBool::Undef; 14];
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut cx),
        FinalCheck::Done
    );
    assert_eq!(hub.preferred_phase(Var(3)), None);
    hub.arithmetic_mut(id).model_phases = true;
    assert_eq!(hub.preferred_phase(Var(3)), Some(false));
    assert_eq!(hub.preferred_phase(Var(4)), Some(false));
    assert_eq!(hub.preferred_phase(Var(0)), None);
    assert_eq!(hub.preferred_phase(Var(u32::MAX)), None);
    hub.push_level();
    values[Var(4).pos().index()] = LBool::True;
    values[Var(4).neg().index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 64);
    hub.assert_lits(&[Var(4).pos()], &mut cx);
    assert_eq!(hub.preferred_phase(Var(3)), Some(true));
    assert_eq!(hub.preferred_phase(Var(4)), Some(true));
    hub.pop_levels(1);
    assert_eq!(hub.preferred_phase(Var(3)), None);
    values.fill(LBool::Undef);
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut cx),
        FinalCheck::Done
    );
    let plugin = hub.arithmetic_mut(id);
    let local = plugin
        .solver
        .intern(
            &x,
            Relation::GreaterEqual,
            &Expression {
                terms: Vec::new(),
                constant: q("2"),
            },
        )
        .unwrap();
    let view = AtomView {
        id: plugin.new_atom_id(),
        kind: input.atoms[0].1,
        lit: Var(6).neg(),
        owner: id,
    };
    plugin.bind(view, local).unwrap();
    hub.claim_atom(view.id, view.kind, view.lit, id).unwrap();
    assert_eq!(hub.preferred_phase(Var(6)), Some(true));
}

#[test]
fn configured_arithmetic_phases_keep_a_satisfying_relaxation_point_in_the_model() {
    use super::integer_join::input;
    use super::problem::{InputAtom, Node, Problem};
    use crate::engine::lra::atoms::loop_tests::encode_boolean_problem;
    use crate::engine::lra::atoms::{Expression, Relation};
    use crate::engine::sat::{SolveResult, Solver};

    let q = |s| crate::exact::ExactRational::parse(s).unwrap();
    let variable = |i| Expression {
        terms: vec![(i, q("1"))],
        constant: q("0"),
    };
    let constant = |s| Expression {
        terms: Vec::new(),
        constant: q(s),
    };
    let source = Problem {
        identity: "phases".into(),
        group: "native".into(),
        variables: 2,
        atoms: vec![
            InputAtom {
                left: variable(0),
                relation: Relation::GreaterEqual,
                right: constant("1"),
            },
            InputAtom {
                left: variable(0),
                relation: Relation::LessEqual,
                right: constant("0"),
            },
            InputAtom {
                left: variable(1),
                relation: Relation::Equal,
                right: constant("0"),
            },
        ],
        nodes: vec![Node::Atom(0), Node::Atom(1), Node::Or(0, 1), Node::Atom(2)],
        assertions: vec![2, 3],
        expected: SolveResult::Sat,
    };
    let control = super::tests::control();
    let input = input(&source, &control, false, 0).unwrap_or_else(|_| panic!("arithmetic input"));
    let mut hub = super::tests::hub(input.clone(), control, 100_000);
    super::runtime::Search::ModelPhases(None).configure(hub.arithmetic_mut(super::ARITHMETIC));
    let plugin = hub.arithmetic(super::ARITHMETIC);
    let count = plugin.solver.table().atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| plugin.physical(plugin.prepared[atom]))
        .collect();
    let mut solver = Solver::new(hub);
    for _ in 0..count {
        let variable = solver.new_var();
        solver.set_theory_var(variable);
    }
    encode_boolean_problem(&source, &atoms, &mut solver);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let model = solver
        .theory()
        .arithmetic(super::ARITHMETIC)
        .solver
        .model()
        .unwrap();
    assert_eq!(model.values, [q("0"), q("0")]);
}

#[test]
fn integer_model_phases_follow_a_feasible_root_bound() {
    use super::integer_join::JoinAnswer;
    for (line, expected) in [
        (
            "zero\tphase\t1\tG:1:0:0:0;E:1:0:0:0;E:1:0:0:1\ta,0;a,1;a,2;|,1,2\t0,3\tsat",
            0,
        ),
        (
            "positive\tphase\t1\tg:1:0:0:0;E:1:0:0:1;E:1:0:0:2\ta,0;a,1;a,2;|,1,2\t0,3\tsat",
            1,
        ),
    ] {
        let problem = crate::engine::lra::atoms::loop_tests::parse_problem(line);
        let run =
            super::integer_join::check_integer_default(&problem, super::tests::control(), 1, 100);
        let JoinAnswer::DefaultSat { values } = run.answer else {
            panic!("integer model must be found: {:?}", run.answer);
        };
        assert_eq!(values[0], super::rational(expected));
    }
}

#[test]
fn controlled_construction_returns_a_typed_stop_before_atom_binding() {
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    });
    assert!(matches!(
        LraPlugin::new_controlled(super::tests::ID, empty_input(false), 0, &control),
        Err(crate::check_control::StopReason::TimedOut)
    ));
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_graph_propagates_conditional_literals_across_searches() {
    use super::super::plugin::{ExplanationKey, TheoryPlugin};
    use super::integer_join::input;
    use super::problem::{encode_boolean_problem_checked, InputAtom, Node, Problem};
    use crate::check_control::CheckControl;
    use crate::engine::lra::atoms::{Expression, Relation};
    use crate::engine::sat::{SolveResult, Solver};
    use crate::engine::theory::Theory;
    use crate::query::CheckLimits;
    let atom = |a, b, value| InputAtom {
        left: Expression {
            terms: vec![(a, super::rational(1)), (b, super::rational(-1))],
            constant: super::rational(0),
        },
        relation: Relation::LessEqual,
        right: Expression {
            terms: Vec::new(),
            constant: super::rational(value),
        },
    };
    let problem = Problem {
        identity: "paths".into(),
        group: "test".into(),
        variables: 3,
        atoms: vec![atom(0, 1, 1), atom(1, 2, 2), atom(0, 2, 3)],
        nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
        assertions: Vec::new(),
        expected: SolveResult::Sat,
    };
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = input(&problem, &control, true, 1000).unwrap_or_else(|_| panic!("input"));
    let hub =
        super::runtime::controlled_default_integer_hub(input.clone(), control.clone(), 100_000)
            .unwrap();
    let plugin = hub.arithmetic(super::ARITHMETIC);
    assert!(plugin.solver.uses_difference());
    let count = plugin.solver.table().atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| plugin.physical(plugin.prepared[atom]))
        .collect();
    let mut solver = Solver::new(hub);
    for _ in 0..count {
        let variable = solver.new_var();
        solver.set_theory_var(variable);
    }
    encode_boolean_problem_checked(&problem, &atoms, &mut solver, |_, _| control.poll()).unwrap();
    assert_eq!(
        solver.solve(&[atoms[0], atoms[1]], &mut || false),
        SolveResult::Sat
    );
    assert!(solver.stats().theory_propagations > 0);
    let saved = solver
        .theory()
        .arithmetic(super::ARITHMETIC)
        .path_reasons
        .clone();
    assert!(saved
        .iter()
        .any(|premises| premises.contains(&atoms[0]) && premises.contains(&atoms[1])));
    let plugin = solver.theory_mut().arithmetic_mut(super::ARITHMETIC);
    for (index, expected) in saved.iter().enumerate() {
        let mut explained = Vec::new();
        plugin.explain(
            ExplanationKey((1 << 31) | u32::try_from(index).unwrap()),
            &mut explained,
        );
        assert_eq!(&explained, expected);
    }
    solver.theory_mut().push_level();
    solver
        .theory_mut()
        .arithmetic_mut(super::ARITHMETIC)
        .path_reasons
        .push(vec![atoms[0]]);
    solver.theory_mut().pop_levels(1);
    let mut live = Vec::new();
    solver.theory_mut().explain(atoms[2], &mut live);
    assert_eq!(
        live.into_iter().collect::<std::collections::BTreeSet<_>>(),
        [atoms[0], atoms[1]].into_iter().collect()
    );
    assert_eq!(
        solver.solve(&[atoms[0], !atoms[1], atoms[2]], &mut || false),
        SolveResult::Sat
    );
    assert_eq!(
        solver.solve(&[atoms[0], atoms[1], !atoms[2]], &mut || false),
        SolveResult::Unsat
    );
}

#[cfg(not(feature = "certify"))]
#[test]
fn path_explanations_restore_the_push_time_length_on_pop() {
    use super::super::plugin::{ExplanationKey, TheoryPlugin};
    use crate::engine::lit::Var;
    let mut plugin = LraPlugin::new(super::tests::ID, empty_input(false), 100);
    plugin
        .solver
        .enable_difference(&crate::check_control::CheckControl::new(
            &crate::query::CheckLimits::default(),
        ))
        .unwrap();
    plugin.path_reasons.push(vec![Var(0).pos()]);
    plugin.push_level();
    plugin.path_reasons.push(vec![Var(1).pos()]);
    plugin.push_level();
    plugin.path_reasons.push(vec![Var(2).pos()]);
    plugin.pop_levels(0);
    assert_eq!(plugin.path_reasons.len(), 3);
    plugin.pop_levels(1);
    assert_eq!(
        plugin.path_reasons,
        vec![vec![Var(0).pos()], vec![Var(1).pos()]]
    );
    let mut explained = Vec::new();
    plugin.explain(ExplanationKey((1 << 31) | 1), &mut explained);
    assert_eq!(explained, vec![Var(1).pos()]);
    plugin.push_level();
    plugin.path_reasons.push(vec![Var(3).pos()]);
    plugin.pop_levels(2);
    assert_eq!(plugin.path_reasons, vec![vec![Var(0).pos()]]);
    assert!(plugin.path_marks.is_empty());
    let mut explained = Vec::new();
    plugin.explain(ExplanationKey(1 << 31), &mut explained);
    assert_eq!(explained, vec![Var(0).pos()]);
}

#[test]
fn graph_incomplete_reasons_do_not_claim_a_pivot_budget() {
    use super::super::plugin::{IncompleteKind, PluginCheck};
    use super::DifferenceIncomplete;
    for (reason, kind) in [
        (
            DifferenceIncomplete::UnsupportedBound,
            IncompleteKind::LraDifferenceUnsupportedBound,
        ),
        (
            DifferenceIncomplete::WorkBudget,
            IncompleteKind::LraDifferenceWorkBudget,
        ),
    ] {
        let mut plugin = LraPlugin::new(super::tests::ID, empty_input(false), 100);
        assert_eq!(
            plugin.difference_incomplete(reason),
            PluginCheck::Incomplete(kind)
        );
        assert_eq!(plugin.interrupted, Some(kind));
        let reason = crate::engine::sat::SolveUnknown::<_, ()>::Incomplete(
            super::super::plugin::HubIncompleteReason {
                plugin: super::ARITHMETIC,
                kind,
            },
        );
        assert!(!super::runtime::exhausted_attempt(
            Some(&reason),
            100,
            Some(100)
        ));
    }
}

#[cfg(not(feature = "certify"))]
fn root_selection_solver(
    problem: &super::problem::Problem,
) -> (
    crate::engine::sat::Solver<super::super::hub::TheoryHub<super::super::hub::Combined>>,
    Rc<crate::check_control::CheckControl>,
) {
    use crate::check_control::CheckControl;
    use crate::engine::sat::Solver;
    let control = Rc::new(CheckControl::new(&crate::query::CheckLimits::default()));
    let input = super::integer_join::input(problem, &control, true, 1000)
        .unwrap_or_else(|_| panic!("input"));
    let hub = super::runtime::controlled_hub(input.clone(), control.clone(), 100_000).unwrap();
    let plugin = hub.arithmetic(super::ARITHMETIC);
    let count = plugin.solver.table().atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| plugin.physical(plugin.prepared[atom]))
        .collect();
    let mut solver = Solver::new(hub);
    for _ in 0..count {
        let variable = solver.new_var();
        solver.set_theory_var(variable);
    }
    super::problem::encode_boolean_problem_checked(problem, &atoms, &mut solver, |_, _| {
        control.poll()
    })
    .unwrap();
    assert!(solver
        .theory()
        .arithmetic(super::ARITHMETIC)
        .solver
        .assertion_order()
        .is_empty());
    (solver, control)
}

#[cfg(not(feature = "certify"))]
fn root_selection_problem() -> super::problem::Problem {
    use super::problem::{InputAtom, Node, Problem};
    use crate::engine::lra::atoms::{Expression, Relation};
    Problem {
        identity: "root".into(),
        group: "test".into(),
        variables: 1,
        atoms: [Relation::GreaterEqual, Relation::LessEqual]
            .into_iter()
            .map(|relation| InputAtom {
                left: Expression {
                    terms: vec![(0, super::rational(1))],
                    constant: super::rational(0),
                },
                relation,
                right: Expression::zero(),
            })
            .collect(),
        nodes: vec![Node::Atom(0), Node::Atom(1)],
        assertions: vec![0, 1],
        expected: crate::engine::sat::SolveResult::Sat,
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn unary_bounds_skip_difference_setup() {
    use crate::check_control::CheckControl;
    let (mut solver, _) = root_selection_solver(&root_selection_problem());
    let reads = Rc::new(std::cell::Cell::new(0));
    let clock = reads.clone();
    let control = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..Default::default()
        },
        move || {
            clock.set(clock.get() + 1);
            std::time::Duration::ZERO
        },
    );
    let before = reads.get();
    solver
        .theory_mut()
        .arithmetic_mut(super::ARITHMETIC)
        .select_integer_difference(&control)
        .unwrap();
    assert_eq!(reads.get(), before);
    assert!(!solver
        .theory()
        .arithmetic(super::ARITHMETIC)
        .solver
        .uses_difference());
}

#[cfg(not(feature = "certify"))]
#[test]
fn disabled_difference_levels_do_not_allocate_explanation_marks() {
    use super::super::plugin::TheoryPlugin;
    let mut plugin = LraPlugin::new(super::tests::ID, empty_input(false), 0);
    plugin.push_level();
    plugin.push_level();
    assert!(plugin.path_marks.is_empty());
    plugin.pop_levels(1);
    assert!(plugin.path_marks.is_empty());
    plugin.pop_levels(1);
    assert!(plugin.path_marks.is_empty());
}

mod integer_combination_admissions {
    use super::super::integer_combinations::tests::{control, coupled_problem, equality, q};
    use super::super::integer_join::{check_integer, check_integer_default, JoinAnswer};
    use super::super::problem::{InputAtom, Node};
    use crate::engine::lra::atoms::Expression;
    use crate::engine::sat::SolveResult;
    use crate::engine::theory::lia::IntegerAtom;

    #[test]
    fn checked_splits_preserve_sat_with_inactive_fractional_row_combinations() {
        let mut problem = coupled_problem(1, false);
        problem.variables = 2;
        problem.atoms = [
            equality(&[(0, 1), (1, 1)], 0),
            equality(&[(0, 1), (1, -1)], 1),
            equality(&[(0, 2), (1, 1)], 1),
        ]
        .into_iter()
        .map(|atom| {
            let IntegerAtom::Atom {
                terms,
                value,
                relation,
            } = atom
            else {
                unreachable!()
            };
            InputAtom {
                left: Expression {
                    terms,
                    constant: q("0"),
                },
                relation,
                right: Expression {
                    terms: Vec::new(),
                    constant: value,
                },
            }
        })
        .collect();
        problem.nodes = vec![
            Node::Atom(0),
            Node::Not(0),
            Node::Or(0, 1),
            Node::Atom(1),
            Node::Not(3),
            Node::Or(3, 4),
            Node::Atom(2),
        ];
        problem.assertions = vec![2, 5, 6];
        let result = check_integer(&problem, control(), 32, 100_000);
        assert_eq!(result.raw, SolveResult::Sat);
        assert!(matches!(result.answer, JoinAnswer::CheckedSat { .. }));
        assert!(result.costs[3] > 0, "{result:?}");
        assert_eq!(
            check_integer_default(&problem, control(), 32, 100_000).raw,
            SolveResult::Sat
        );
    }

    #[test]
    fn a_derived_form_refutes_unbounded_integer_parity_with_one_checked_split() {
        let problem = coupled_problem(1, false);
        let result = check_integer(&problem, control(), 1, 100_000);
        assert_eq!(result.raw, SolveResult::Unsat);
        assert!(matches!(result.answer, JoinAnswer::CheckedUnsat));
        assert_eq!(
            check_integer_default(&problem, control(), 1, 100_000).raw,
            SolveResult::Unsat
        );
    }
}
