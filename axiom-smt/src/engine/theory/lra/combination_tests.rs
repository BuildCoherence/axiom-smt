use super::super::problem::Node;
use super::*;
use crate::query::CheckLimits;

pub(super) fn problem() -> Problem {
    let expression = |terms| Expression {
        terms,
        constant: super::super::rational(0),
    };
    Problem {
        identity: "combination".into(),
        group: "test".into(),
        variables: 2,
        atoms: vec![
            InputAtom {
                left: expression(vec![
                    (0, super::super::rational(1)),
                    (1, super::super::rational(1)),
                ]),
                relation: Relation::Equal,
                right: Expression {
                    terms: vec![],
                    constant: super::super::rational(1),
                },
            },
            InputAtom {
                left: expression(vec![
                    (0, super::super::rational(1)),
                    (1, super::super::rational(-1)),
                ]),
                relation: Relation::Equal,
                right: Expression::zero(),
            },
        ],
        nodes: vec![Node::Atom(0), Node::Atom(1)],
        assertions: vec![0, 1],
        expected: SolveResult::Unknown,
    }
}
pub(super) fn interfaces(sort: Domain) -> Vec<Interface> {
    vec![
        Interface {
            sort,
            column: 0,
            function: 0,
            arguments: vec![],
        },
        Interface {
            sort,
            column: 1,
            function: 1,
            arguments: vec![],
        },
    ]
}
pub(super) fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn deferred_integer_feasibility_is_never_done() {
    let run = run(
        problem(),
        &interfaces(Domain::Integer),
        &BTreeSet::from([0, 1]),
        control(),
    )
    .unwrap();
    assert_eq!(run.answer, SolveResult::Unsat);
}
#[test]
fn real_columns_are_not_strengthened_to_integer_columns() {
    let run = run(
        problem(),
        &interfaces(Domain::Real),
        &BTreeSet::new(),
        control(),
    )
    .unwrap();
    assert_eq!(run.answer, SolveResult::Sat);
    assert_eq!(
        run.values,
        vec![
            super::super::rational(1)
                .div(&super::super::rational(2))
                .unwrap();
            2
        ]
    );
}
#[test]
fn interface_integrality_must_match_its_source_column() {
    assert!(run(
        problem(),
        &interfaces(Domain::Real),
        &BTreeSet::from([0, 1]),
        control()
    )
    .is_err());
}

fn predicate_problem(equal: bool) -> Problem {
    let variable = |column| Expression {
        terms: vec![(column, super::super::rational(1))],
        constant: super::super::rational(0),
    };
    Problem {
        identity: "predicate combination".into(),
        group: "test".into(),
        variables: 4,
        atoms: vec![
            InputAtom {
                left: variable(0),
                relation: if equal {
                    Relation::Equal
                } else {
                    Relation::Distinct
                },
                right: variable(1),
            },
            InputAtom {
                left: variable(2),
                relation: Relation::GreaterEqual,
                right: Expression {
                    terms: vec![],
                    constant: super::super::rational(1),
                },
            },
            InputAtom {
                left: variable(3),
                relation: Relation::GreaterEqual,
                right: Expression {
                    terms: vec![],
                    constant: super::super::rational(1),
                },
            },
        ],
        nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2), Node::Not(2)],
        assertions: vec![0, 1, 3],
        expected: SolveResult::Unknown,
    }
}

fn predicates() -> Vec<Predicate> {
    vec![
        Predicate {
            function: 20,
            arguments: vec![0],
            truth_atom: 1,
        },
        Predicate {
            function: 20,
            arguments: vec![1],
            truth_atom: 2,
        },
    ]
}

#[test]
fn prepared_input_retains_the_context_for_new_boolean_atoms() {
    let parent = control();
    let (input, mut context) =
        super::super::integer_join::input_with_context(&problem(), &parent, false, usize::MAX)
            .unwrap_or_else(|_| panic!("input"));
    assert_eq!(context.bool_sort(), input.boolean);
    let declaration = context.declare("predicate", &[], input.boolean).unwrap();
    let mut arena = input.arena.borrow_mut();
    let source = arena
        .intern_application(declaration, &[], input.boolean, &[])
        .unwrap();
    let atom = arena.intern_boolean_atom(source).unwrap();
    assert_eq!(arena.atom(atom).unwrap(), AtomKind::Boolean(source));
    let stopped = parent.within_work(0);
    assert!(super::super::integer_join::input_with_context(
        &problem(),
        &stopped,
        false,
        usize::MAX
    )
    .is_err());
    assert!(parent.poll().is_ok());
}

#[test]
fn boolean_congruence_rejects_opposite_results_at_equal_arguments() {
    for sort in [Domain::Integer, Domain::Real] {
        let integer = if sort == Domain::Integer {
            BTreeSet::from([0, 1])
        } else {
            BTreeSet::new()
        };
        let result = run_with_predicates(
            predicate_problem(true),
            &interfaces(sort),
            &predicates(),
            &integer,
            control(),
        )
        .unwrap();
        assert_eq!(result.answer, SolveResult::Unsat);
    }
}

#[test]
fn boolean_predicates_follow_their_own_sat_truth_atoms() {
    let result = run_with_predicates(
        predicate_problem(false),
        &interfaces(Domain::Real),
        &predicates(),
        &BTreeSet::new(),
        control(),
    )
    .unwrap();
    assert_eq!(result.answer, SolveResult::Sat);
    assert_ne!(result.values[0], result.values[1]);
    assert!(result.values[2] >= super::super::rational(1));
    assert!(result.values[3] < super::super::rational(1));
}

#[test]
fn predicate_interfaces_reject_foreign_indices_and_function_collisions() {
    for predicate in [
        Predicate {
            function: 20,
            arguments: vec![2],
            truth_atom: 1,
        },
        Predicate {
            function: 20,
            arguments: vec![0],
            truth_atom: 3,
        },
        Predicate {
            function: 0,
            arguments: vec![0],
            truth_atom: 1,
        },
    ] {
        let parent = control();
        assert!(run_with_predicates(
            predicate_problem(false),
            &interfaces(Domain::Real),
            &[predicate],
            &BTreeSet::new(),
            parent.clone()
        )
        .is_err());
        assert!(parent.poll().is_ok());
    }
}
#[test]
fn a_variable_order_mismatch_is_an_internal_error() {
    let control = control();
    let input = super::super::integer_join::input(&problem(), &control, false, usize::MAX)
        .unwrap_or_else(|_| panic!("input"));
    let hub = super::super::runtime::controlled_hub(input, control, usize::MAX).unwrap();
    let mut solver = Solver::new_with_certificate(hub, UnplacedSink);
    solver.new_var();
    assert_eq!(
        initialize_variables(&mut solver, 1),
        Err("native SAT variable order".into())
    );
}

#[test]
fn stopping_a_pending_append_leaves_the_completed_prefix_intact() {
    let token = crate::query::CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let mut problem = problem();
    problem.variables = 3;
    let mut input = super::super::integer_join::input(&problem, &control, false, usize::MAX)
        .unwrap_or_else(|_| panic!("input"));
    Rc::get_mut(&mut input).unwrap().terms.clear();
    let mut hub =
        super::super::runtime::controlled_hub(input.clone(), control.clone(), usize::MAX).unwrap();
    hub.arithmetic_mut(super::super::ARITHMETIC).dynamic_atoms = true;
    let mut interfaces = interfaces(Domain::Real);
    interfaces.push(Interface {
        sort: Domain::Real,
        column: 2,
        function: 2,
        arguments: vec![],
    });
    let nodes = interfaces
        .iter()
        .map(|it| {
            hub.intern_term(
                input.variables[it.column as usize],
                input.real,
                ENodeRole::Shared,
                FuncId(it.function),
                &[],
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    let count = hub
        .arithmetic(super::super::ARITHMETIC)
        .solver
        .table()
        .atom_count();
    let mut solver = Solver::new_with_certificate(hub, UnplacedSink);
    initialize_variables(&mut solver, count).unwrap();
    let arrangement = Arrangement {
        input: &input,
        interfaces: &interfaces,
        nodes: &nodes,
        variables: 3,
        integer: false,
        control: &control,
    };
    arrangement.pair(&mut solver, 0, 1).unwrap();
    let atoms = solver
        .theory()
        .arithmetic(super::super::ARITHMETIC)
        .solver
        .table()
        .atom_count();
    token.cancel();
    assert!(arrangement.pair(&mut solver, 1, 2).is_err());
    assert_eq!(
        solver
            .theory()
            .arithmetic(super::super::ARITHMETIC)
            .solver
            .table()
            .atom_count(),
        atoms
    );
}

#[test]
fn malformed_interface_positions_refuse_before_interning() {
    let mut bad = interfaces(Domain::Real);
    bad[0].arguments = vec![0];
    assert!(run(problem(), &bad, &BTreeSet::new(), control()).is_err());
    bad[0].arguments.clear();
    bad[0].column = 2;
    assert!(run(problem(), &bad, &BTreeSet::new(), control()).is_err());
}
