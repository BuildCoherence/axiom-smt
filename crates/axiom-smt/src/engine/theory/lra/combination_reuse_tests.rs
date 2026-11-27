use super::super::problem::Node;
use super::tests::{control, interfaces, problem};
use super::*;
use crate::query::CheckLimits;

#[test]
fn retained_combination_uses_current_integer_columns() {
    let mut preparation = Preparation::new();
    for domain in [Domain::Real, Domain::Integer, Domain::Real] {
        let integers = if domain == Domain::Integer {
            BTreeSet::from([0, 1])
        } else {
            BTreeSet::new()
        };
        let answer = run_reusing(
            problem(),
            &interfaces(domain),
            &integers,
            control(),
            &mut preparation,
        )
        .unwrap();
        assert_eq!(
            answer.answer,
            if domain == Domain::Integer {
                SolveResult::Unsat
            } else {
                SolveResult::Sat
            }
        );
        if answer.answer == SolveResult::Sat {
            assert_eq!(
                answer.values,
                vec![
                    super::super::rational(1)
                        .div(&super::super::rational(2))
                        .unwrap();
                    2
                ]
            );
        }
    }
}

fn one_column() -> Problem {
    let mut current = problem();
    current.variables = 1;
    for (index, atom) in current.atoms.iter_mut().enumerate() {
        atom.left.terms = vec![(0, super::super::rational(1))];
        atom.left.constant = super::super::rational(0);
        atom.right.terms.clear();
        atom.right.constant = super::super::rational(index as i64);
    }
    current.assertions = vec![0];
    current
}

#[test]
fn retained_combination_rebuilds_current_roots_and_boolean_nodes() {
    let mut preparation = Preparation::new();
    let interfaces = vec![interfaces(Domain::Real).remove(0)];
    for roots in [vec![0], vec![1], vec![0, 1]] {
        let mut current = one_column();
        current.assertions = roots.clone();
        let answer = run_reusing(
            current,
            &interfaces,
            &BTreeSet::new(),
            control(),
            &mut preparation,
        )
        .unwrap();
        if roots.len() == 2 {
            assert_eq!(answer.answer, SolveResult::Unsat);
        } else {
            assert_eq!(answer.answer, SolveResult::Sat);
            assert_eq!(answer.values, vec![super::super::rational(roots[0] as i64)]);
        }
    }
    let mut current = one_column();
    current.nodes.push(Node::Not(0));
    current.assertions = vec![2, 1];
    let answer = run_reusing(
        current,
        &interfaces,
        &BTreeSet::new(),
        control(),
        &mut preparation,
    )
    .unwrap();
    assert_eq!(answer.answer, SolveResult::Sat);
    assert_eq!(answer.values, vec![super::super::rational(1)]);
}

#[test]
fn retained_combination_checks_changed_atoms_and_variable_counts() {
    let mut preparation = Preparation::new();
    assert_eq!(
        run_reusing(
            problem(),
            &interfaces(Domain::Real),
            &BTreeSet::new(),
            control(),
            &mut preparation
        )
        .unwrap()
        .answer,
        SolveResult::Sat
    );
    let one = vec![interfaces(Domain::Real).remove(0)];
    let mut current = one_column();
    current.atoms[0].right.constant = super::super::rational(2);
    let answer = run_reusing(current, &one, &BTreeSet::new(), control(), &mut preparation).unwrap();
    assert_eq!(answer.answer, SolveResult::Sat);
    assert_eq!(answer.values, vec![super::super::rational(2)]);
    let mut current = one_column();
    current.atoms[0].right.constant = super::super::rational(2);
    current.atoms.swap(0, 1);
    let answer = run_reusing(current, &one, &BTreeSet::new(), control(), &mut preparation).unwrap();
    assert_eq!(answer.answer, SolveResult::Sat);
    assert_eq!(answer.values, vec![super::super::rational(1)]);
    assert_eq!(
        run_reusing(
            problem(),
            &interfaces(Domain::Real),
            &BTreeSet::new(),
            control(),
            &mut preparation
        )
        .unwrap()
        .values,
        vec![
            super::super::rational(1)
                .div(&super::super::rational(2))
                .unwrap();
            2
        ]
    );
}

#[test]
fn retained_combination_recovers_after_invalid_or_stopped_requests() {
    let mut preparation = Preparation::new();
    assert_eq!(
        run_reusing(
            problem(),
            &interfaces(Domain::Real),
            &BTreeSet::new(),
            control(),
            &mut preparation
        )
        .unwrap()
        .answer,
        SolveResult::Sat
    );
    let mut invalid = interfaces(Domain::Real);
    invalid[0].column = 2;
    assert!(run_reusing(
        problem(),
        &invalid,
        &BTreeSet::new(),
        control(),
        &mut preparation
    )
    .is_err());
    assert_eq!(
        run_reusing(
            problem(),
            &interfaces(Domain::Real),
            &BTreeSet::new(),
            control(),
            &mut preparation
        )
        .unwrap()
        .answer,
        SolveResult::Sat
    );
    let stopped = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(0));
    assert!(run_reusing(
        problem(),
        &interfaces(Domain::Real),
        &BTreeSet::new(),
        stopped,
        &mut preparation
    )
    .is_err());
    assert_eq!(
        run_reusing(
            problem(),
            &interfaces(Domain::Integer),
            &BTreeSet::from([0, 1]),
            control(),
            &mut preparation
        )
        .unwrap()
        .answer,
        SolveResult::Unsat
    );
}

#[test]
fn retained_combination_can_decide_with_a_smaller_work_allowance() {
    let interfaces = interfaces(Domain::Real);
    let mut recovered = false;
    let mut saw_search_stop = false;
    for work in 0..512 {
        let mut preparation = Preparation::new();
        assert_eq!(
            run_reusing(
                problem(),
                &interfaces,
                &BTreeSet::new(),
                control(),
                &mut preparation
            )
            .unwrap()
            .answer,
            SolveResult::Sat
        );
        assert_eq!(
            run(problem(), &interfaces, &BTreeSet::new(), control())
                .unwrap()
                .answer,
            SolveResult::Sat
        );
        let warm = run_reusing(
            problem(),
            &interfaces,
            &BTreeSet::new(),
            Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work)),
            &mut preparation,
        );
        let cold = run(
            problem(),
            &interfaces,
            &BTreeSet::new(),
            Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work)),
        );
        if let Ok(answer) = &warm {
            saw_search_stop |= answer.answer == SolveResult::Unknown;
            if answer.answer == SolveResult::Sat {
                assert_eq!(
                    answer.values,
                    vec![
                        super::super::rational(1)
                            .div(&super::super::rational(2))
                            .unwrap();
                        2
                    ]
                );
                recovered |= !cold
                    .as_ref()
                    .is_ok_and(|answer| answer.answer == SolveResult::Sat);
            }
        }
        assert_eq!(
            run_reusing(
                problem(),
                &interfaces,
                &BTreeSet::new(),
                control(),
                &mut preparation
            )
            .unwrap()
            .answer,
            SolveResult::Sat
        );
    }
    assert!(recovered);
    assert!(saw_search_stop);
}
