use std::rc::Rc;

use crate::engine::lra::atoms::Expression;
use crate::engine::sat::SolveResult;
use crate::query::{CancellationToken, CheckLimits};

use super::super::integer_join::{
    check_integer, check_integer_default, input, CheckedIntegerSearch, JoinAnswer,
};
use super::super::problem::{InputAtom, Node, Problem};
use super::*;

pub(in crate::engine::theory::lra) fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

pub(in crate::engine::theory::lra) fn equality(terms: &[(u32, i64)], value: i64) -> IntegerAtom {
    IntegerAtom::Atom {
        terms: terms
            .iter()
            .map(|&(variable, coefficient)| (variable, rational(ExactInteger::from(coefficient))))
            .collect(),
        value: rational(ExactInteger::from(value)),
        relation: Relation::Equal,
    }
}

pub(in crate::engine::theory::lra) fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn records(atoms: Vec<IntegerAtom>) -> BTreeMap<u32, IntegerAtom> {
    atoms
        .into_iter()
        .enumerate()
        .map(|(index, atom)| (u32::try_from(index * 2).unwrap(), atom))
        .collect()
}

#[test]
fn parallel_forms_preserve_signs_and_decline_coarse_or_fractional_coefficients() {
    let terms = |a: &str, b: &str| vec![(0, q(a)), (1, q(b))];
    for (a, b, expected) in [
        ("273000", "-245001", terms("39", "-35")),
        ("-273000", "245001", terms("39", "-35")),
        ("2450001", "-2830000", terms("245", "-283")),
        ("71", "73", terms("1", "1")),
    ] {
        assert_eq!(
            parallel_form(&terms(a, b), &control()).unwrap(),
            Some(expected)
        );
    }
    for source in [terms("2", "3"), terms("1/2", "3"), terms("0", "1")] {
        assert!(parallel_form(&source, &control()).unwrap().is_none());
    }
}

fn narrow_band_problem(inactive: bool) -> Problem {
    let constraints: [(i64, i64, Relation, i64); 4] = [
        (273000, -245001, Relation::GreaterEqual, 0),
        (273000, -245001, Relation::LessEqual, 999),
        (273001, -245000, Relation::GreaterEqual, 1),
        (273001, -245000, Relation::LessEqual, 1000),
    ];
    let mut atoms: Vec<_> = constraints
        .into_iter()
        .map(|(a, b, relation, value)| InputAtom {
            left: Expression {
                terms: vec![(0, rational(a.into())), (1, rational(b.into()))],
                constant: q("0"),
            },
            relation,
            right: Expression {
                terms: Vec::new(),
                constant: rational(value.into()),
            },
        })
        .collect();
    let mut nodes: Vec<_> = (0..4).map(Node::Atom).collect();
    let mut assertions = vec![0, 1, 2, 3];
    if inactive {
        for (variable, value) in [(0, 1_i64), (1, 0)] {
            atoms.push(InputAtom {
                left: Expression {
                    terms: vec![(variable, q("1"))],
                    constant: q("0"),
                },
                relation: Relation::Equal,
                right: Expression {
                    terms: Vec::new(),
                    constant: rational(value.into()),
                },
            });
            nodes.push(Node::Atom(atoms.len() - 1));
        }
        assertions = vec![4, 5];
        for atom in 0..4 {
            nodes.push(Node::Or(atom, 4));
            assertions.push(nodes.len() - 1);
        }
    }
    Problem {
        identity: "narrow-bands".into(),
        group: "integer".into(),
        variables: 2,
        atoms,
        nodes,
        assertions,
        expected: if inactive {
            SolveResult::Sat
        } else {
            SolveResult::Unsat
        },
    }
}

#[test]
fn near_parallel_bands_refute_with_checked_splits_and_preserve_inactive_sat() {
    for inactive in [false, true] {
        let problem = narrow_band_problem(inactive);
        for run in [
            check_integer(&problem, control(), 8, 100_000),
            check_integer_default(&problem, control(), 8, 100_000),
        ] {
            assert_eq!(run.raw, problem.expected, "{:?}", run.answer);
        }
    }
}

#[test]
fn elimination_uses_primitive_forms_and_negative_floor_boundaries() {
    let records = records(vec![
        equality(&[(0, 1), (1, 1)], 0),
        equality(&[(0, 1), (1, -1)], 1),
    ]);
    let pairs = candidates(&records, 2, &control()).unwrap();
    assert!(pairs.iter().any(|(upper, lower)| {
        *upper
            == IntegerAtom::Atom {
                terms: vec![(1, q("1"))],
                value: q("-1"),
                relation: Relation::LessEqual,
            }
            && *lower
                == IntegerAtom::Atom {
                    terms: vec![(1, q("1"))],
                    value: q("0"),
                    relation: Relation::GreaterEqual,
                }
    }));
    for (upper, lower) in pairs {
        assert!(super::super::super::lia::split_clause_is_valid(
            &upper,
            &lower,
            &q("1"),
        ));
    }
}

#[test]
fn dependent_rows_do_not_duplicate_prepared_integral_directions() {
    let records = records(vec![
        equality(&[(0, 1), (1, 1)], 0),
        equality(&[(0, 1), (1, 1)], 1),
        equality(&[(0, 1), (1, -1)], 2),
    ]);
    let pairs = candidates(&records, 2, &control()).unwrap();
    assert!(!pairs.is_empty());
    let mut directions = BTreeSet::new();
    for (upper, _) in pairs {
        let IntegerAtom::Atom { terms, .. } = upper else {
            unreachable!()
        };
        assert!(directions.insert(terms));
    }
}

#[test]
fn preparation_bounds_rows_variables_records_and_coefficient_growth() {
    let one = equality(&[(0, 1)], 0);
    let small = records(vec![one.clone()]);
    assert!(candidates(&small, 0, &control()).unwrap().is_empty());
    assert!(candidates(&small, MAX_VARIABLES + 1, &control())
        .unwrap()
        .is_empty());
    let many_rows = records(vec![one.clone(); MAX_ROWS + 1]);
    assert!(candidates(&many_rows, 1, &control()).unwrap().is_empty());
    let many_records = records(vec![one; MAX_RECORDS + 1]);
    assert!(candidates(&many_records, 1, &control()).unwrap().is_empty());
    let mut row = Row {
        coefficients: vec![ExactInteger::from_rug(
            rug::Integer::from(1) << (MAX_BITS + 1) as u32,
        )],
        value: q("0"),
    };
    assert!(!row.primitive(&control()).unwrap());
    let mut rational_coefficient = equality(&[(0, 1)], 0);
    if let IntegerAtom::Atom { terms, .. } = &mut rational_coefficient {
        terms[0].1 = q("1/2");
    }
    assert!(
        candidates(&records(vec![rational_coefficient]), 1, &control())
            .unwrap()
            .is_empty()
    );
}

#[test]
fn row_preparation_preserves_cancellation() {
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    let records = records(vec![equality(&[(0, 1), (1, -1)], 1)]);
    assert!(matches!(
        candidates(&records, 2, &control),
        Err(StopReason::Cancelled)
    ));
}

#[test]
fn elimination_declines_cross_product_growth_and_caps_split_count() {
    let large = ExactInteger::from_rug(rug::Integer::from(1) << (MAX_BITS - 1) as u32);
    let mut left = Row {
        coefficients: vec![large.clone(), ExactInteger::from(1), large.clone()],
        value: q("0"),
    };
    let mut right = Row {
        coefficients: vec![
            large.sub(&ExactInteger::from(1)),
            large,
            ExactInteger::from(1),
        ],
        value: q("1"),
    };
    assert!(left.primitive(&control()).unwrap());
    assert!(right.primitive(&control()).unwrap());
    assert!(left.eliminate(&right, 0, &control()).unwrap().is_none());
    let mut atoms = Vec::new();
    for variable in (0..MAX_VARIABLES as u32).step_by(2) {
        atoms.push(equality(&[(variable, 1), (variable + 1, 1)], 0));
        atoms.push(equality(&[(variable, 1), (variable + 1, -1)], 1));
    }
    assert_eq!(
        candidates(&records(atoms), MAX_VARIABLES, &control())
            .unwrap()
            .len(),
        MAX_SPLITS
    );
}

pub(in crate::engine::theory::lra) fn coupled_problem(value: i64, alternative: bool) -> Problem {
    let mut atoms = vec![
        equality(&[(0, 1), (2, 1)], 0),
        equality(&[(0, 1), (1, 2), (2, -1)], value),
    ];
    if alternative {
        atoms.push(equality(&[(0, 1)], 0));
        atoms.push(equality(&[(1, 1)], 0));
        atoms.push(equality(&[(2, 1)], 0));
    }
    let atoms = atoms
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
    let (nodes, assertions) = if alternative {
        (
            vec![
                Node::Atom(0),
                Node::Atom(1),
                Node::And(0, 1),
                Node::Atom(2),
                Node::Atom(3),
                Node::Atom(4),
                Node::And(3, 4),
                Node::And(6, 5),
                Node::Or(2, 7),
            ],
            vec![8],
        )
    } else {
        (vec![Node::Atom(0), Node::Atom(1)], vec![0, 1])
    };
    Problem {
        identity: "coupled".into(),
        group: "integer".into(),
        variables: 3,
        atoms,
        nodes,
        assertions,
        expected: SolveResult::Unknown,
    }
}

#[test]
fn combinations_never_assert_inactive_equalities_or_reject_integral_models() {
    for problem in [coupled_problem(1, true), coupled_problem(2, false)] {
        assert_eq!(
            check_integer(&problem, control(), 32, 100_000).raw,
            SolveResult::Sat
        );
        assert_eq!(
            check_integer_default(&problem, control(), 32, 100_000).raw,
            SolveResult::Sat
        );
    }
}

#[test]
fn real_mixed_and_zero_branch_inputs_do_not_prepare_integer_combinations() {
    let problem = coupled_problem(1, false);
    let stop = control();
    for integer in [false, true] {
        let input = input(&problem, &stop, integer, 0).unwrap_or_else(|_| panic!("input"));
        let prepared = super::super::integer::prepare_controlled(&input, &stop).unwrap();
        assert!(prepared.3.is_empty());
    }
    let input = input(&problem, &stop, false, 32).unwrap_or_else(|_| panic!("input"));
    let mut input = Rc::try_unwrap(input).ok().unwrap();
    input.integer_vars.insert(0);
    assert!(super::super::integer::prepare_controlled(&input, &stop)
        .unwrap()
        .3
        .is_empty());
}

#[test]
fn uncontrolled_preparation_preserves_the_original_atom_census() {
    let control = control();
    let problem = coupled_problem(1, false);
    let input = input(&problem, &control, true, 1).unwrap_or_else(|_| panic!("integer input"));
    let ordinary = super::super::integer::prepare(&input);
    assert_eq!(ordinary.0.atom_count(), 2);
    assert!(ordinary.3.is_empty());
    let controlled = super::super::integer::prepare_controlled(&input, &control).unwrap();
    assert!(!controlled.3.is_empty());
}

#[test]
fn unary_equalities_do_not_prepare_row_combinations() {
    let mut problem = coupled_problem(2, false);
    for (index, atom) in problem.atoms.iter_mut().enumerate() {
        atom.left.terms = vec![(index as u32, q("1"))];
        atom.right.constant = q("0");
    }
    let control = control();
    let input = input(&problem, &control, true, 32).unwrap_or_else(|_| panic!("integer input"));
    assert!(super::super::integer::prepare_controlled(&input, &control)
        .unwrap()
        .3
        .is_empty());
}

#[test]
fn combination_selection_preserves_reserved_splits_at_every_poll() {
    let problem = coupled_problem(1, false);
    let parent = control();
    for work in 0..20_000 {
        let mut search = CheckedIntegerSearch::new(&problem, 1, 100_000);
        let child = Rc::new(parent.within_work(work));
        let first = search.advance(child.clone());
        let result = if child.work_stopped() {
            search.advance(parent.clone())
        } else {
            first
        };
        assert!(
            matches!(result.answer, JoinAnswer::CheckedUnsat),
            "work {work}: {result:?}"
        );
        assert!(result.costs[3] <= 1, "work {work}: {result:?}");
        if !child.work_stopped() {
            return;
        }
    }
    panic!("the fixed refutation exceeded the polling sweep bound");
}
