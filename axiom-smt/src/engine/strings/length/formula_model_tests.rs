use super::super::tests::live;
use super::*;
use crate::query::CheckLimits;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

fn atom(relation: IntRelation, constant: ExactInteger) -> LengthFormula {
    LengthFormula {
        variables: 2,
        atoms: vec![LinearAtom {
            terms: vec![(0, (-3).into()), (1, 5.into())],
            relation,
            constant,
        }],
        nodes: vec![BoolNode::Atom(0)],
        assertions: vec![0],
    }
}

#[test]
fn all_relations_check_signed_large_integer_assignments() {
    let values = [
        ExactInteger::parse("100000000000000000000").unwrap(),
        (-3).into(),
    ];
    let middle = ExactInteger::parse("-300000000000000000015").unwrap();
    let cases = [
        (IntRelation::Le, [false, true, true]),
        (IntRelation::Lt, [false, false, true]),
        (IntRelation::Ge, [true, true, false]),
        (IntRelation::Gt, [true, false, false]),
        (IntRelation::Eq, [false, true, false]),
        (IntRelation::Distinct, [true, false, true]),
    ];
    for (relation, expected) in cases {
        for (offset, want) in [-1, 0, 1].into_iter().zip(expected) {
            assert_eq!(
                atom(relation, middle.add(&offset.into())).accepts(&values, &live()),
                Ok(want)
            );
        }
    }
}

#[test]
fn boolean_roots_allow_false_unused_atoms_and_require_every_assertion() {
    let mut formula = LengthFormula {
        variables: 1,
        atoms: vec![
            LinearAtom {
                terms: vec![(0, 1.into())],
                relation: IntRelation::Lt,
                constant: 0.into(),
            },
            LinearAtom {
                terms: vec![(0, 1.into())],
                relation: IntRelation::Ge,
                constant: 0.into(),
            },
        ],
        nodes: vec![
            BoolNode::Atom(0),
            BoolNode::Atom(1),
            BoolNode::Not(0),
            BoolNode::And(1, 2),
            BoolNode::Or(0, 3),
        ],
        assertions: vec![4, 2],
    };
    assert_eq!(formula.accepts(&[1.into()], &live()), Ok(true));
    formula.assertions.push(0);
    assert_eq!(formula.accepts(&[1.into()], &live()), Ok(false));
}

#[test]
fn invalid_dimensions_and_indices_never_supply_a_cached_model() {
    assert_eq!(LengthFormula::default().accepts(&[], &live()), Ok(true));
    let good = atom(IntRelation::Eq, (-3).into());
    assert_eq!(good.accepts(&[1.into()], &live()), Ok(false));
    assert_eq!(
        good.accepts(&[1.into(), 0.into(), 0.into()], &live()),
        Ok(false)
    );
    let mut bad = good.clone();
    bad.atoms[0].terms[0].0 = 2;
    assert_eq!(bad.accepts(&[1.into(), 0.into()], &live()), Ok(false));
    for node in [
        BoolNode::Atom(1),
        BoolNode::Not(0),
        BoolNode::And(0, 1),
        BoolNode::Or(0, 0),
    ] {
        let mut bad = good.clone();
        bad.nodes = vec![node];
        assert_eq!(bad.accepts(&[1.into(), 0.into()], &live()), Ok(false));
    }
    let mut bad = good;
    bad.assertions = vec![1];
    assert_eq!(bad.accepts(&[1.into(), 0.into()], &live()), Ok(false));
}

#[test]
fn fresh_periodic_counters_use_the_current_formula() {
    let mut formula = LengthFormula {
        variables: 2,
        atoms: vec![
            LinearAtom {
                terms: vec![(0, 1.into()), (1, (-2).into())],
                relation: IntRelation::Eq,
                constant: 0.into(),
            },
            LinearAtom {
                terms: vec![(1, 1.into())],
                relation: IntRelation::Ge,
                constant: 0.into(),
            },
        ],
        nodes: vec![BoolNode::Atom(0), BoolNode::Atom(1), BoolNode::And(0, 1)],
        assertions: vec![2],
    };
    assert_eq!(formula.accepts(&[4.into(), 2.into()], &live()), Ok(true));
    formula.atoms[0].terms[1].1 = (-3).into();
    assert_eq!(formula.accepts(&[4.into(), 2.into()], &live()), Ok(false));
    assert_eq!(formula.accepts(&[6.into(), 2.into()], &live()), Ok(true));
    assert_eq!(
        formula.accepts(&[(-6).into(), (-2).into()], &live()),
        Ok(false)
    );
}

#[test]
fn assignment_validation_observes_stops_at_each_stage() {
    let formula = LengthFormula {
        variables: 1,
        atoms: vec![LinearAtom {
            terms: vec![(0, 1.into())],
            relation: IntRelation::Eq,
            constant: 1.into(),
        }],
        nodes: vec![BoolNode::Atom(0)],
        assertions: vec![0],
    };
    for deadline in 0..5 {
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(deadline)),
                ..Default::default()
            },
            move || {
                let value = calls.get();
                calls.set(value + 1);
                Duration::from_secs(value)
            },
        );
        assert_eq!(
            formula.accepts(&[1.into()], &control),
            Err(StopReason::TimedOut)
        );
    }
}
