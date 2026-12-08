use super::*;
use crate::check_control::test_allocations::measured_allocations;
use crate::engine::lra::atoms::Literal;

fn add(table: &mut AtomTable, terms: &[(u32, &str)], relation: Relation, value: &str) -> Literal {
    table
        .intern(
            &Expression {
                terms: terms.iter().map(|(v, c)| (*v, q(c))).collect(),
                constant: q("0"),
            },
            relation,
            &Expression {
                terms: Vec::new(),
                constant: q(value),
            },
        )
        .unwrap()
}

#[test]
fn direct_bounds_keep_both_polarities_and_strict_endpoints() {
    let cases = [
        (
            Relation::LessEqual,
            (None, Some(q("5"))),
            (Some(q("5")), None),
        ),
        (Relation::Less, (None, Some(q("5"))), (Some(q("5")), None)),
        (
            Relation::GreaterEqual,
            (Some(q("5")), None),
            (None, Some(q("5"))),
        ),
        (
            Relation::Greater,
            (Some(q("5")), None),
            (None, Some(q("5"))),
        ),
        (Relation::Equal, (Some(q("5")), Some(q("5"))), (None, None)),
        (
            Relation::Distinct,
            (None, None),
            (Some(q("5")), Some(q("5"))),
        ),
    ];
    for (relation, positive, negative) in cases {
        let mut table = AtomTable::new(1).unwrap();
        let literal = add(&mut table, &[(0, "2")], relation, "10");
        let mut solver = AtomSolver::new(table);
        for (literal, expected) in [(literal, positive), (literal.complement(), negative)] {
            solver.push();
            solver.assert(literal).unwrap();
            let (lower, upper) = current_bounds(&solver);
            assert_eq!((lower[0].clone(), upper[0].clone()), expected);
            solver.pop(1).unwrap();
        }
    }
}

#[test]
fn bounds_ignore_constant_and_multiterm_rows_and_restore_after_pop() {
    let mut table = AtomTable::new(2).unwrap();
    let lower = add(&mut table, &[(0, "1")], Relation::GreaterEqual, "2");
    let upper = add(&mut table, &[(0, "1")], Relation::LessEqual, "9");
    let tighter = add(&mut table, &[(0, "1")], Relation::Less, "7");
    let row = add(&mut table, &[(0, "1"), (1, "2")], Relation::Equal, "5");
    let constant = add(&mut table, &[], Relation::LessEqual, "1");
    let mut solver = AtomSolver::new(table);
    for literal in [lower, upper, row, constant] {
        solver.assert(literal).unwrap();
    }
    let expected = (vec![Some(q("2")), None], vec![Some(q("9")), None]);
    assert_eq!(current_bounds(&solver), expected);
    solver.push();
    solver.assert(tighter).unwrap();
    assert_eq!(
        current_bounds(&solver),
        (vec![Some(q("2")), None], vec![Some(q("7")), None])
    );
    solver.pop(1).unwrap();
    assert_eq!(current_bounds(&solver), expected);
}

#[test]
fn rejected_rows_do_not_allocate_normalized_copies() {
    let empty = AtomSolver::new(AtomTable::new(2).unwrap());
    let mut table = AtomTable::new(2).unwrap();
    let mut literals = Vec::new();
    for value in 1..=64 {
        let literal = add(
            &mut table,
            &[(0, "1"), (1, "2")],
            Relation::LessEqual,
            &value.to_string(),
        );
        literals.push(literal);
    }
    let mut solver = AtomSolver::new(table);
    for literal in literals {
        solver.assert(literal).unwrap();
    }
    assert_eq!(current_bounds(&solver), current_bounds(&empty));
    let empty_allocations = measured_allocations(|| {
        std::hint::black_box(current_bounds(&empty));
    });
    let row_allocations = measured_allocations(|| {
        std::hint::black_box(current_bounds(&solver));
    });
    assert_eq!(row_allocations, empty_allocations);
}

#[test]
fn bound_scan_polls_each_asserted_literal_before_inspection() {
    let mut table = AtomTable::new(2).unwrap();
    let row = add(&mut table, &[(0, "1"), (1, "1")], Relation::LessEqual, "9");
    let lower = add(&mut table, &[(0, "1")], Relation::Greater, "2");
    let mut solver = AtomSolver::new(table);
    solver.assert(row).unwrap();
    solver.assert(lower).unwrap();
    let mut polls = 0;
    let result = current_bounds_with_poll(&solver, &mut || {
        polls += 1;
        if polls == 2 {
            Err(StopReason::Cancelled)
        } else {
            Ok(())
        }
    });
    assert_eq!(result, Err(StopReason::Cancelled));
    assert_eq!(polls, 2);
}

fn assert_cached(solver: &mut AtomSolver, bounds: &mut DirectBounds, literal: Literal) {
    let before = solver.assertion_order().len();
    solver.assert(literal).unwrap();
    if solver.assertion_order().len() != before {
        bounds.assert(solver.table(), literal);
    }
    let expected = current_bounds(solver);
    assert_eq!(
        (bounds.lower(), bounds.upper()),
        (expected.0.as_slice(), expected.1.as_slice())
    );
}

#[test]
fn incremental_bounds_match_scans_through_assertions_and_scopes() {
    for relation in [
        Relation::LessEqual,
        Relation::Less,
        Relation::GreaterEqual,
        Relation::Greater,
        Relation::Equal,
        Relation::Distinct,
    ] {
        let mut table = AtomTable::new(1).unwrap();
        let literal = add(&mut table, &[(0, "2")], relation, "10");
        let mut solver = AtomSolver::new(table);
        let mut bounds = DirectBounds::new(1);
        assert_cached(&mut solver, &mut bounds, literal);
        solver.push();
        bounds.push();
        assert_cached(&mut solver, &mut bounds, literal.complement());
        solver.pop(1).unwrap();
        bounds.pop(1);
        let expected = current_bounds(&solver);
        assert_eq!(
            (bounds.lower(), bounds.upper()),
            (expected.0.as_slice(), expected.1.as_slice())
        );
    }
    let mut table = AtomTable::new(2).unwrap();
    let lower = add(&mut table, &[(0, "1")], Relation::GreaterEqual, "2");
    let upper = add(&mut table, &[(0, "1")], Relation::LessEqual, "9");
    let weak = add(&mut table, &[(0, "1")], Relation::Greater, "1");
    let tight = add(&mut table, &[(0, "1")], Relation::Less, "7");
    let equal = add(&mut table, &[(0, "1")], Relation::Equal, "5");
    let other = add(&mut table, &[(1, "1")], Relation::GreaterEqual, "4");
    let row = add(&mut table, &[(0, "1"), (1, "2")], Relation::Equal, "5");
    let constant = add(&mut table, &[], Relation::LessEqual, "1");
    let mut solver = AtomSolver::new(table);
    let mut bounds = DirectBounds::new(2);
    for literal in [lower, upper, weak, row, constant] {
        assert_cached(&mut solver, &mut bounds, literal);
    }
    for literal in [tight, other, equal] {
        solver.push();
        bounds.push();
        assert_cached(&mut solver, &mut bounds, literal);
        assert_cached(&mut solver, &mut bounds, lower);
    }
    for count in [0, 2, 1] {
        solver.pop(count).unwrap();
        bounds.pop(count);
        let expected = current_bounds(&solver);
        assert_eq!(
            (bounds.lower(), bounds.upper()),
            (expected.0.as_slice(), expected.1.as_slice())
        );
    }
    assert_cached(&mut solver, &mut bounds, tight);
}

#[test]
fn cached_integrality_step_adds_no_bound_allocations() {
    let mut table = AtomTable::new(2).unwrap();
    let literal = add(&mut table, &[(0, "1")], Relation::GreaterEqual, "2");
    let mut solver = AtomSolver::new(table);
    let mut bounds = DirectBounds::new(2);
    assert_cached(&mut solver, &mut bounds, literal);
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    assert_eq!(solver.check(&control, 100).unwrap(), Check::Feasible);
    let flags = [true, true];
    let expected = measured_allocations(|| {
        let model = solver.model().unwrap();
        assert_eq!(
            choose_split_variable(
                &model.values,
                &flags,
                bounds.lower(),
                bounds.upper(),
                &mut SplitDraws::new()
            ),
            None
        );
        std::hint::black_box(model);
    });
    let actual = measured_allocations(|| {
        assert!(matches!(
            step_with_bounds(
                &solver,
                &flags,
                1,
                &control,
                &bounds,
                &mut SplitDraws::new()
            ),
            LiaStep::IntegerModel(_)
        ));
    });
    assert_eq!(actual, expected);
}
