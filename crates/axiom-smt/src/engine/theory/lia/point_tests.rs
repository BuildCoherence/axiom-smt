use crate::engine::lit::{LBool, Lit};
use crate::engine::lra::atoms::solver::{AtomSolver, Check};
use crate::engine::sat::SolveResult;
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx, TheoryRequests};
use crate::exact::{ExactInteger, ExactRational};

use super::table_tests::{control, hub_of, input, model_of, solver, verify, ID, PIVOT_BUDGET};
use super::{original_assertions_hold, parse_row, q, AtomTable, Expression, Relation};

/// One literal as written: `(variable, coefficient)` terms, the relation, and the constant.
type Written<'a> = (&'a [(u32, &'a str)], Relation, &'a str);

/// A solver over `variables` problem variables with each written literal asserted, checked
/// feasible.
fn feasible(variables: u32, literals: &[Written<'_>]) -> AtomSolver {
    let mut table = AtomTable::new(variables).unwrap();
    let interned: Vec<_> = literals
        .iter()
        .map(|(terms, relation, value)| {
            let left = Expression {
                terms: terms
                    .iter()
                    .map(|(variable, coefficient)| (*variable, q(coefficient)))
                    .collect(),
                constant: q("0"),
            };
            let right = Expression {
                terms: Vec::new(),
                constant: q(value),
            };
            table.intern(&left, *relation, &right).unwrap()
        })
        .collect();
    let mut solver = AtomSolver::new(table);
    for literal in interned {
        solver.assert(literal).unwrap();
    }
    assert!(matches!(
        solver.check(&control(), PIVOT_BUDGET).unwrap(),
        Check::Feasible
    ));
    solver
}

fn values(texts: &[&str]) -> Vec<ExactRational> {
    texts.iter().map(|text| q(text)).collect()
}

#[test]
fn the_rounded_model_is_published_when_every_asserted_literal_holds() {
    let solver = feasible(
        2,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "2/3"),
            (&[(0, "1")], Relation::LessEqual, "5"),
            (&[(1, "1")], Relation::GreaterEqual, "1/3"),
        ],
    );
    assert_eq!(solver.model().unwrap().values, values(&["2/3", "1/3"]));
    assert_eq!(
        super::rounded_point(&solver, &[true, false], &control()),
        Ok(Some(values(&["1", "1/3"])))
    );
}

#[test]
fn a_rounded_model_that_breaks_one_asserted_literal_is_not_published() {
    let solver = feasible(
        1,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "1/3"),
            (&[(0, "1")], Relation::LessEqual, "5"),
        ],
    );
    assert_eq!(solver.model().unwrap().values, values(&["1/3"]));
    assert_eq!(super::rounded_point(&solver, &[true], &control()), Ok(None));
}

#[test]
fn patched_points_preserve_equalities_and_recheck_every_literal() {
    let solver = feasible(2, &[(&[(0, "2"), (1, "-1")], Relation::Equal, "1")]);
    assert_eq!(
        super::rounded_point(&solver, &[true, true], &control()),
        Ok(None)
    );
    let point = super::patched_point(&solver, &[true, true], &control())
        .unwrap()
        .unwrap();
    assert_eq!(super::patched_point(&solver, &[true], &control()), Ok(None));
    assert_eq!(point[0].mul(&q("2")).sub(&point[1]), q("1"));
    let checking = control();
    let mut work = super::WorkPoll::new(&checking).unwrap();
    let mut violated = None;
    assert_eq!(
        super::checked_point(values(&["1", "0"]), &solver, &mut work, &mut violated),
        Ok(None)
    );
    // The broken literal is recorded and checked first next time; a point that satisfies every literal still passes.
    assert!(violated.is_some());
    assert_eq!(
        super::checked_point(values(&["1", "0"]), &solver, &mut work, &mut violated),
        Ok(None)
    );
    assert_eq!(
        super::checked_point(point.clone(), &solver, &mut work, &mut violated),
        Ok(Some(point))
    );
}

#[test]
fn patching_declines_an_unchecked_relaxation_or_a_difference_graph_model() {
    let mut table = AtomTable::new(1).unwrap();
    let literal = table
        .intern(
            &Expression {
                terms: vec![(0, q("1"))],
                constant: q("0"),
            },
            Relation::GreaterEqual,
            &Expression {
                terms: Vec::new(),
                constant: q("1/3"),
            },
        )
        .unwrap();
    let mut solver = AtomSolver::new(table);
    assert_eq!(super::patched_point(&solver, &[true], &control()), Ok(None));
    solver.enable_difference(&control()).unwrap();
    assert!(solver.uses_difference());
    solver.assert(literal).unwrap();
    assert_eq!(
        solver.check(&control(), PIVOT_BUDGET).unwrap(),
        Check::Feasible
    );
    assert_eq!(super::patched_point(&solver, &[true], &control()), Ok(None));
}

#[test]
fn halves_round_upward() {
    let above = feasible(
        1,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "1/2"),
            (&[(0, "1")], Relation::LessEqual, "5"),
        ],
    );
    assert_eq!(above.model().unwrap().values, values(&["1/2"]));
    assert_eq!(
        super::rounded_point(&above, &[true], &control()),
        Ok(Some(values(&["1"])))
    );
    let below = feasible(
        1,
        &[
            (&[(0, "1")], Relation::LessEqual, "-1/2"),
            (&[(0, "1")], Relation::GreaterEqual, "-5"),
        ],
    );
    assert_eq!(below.model().unwrap().values, values(&["-1/2"]));
    assert_eq!(
        super::rounded_point(&below, &[true], &control()),
        Ok(None),
        "-1/2 rounds to 0, above the asserted upper bound"
    );
}

#[test]
fn the_unit_cube_finds_the_point_rounding_the_vertex_misses() {
    let solver = feasible(
        1,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "1/3"),
            (&[(0, "1")], Relation::LessEqual, "5"),
        ],
    );
    assert_eq!(super::rounded_point(&solver, &[true], &control()), Ok(None));
    assert_eq!(
        super::cube_point(&solver, &[true], &control(), PIVOT_BUDGET),
        Ok(Some(values(&["1"])))
    );
}

#[test]
fn the_unit_cube_shrinks_each_row_by_half_its_integer_coefficient_sum() {
    // Shrunk by 5/2, the row reads 3x + 2y >= 7/2; the shrunk bounds pin x to 1/2, so y >= 1, and
    // the rounded point satisfies every original literal.
    let solver = feasible(
        2,
        &[
            (&[(0, "3"), (1, "2")], Relation::GreaterEqual, "1"),
            (&[(0, "1")], Relation::LessEqual, "1"),
            (&[(0, "1")], Relation::GreaterEqual, "0"),
            (&[(1, "1")], Relation::GreaterEqual, "1/3"),
        ],
    );
    let point = super::cube_point(&solver, &[true, true], &control(), PIVOT_BUDGET)
        .unwrap()
        .expect("the shrunk polyhedron is not empty");
    for value in &point {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    let left = q("3").mul(&point[0]).add(&q("2").mul(&point[1]));
    assert!(left >= q("1"));
    assert!(point[1] >= q("1/3"));
}

#[test]
fn the_unit_cube_declines_a_polyhedron_too_thin_for_a_cube() {
    let solver = feasible(
        1,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "1/3"),
            (&[(0, "1")], Relation::LessEqual, "2/3"),
        ],
    );
    assert_eq!(
        super::cube_point(&solver, &[true], &control(), PIVOT_BUDGET),
        Ok(None)
    );
}

#[test]
fn the_unit_cube_declines_an_asserted_integer_equality() {
    let solver = feasible(
        2,
        &[
            (&[(0, "1"), (1, "-1")], Relation::Equal, "0"),
            (&[(0, "1")], Relation::GreaterEqual, "1/3"),
            (&[(0, "1")], Relation::LessEqual, "5"),
        ],
    );
    assert_eq!(
        super::cube_point(&solver, &[true, true], &control(), PIVOT_BUDGET),
        Ok(None)
    );
}

#[test]
fn the_unit_cube_leaves_real_variables_out_of_the_shrink() {
    // The real variable carries no rounding error: the row shrinks by half of 1, not of 1 + 1.
    let solver = feasible(
        2,
        &[
            (&[(0, "1"), (1, "1")], Relation::GreaterEqual, "1/3"),
            (&[(0, "1"), (1, "1")], Relation::LessEqual, "4/3"),
            (&[(1, "1")], Relation::GreaterEqual, "0"),
            (&[(1, "1")], Relation::LessEqual, "0"),
        ],
    );
    assert_eq!(
        super::cube_point(&solver, &[true, false], &control(), PIVOT_BUDGET),
        Ok(Some(values(&["1", "0"])))
    );
}

#[test]
fn a_point_near_the_relaxation_ends_the_search_before_a_branch() {
    // 3x + 2y >= 1 is unbounded and has no integral vertex; a point next to it is integral.
    let row = parse_row("near\tboxes\t2\tInt,Int\tG:3,2:0:0,0:1\ta,0\t0\tsat\t1,0");
    let input = input(&row, 16);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(evidence.branches, 0);
    assert!(evidence.confirmed);
    let model = model_of(solver.theory(), &input);
    for value in &model {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    assert!(original_assertions_hold(&row, &model));
    verify(solver.theory_mut());
}

#[test]
fn a_published_point_satisfies_every_original_atom_when_rounding_breaks_one() {
    // Rounding a vertex of 2x = y + 1 can break the equality, and the cube test declines it: the
    // search branches on and publishes an integral point of the originals.
    let row = parse_row("parity\tboxes\t2\tInt,Int\tE:2,0:0:0,1:1\ta,0\t0\tsat\t1,1");
    let input = input(&row, 16);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let model = model_of(solver.theory(), &input);
    for value in &model {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    assert!(original_assertions_hold(&row, &model));
    verify(solver.theory_mut());
}

#[test]
fn a_later_integral_model_replaces_the_point_an_earlier_check_found() {
    // The first check publishes a point next to the relaxation of 3x + 2y >= 1; the later facts
    // pin x = 5 and y = -7, whose integral model must replace it.
    let row = parse_row(
        "pin\tboxes\t2\tInt,Int\tG:3,2:0:0,0:1;G:1,0:0:0,0:5;L:1,0:0:0,0:5;G:0,1:0:0,0:-7;L:0,1:0:0,0:-7\ta,0;a,1;a,2;a,3;a,4\t0\tsat\t5,-7",
    );
    let input = input(&row, 16);
    let mut hub = hub_of(input.clone(), control(), PIVOT_BUDGET);
    let mut assignment = vec![LBool::Undef; 2 * hub.arithmetic(ID).atom_count()];
    let lits: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| hub.atom_view(*atom).unwrap().lit)
        .collect();
    let mut assign = |lits: &[Lit]| {
        for lit in lits {
            assignment[lit.index()] = LBool::True;
            assignment[(!*lit).index()] = LBool::False;
        }
        assignment.clone()
    };
    let first_assignment = assign(&lits[..1]);
    let later_assignment = assign(&lits[1..]);
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&first_assignment, 0, &mut requests, &[], 64);
    hub.assert_lits(&lits[..1], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    assert_eq!(hub.arithmetic(ID).lia_evidence().branches, 0);
    let first = model_of(&hub, &input);
    assert_ne!(first, values(&["5", "-7"]));
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&later_assignment, 0, &mut requests, &[], 64);
    hub.assert_lits(&lits[1..], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    assert_eq!(model_of(&hub, &input), values(&["5", "-7"]));
}

#[test]
fn rechecked_point_rejects_stale_fractional_and_malformed_models() {
    let mut solver = feasible(
        2,
        &[
            (&[(0, "1")], Relation::GreaterEqual, "0"),
            (&[(0, "1")], Relation::LessEqual, "3"),
        ],
    );
    let integer = [true, true];
    for point in [
        values(&["1"]),
        values(&["1", "0", "0"]),
        values(&["1/2", "0"]),
    ] {
        assert_eq!(
            super::rechecked_point(point, &solver, &integer, &control()).unwrap(),
            None
        );
    }
    let point = values(&["1", "0"]);
    assert_eq!(
        super::rechecked_point(point.clone(), &solver, &integer, &control()).unwrap(),
        Some(point.clone())
    );
    let forbidden = solver
        .intern_root(
            &Expression {
                terms: vec![(0, q("1"))],
                constant: q("0"),
            },
            Relation::Distinct,
            &Expression {
                terms: Vec::new(),
                constant: q("1"),
            },
        )
        .unwrap();
    solver.assert(forbidden).unwrap();
    assert_eq!(
        super::rechecked_point(point, &solver, &integer, &control()).unwrap(),
        None
    );
    let replacement = values(&["2", "0"]);
    assert_eq!(
        super::rechecked_point(replacement.clone(), &solver, &integer, &control()).unwrap(),
        Some(replacement)
    );
}
