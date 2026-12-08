use rug::{Integer, Rational};

use super::{gomory, primitive_scale, RowBound, RowEntry};
use crate::engine::theory::lia::cuts::{Constraint, Cut};

fn q(numerator: i64, denominator: i64) -> Rational {
    Rational::from((numerator, denominator))
}

fn constraint(terms: &[(u32, Rational)], value: Rational) -> Constraint {
    Constraint {
        terms: terms.to_vec(),
        value,
    }
}

fn entry(coefficient: Rational, scale: Rational, bound: Option<RowBound>) -> RowEntry {
    RowEntry {
        coefficient,
        scale,
        bound,
    }
}

/// The cut's combination of the listed constraints, over the problem variables: coefficients and constant.
fn restated(
    cut: &Cut,
    inequalities: &[Constraint],
    equalities: &[Constraint],
) -> (Vec<(u32, Rational)>, Rational) {
    let mut coefficients = std::collections::BTreeMap::<u32, Rational>::new();
    let mut constant = Rational::new();
    let listed = cut
        .inequalities
        .iter()
        .map(|(index, multiplier)| {
            assert!(*multiplier > 0, "inequality multipliers are positive");
            (&inequalities[*index], multiplier)
        })
        .chain(
            cut.equalities
                .iter()
                .map(|(index, multiplier)| (&equalities[*index], multiplier)),
        );
    for (constraint, multiplier) in listed {
        for (variable, coefficient) in &constraint.terms {
            *coefficients.entry(*variable).or_default() += Rational::from(coefficient * multiplier);
        }
        constant += Rational::from(&constraint.value * multiplier);
    }
    coefficients.retain(|_, coefficient| *coefficient != 0);
    (coefficients.into_iter().collect(), constant)
}

/// Asserts that the cut is the rounding of its combination and holds at every integer point of the box that
/// satisfies the inequalities and equalities.
fn assert_valid(cut: &Cut, inequalities: &[Constraint], equalities: &[Constraint]) {
    let (coefficients, constant) = restated(cut, inequalities, equalities);
    let divisor = &coefficients[0].1 / Rational::from(cut.terms[0].1.clone());
    assert!(divisor > 0);
    for ((variable, coefficient), (stated_variable, stated)) in coefficients.iter().zip(&cut.terms)
    {
        assert_eq!(variable, stated_variable);
        assert_eq!(*coefficient, Rational::from(&divisor * stated));
    }
    assert_eq!(
        (constant / &divisor).floor(),
        Rational::from(cut.bound.clone())
    );
    let value = |terms: &[(u32, Rational)], point: [i64; 2]| -> Rational {
        terms
            .iter()
            .map(|(variable, coefficient)| Rational::from(coefficient * point[*variable as usize]))
            .sum()
    };
    for x0 in -8..=8 {
        for x1 in -8..=8 {
            let point = [x0, x1];
            let feasible = inequalities
                .iter()
                .all(|row| value(&row.terms, point) <= row.value)
                && equalities
                    .iter()
                    .all(|row| value(&row.terms, point) == row.value);
            if feasible {
                let terms: Vec<(u32, Rational)> = cut
                    .terms
                    .iter()
                    .map(|(variable, coefficient)| (*variable, Rational::from(coefficient)))
                    .collect();
                assert!(
                    value(&terms, point) <= cut.bound,
                    "the cut excludes the integer point {point:?}"
                );
            }
        }
    }
}

// x0 + 2 x1 <= 3 and x0 - 2 x1 >= 0 meet at x0 = 3/2, x1 = 3/4, where the rows read
// x0 = (1/2) s1 + (1/2) s2 and x1 = (1/4) s1 - (1/4) s2 for s1 = x0 + 2 x1 and s2 = x0 - 2 x1.
fn vertex_inequalities() -> [Constraint; 2] {
    [
        constraint(&[(0, q(1, 1)), (1, q(2, 1))], q(3, 1)),
        constraint(&[(0, q(-1, 1)), (1, q(2, 1))], q(0, 1)),
    ]
}

#[test]
fn each_row_of_a_fractional_vertex_cuts_it_off() {
    let inequalities = vertex_inequalities();
    let s1 = Some(RowBound::Inequality {
        index: 0,
        upper: true,
    });
    let s2 = Some(RowBound::Inequality {
        index: 1,
        upper: false,
    });
    let rows = [
        (q(3, 2), [q(1, 2), q(1, 2)]),
        (q(3, 4), [q(1, 4), q(-1, 4)]),
    ];
    for (value, [a1, a2]) in rows {
        let entries = [entry(a1, q(1, 1), s1), entry(a2, q(1, 1), s2)];
        let cut = gomory(&value, &q(1, 1), &entries, &inequalities, &[])
            .expect("a fractional row gives a cut");
        assert_eq!(cut.terms, vec![(1, Integer::from(1))]);
        assert_eq!(cut.bound, 0, "x1 <= 0 excludes x1 = 3/4");
        assert_valid(&cut, &inequalities, &[]);
    }
}

#[test]
fn an_equality_bound_enters_with_the_sign_of_its_side() {
    let inequalities = [vertex_inequalities()[0].clone_constraint()];
    let equalities = [constraint(&[(0, q(1, 1)), (1, q(-2, 1))], q(0, 1))];
    let entries = [
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 0,
                upper: true,
            }),
        ),
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Equality {
                index: 0,
                upper: false,
            }),
        ),
    ];
    let cut = gomory(&q(3, 2), &q(1, 1), &entries, &inequalities, &equalities).expect("a cut");
    assert!(cut.equalities.iter().all(|(_, multiplier)| *multiplier < 0));
    assert_eq!(cut.terms, vec![(1, Integer::from(1))]);
    assert_eq!(cut.bound, 0);
    assert_valid(&cut, &inequalities, &equalities);
}

#[test]
fn scaled_slacks_enter_with_their_primitive_scale() {
    // s1' = (1/2) x0 + x1 <= 3/2 is s1 / 2; the row of x0 reads x0 = s1' + (1/2) s2.
    let inequalities = [
        constraint(&[(0, q(1, 2)), (1, q(1, 1))], q(3, 2)),
        vertex_inequalities()[1].clone_constraint(),
    ];
    assert_eq!(primitive_scale(&[q(1, 2), q(1, 1)]), Some(q(2, 1)));
    let entries = [
        entry(
            q(1, 1),
            q(2, 1),
            Some(RowBound::Inequality {
                index: 0,
                upper: true,
            }),
        ),
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 1,
                upper: false,
            }),
        ),
    ];
    let cut = gomory(&q(3, 2), &q(1, 1), &entries, &inequalities, &[]).expect("a cut");
    assert_eq!(cut.terms, vec![(1, Integer::from(1))]);
    assert_eq!(cut.bound, 0);
    assert_valid(&cut, &inequalities, &[]);
}

#[test]
fn integral_values_and_unbounded_fractional_entries_give_no_cut() {
    let inequalities = vertex_inequalities();
    let bounded = [
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 0,
                upper: true,
            }),
        ),
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 1,
                upper: false,
            }),
        ),
    ];
    assert!(gomory(&q(2, 1), &q(1, 1), &bounded, &inequalities, &[]).is_none());
    let unbounded = [
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 0,
                upper: true,
            }),
        ),
        entry(q(1, 2), q(1, 1), None),
    ];
    assert!(gomory(&q(3, 2), &q(1, 1), &unbounded, &inequalities, &[]).is_none());
    // An integral coefficient needs no bound.
    let integral = [
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 0,
                upper: true,
            }),
        ),
        entry(
            q(1, 2),
            q(1, 1),
            Some(RowBound::Inequality {
                index: 1,
                upper: false,
            }),
        ),
        entry(q(-3, 1), q(1, 1), None),
    ];
    assert!(gomory(&q(3, 2), &q(1, 1), &integral, &inequalities, &[]).is_some());
}

trait CloneConstraint {
    fn clone_constraint(&self) -> Constraint;
}

impl CloneConstraint for Constraint {
    fn clone_constraint(&self) -> Constraint {
        constraint(&self.terms, self.value.clone())
    }
}
