use rug::{Integer, Rational};

use super::{cuts, Constraint};
use crate::check_control::CheckControl;
use crate::engine::theory::lia::WorkPoll;
use crate::query::CheckLimits;

fn row(terms: &[(u32, i64)], value: i64) -> Constraint {
    Constraint {
        terms: terms
            .iter()
            .map(|&(variable, coefficient)| (variable, Rational::from(coefficient)))
            .collect(),
        value: Rational::from(value),
    }
}

fn holds(terms: &[(u32, Rational)], point: &[i64]) -> Rational {
    terms
        .iter()
        .map(|(variable, coefficient)| Rational::from(coefficient * point[*variable as usize]))
        .sum()
}

#[test]
fn indivisible_equality_combinations_give_opposite_cuts() {
    // x0 - 2 x1 = 1 and x0 - 2 x2 = 0: x0 is odd and even.
    let equalities = [row(&[(0, 1), (1, -2)], 1), row(&[(0, 1), (2, -2)], 0)];
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = WorkPoll::new(&control).unwrap();
    let found = cuts(&[], &equalities, &mut work).unwrap();
    assert_eq!(found.len(), 2);
    let sum: Integer = found.iter().map(|cut| cut.bound.clone()).sum();
    assert!(sum < 0, "the two cuts add up to 0 <= {sum}");
}

#[test]
fn cuts_hold_at_every_integer_point_and_restate_their_combination() {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = |bound: i64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        i64::try_from(state % u64::try_from(2 * bound + 1).unwrap()).unwrap() - bound
    };
    let control = CheckControl::new(&CheckLimits::default());
    let mut found_any = 0;
    for _ in 0..400 {
        let variables = 3_u32;
        let mut equalities = Vec::new();
        for _ in 0..1 + next(1).unsigned_abs() {
            let terms: Vec<_> = (0..variables).map(|variable| (variable, next(4))).collect();
            if terms.iter().all(|(_, coefficient)| *coefficient == 0) {
                continue;
            }
            equalities.push(row(&terms, next(6)));
        }
        let mut inequalities = Vec::new();
        for variable in 0..variables {
            inequalities.push(row(&[(variable, 1)], 4));
            inequalities.push(row(&[(variable, -1)], 4));
        }
        for _ in 0..2 {
            let terms: Vec<_> = (0..variables).map(|variable| (variable, next(3))).collect();
            inequalities.push(row(&terms, next(5)));
        }
        let mut work = WorkPoll::new(&control).unwrap();
        let found = cuts(&inequalities, &equalities, &mut work).unwrap();
        found_any += found.len();
        for cut in &found {
            // The recorded combination restates the cut before rounding.
            let mut combined = vec![Rational::new(); variables as usize];
            let mut bound = Rational::new();
            let rows = cut
                .inequalities
                .iter()
                .map(|(index, multiplier)| (&inequalities[*index], multiplier))
                .chain(
                    cut.equalities
                        .iter()
                        .map(|(index, multiplier)| (&equalities[*index], multiplier)),
                );
            for (constraint, multiplier) in rows {
                if cut
                    .inequalities
                    .iter()
                    .any(|(_, held)| std::ptr::eq(held, multiplier))
                {
                    assert!(*multiplier > 0);
                }
                for (variable, coefficient) in &constraint.terms {
                    combined[*variable as usize] += Rational::from(coefficient * multiplier);
                }
                bound += Rational::from(&constraint.value * multiplier);
            }
            let mut divisor = Integer::new();
            for coefficient in &combined {
                assert_eq!(*coefficient.denom(), 1);
                divisor.gcd_mut(coefficient.numer());
            }
            for (variable, coefficient) in &cut.terms {
                assert_eq!(
                    Rational::from(coefficient * &divisor),
                    combined[*variable as usize]
                );
            }
            assert_eq!(Rational::from(&cut.bound), (bound / &divisor).floor());
        }
        // Every integer point of the box that satisfies the constraints satisfies every cut.
        for a in -4..=4 {
            for b in -4..=4 {
                for c in -4..=4 {
                    let point = [a, b, c];
                    let satisfied = equalities
                        .iter()
                        .all(|constraint| holds(&constraint.terms, &point) == constraint.value)
                        && inequalities
                            .iter()
                            .all(|constraint| holds(&constraint.terms, &point) <= constraint.value);
                    if !satisfied {
                        continue;
                    }
                    for cut in &found {
                        let value: Integer = cut
                            .terms
                            .iter()
                            .map(|(variable, coefficient)| {
                                Integer::from(coefficient * point[*variable as usize])
                            })
                            .sum();
                        assert!(value <= cut.bound, "cut {cut:?} cuts off {point:?}");
                    }
                }
            }
        }
    }
    assert!(found_any > 0);
}

#[test]
fn bounded_remainders_of_one_sum_give_equal_quotients() {
    // s = x0 + x1; s = 16 q1 + r1 and s = 16 q2 + r2 with 0 <= r1, r2 <= 15: substituting a remainder by
    // its bound rounds q1 - q2 to zero from both sides.
    let equalities = [
        row(&[(0, 1), (1, 1), (2, -16), (3, -1)], 0),
        row(&[(0, 1), (1, 1), (4, -16), (5, -1)], 0),
    ];
    let inequalities = [
        row(&[(3, -1)], 0),
        row(&[(3, 1)], 15),
        row(&[(5, -1)], 0),
        row(&[(5, 1)], 15),
    ];
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = WorkPoll::new(&control).unwrap();
    let found = cuts(&inequalities, &equalities, &mut work).unwrap();
    let quotients: Vec<_> = found
        .iter()
        .filter(|cut| {
            cut.terms
                .iter()
                .all(|(variable, _)| matches!(variable, 2 | 4))
        })
        .map(|cut| (cut.terms.clone(), cut.bound.clone()))
        .collect();
    assert!(
        quotients.contains(&(
            vec![(2, Integer::from(1)), (4, Integer::from(-1))],
            Integer::new()
        )) && quotients.contains(&(
            vec![(2, Integer::from(-1)), (4, Integer::from(1))],
            Integer::new()
        )),
        "{found:?}"
    );
    assert!(found.iter().all(|cut| cut.inequalities.len() == 2));
}

#[test]
fn bound_substitution_needs_the_bound_on_the_cancelling_side() {
    // x0 - 16 x1 <= 0 with only an upper bound on x0 cannot drop x0: no cut divides by 16.
    let inequalities = [row(&[(0, 1), (1, -16)], 0), row(&[(0, 1)], 15)];
    let equalities = [row(&[(2, 1)], 0)];
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = WorkPoll::new(&control).unwrap();
    let found = cuts(&inequalities, &equalities, &mut work).unwrap();
    assert!(
        found
            .iter()
            .all(|cut| cut.terms.iter().all(|(variable, _)| *variable != 1)),
        "{found:?}"
    );
}
