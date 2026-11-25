//! The independent cross-check of an arithmetic conflict, read sparse: the
//! asserted literals' bounds in assertion order and the rows of the
//! conflict's premises, never a dense system of the table's width. Its work
//! is counted in steps, one per bound tag read and per row entry combined.

use std::collections::{BTreeMap, BTreeSet};

use rug::Rational;

use super::super::super::tableau::Side;
use super::super::super::tests::independent;
use super::super::super::tests::{control, q};
use super::super::solver::{AtomSolver, Check, Explanation};
use super::super::table::{Bound, Recipe};
use super::super::{AtomTable, Literal, Relation};
use super::intern;

/// What the strongest-bound rule groups by: a bounded variable and its side;
/// a bound without a variable is alone in its group.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Slot {
    Variable(u32, bool),
    Constant(u32),
}

fn slot(bound: &Bound) -> Slot {
    match bound.variable {
        Some(variable) => Slot::Variable(variable, bound.side == Side::Lower),
        None => Slot::Constant(bound.tag),
    }
}

/// The bound tags a literal asserts, in tag order.
fn literal_tags(solver: &AtomSolver, literal: Literal) -> &[u32] {
    match solver.table().recipe_for(literal) {
        Ok(Recipe::Bounds(tags)) => tags,
        Ok(Recipe::Constant {
            contradiction: Some(tag),
            ..
        }) => std::slice::from_ref(tag),
        _ => &[],
    }
}

/// The later bound replaces the held one only when strictly stronger.
fn stronger(bound: &Bound, held: &Bound) -> bool {
    let order = independent(&bound.value).cmp(&independent(&held.value));
    let tighter = match bound.side {
        Side::Lower => order.is_gt(),
        Side::Upper => order.is_lt(),
    };
    tighter || (order.is_eq() && bound.strict && !held.strict)
}

fn add(sum: &mut BTreeMap<u32, Rational>, variable: u32, value: Rational) {
    let total = sum.entry(variable).or_insert_with(|| Rational::from(0));
    *total += value;
    if *total == 0 {
        sum.remove(&variable);
    }
}

/// This arithmetic consumes only the fixed premises and the table's tagged input inequalities.
pub(crate) fn accepts(solver: &AtomSolver, explanation: &Explanation) -> bool {
    CROSS_CHECKS.with(|count| count.set(count.get() + 1));
    accepts_counted(solver, explanation).0
}

thread_local! {
    static CROSS_CHECKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Cross-checks run on this thread so far.
pub(crate) fn cross_checks() -> u64 {
    CROSS_CHECKS.with(|count| count.get())
}

/// The verdict and the steps it took.
pub(crate) fn accepts_counted(solver: &AtomSolver, explanation: &Explanation) -> (bool, usize) {
    let mut steps = 0;
    let verdict = combination_refutes(solver, explanation, &mut steps)
        && clause_follows(solver, explanation, &mut steps);
    (verdict, steps)
}

/// Each premise is the strongest asserted bound of its variable and side,
/// and the weighted premises over the tableau's rows sum to a contradiction.
fn combination_refutes(solver: &AtomSolver, explanation: &Explanation, steps: &mut usize) -> bool {
    let table = solver.table();
    let premises = &explanation.conflict.premises;
    let mut wanted = BTreeSet::new();
    for (tag, _) in premises {
        *steps += 1;
        if let Some(bound) = table.bound(*tag) {
            wanted.insert(slot(bound));
        }
    }
    let mut strongest = BTreeMap::<Slot, &Bound>::new();
    for &literal in solver.assertion_order() {
        for &tag in literal_tags(solver, literal) {
            *steps += 1;
            let Some(bound) = table.bound(tag) else {
                return false;
            };
            let key = slot(bound);
            if wanted.contains(&key) && strongest.get(&key).is_none_or(|held| stronger(bound, held))
            {
                strongest.insert(key, bound);
            }
        }
    }
    let mut sum = BTreeMap::new();
    let mut rhs = Rational::from(0);
    let mut strict = false;
    let mut seen = BTreeSet::new();
    for (tag, multiplier) in premises {
        let Some(bound) = table.bound(*tag) else {
            return false;
        };
        let weight = independent(multiplier);
        if strongest.get(&slot(bound)).map(|held| held.tag) != Some(*tag)
            || weight <= 0
            || !seen.insert(*tag)
        {
            return false;
        }
        let direction = if bound.side == Side::Upper { 1 } else { -1 };
        match bound.variable {
            Some(variable) if variable < table.problem_variables() => {
                *steps += 1;
                add(&mut sum, variable, weight.clone() * direction);
            }
            _ => {
                for (variable, coefficient) in &bound.terms {
                    *steps += 1;
                    add(
                        &mut sum,
                        *variable,
                        independent(coefficient) * weight.clone() * direction,
                    );
                }
            }
        }
        rhs += independent(&bound.value) * weight * direction;
        strict |= bound.strict;
    }
    !premises.is_empty() && sum.is_empty() && (rhs < 0 || (rhs == 0 && strict))
}

/// The premises over the original problem variables sum to a contradiction
/// and their complements are exactly the explanation's clause.
fn clause_follows(solver: &AtomSolver, explanation: &Explanation, steps: &mut usize) -> bool {
    let mut coefficients = BTreeMap::new();
    let mut rhs = Rational::from(0);
    let mut strict = false;
    let mut tags = BTreeSet::new();
    let mut clause = BTreeSet::new();
    for (tag, multiplier) in &explanation.conflict.premises {
        let Some(bound) = solver.table().bound(*tag) else {
            return false;
        };
        let weight = independent(multiplier);
        if weight <= 0 || !tags.insert(*tag) || !solver.asserted().contains(&bound.literal) {
            return false;
        }
        let sign = if bound.side == Side::Upper { 1 } else { -1 };
        for (variable, coefficient) in &bound.terms {
            *steps += 1;
            add(
                &mut coefficients,
                *variable,
                independent(coefficient) * &weight * sign,
            );
        }
        rhs += independent(&bound.value) * weight * sign;
        strict |= bound.strict;
        clause.insert(bound.literal.complement());
    }
    !tags.is_empty()
        && coefficients.is_empty()
        && (rhs < 0 || (rhs == 0 && strict))
        && clause.into_iter().collect::<Vec<_>>() == explanation.clause
}

/// A ring of `width` row atoms `x_i + x_(i+1) <= 1`, every one asserted,
/// and `x_0 >= 1`, `x_1 >= 1`: one conflict over the row of `x_0 + x_1`.
fn ring_conflict(width: u32) -> (AtomSolver, Explanation) {
    let mut table = AtomTable::new(width).unwrap();
    let rows: Vec<_> = (0..width)
        .map(|index| {
            intern(
                &mut table,
                &[(index, "1"), ((index + 1) % width, "1")],
                Relation::LessEqual,
                "1",
            )
        })
        .collect();
    let first = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
    let second = intern(&mut table, &[(1, "1")], Relation::GreaterEqual, "1");
    let mut solver = AtomSolver::new(table);
    for literal in rows.into_iter().chain([first, second]) {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100_000).unwrap() else {
        panic!("x_0 + x_1 <= 1 with both at least 1 is a conflict");
    };
    (solver, explanation)
}

/// 3,000 variables and 3,000 rows: the cross-check reads each asserted
/// literal's bounds once and the premises' few entries, far below the
/// nine million entries of a dense system of the table's width.
#[test]
fn a_wide_conflict_is_cross_checked_within_its_step_budget() {
    let (solver, explanation) = ring_conflict(3_000);
    let (accepted, steps) = accepts_counted(&solver, &explanation);
    assert!(accepted);
    assert!(
        steps <= solver.assertion_order().len() + 64,
        "{steps} steps for {} assertions",
        solver.assertion_order().len()
    );
}

/// A combination the conflict does not consist of is refused: a raised
/// multiplier leaves a nonzero sum, a dropped premise leaves no
/// contradiction, a repeated premise is refused outright.
#[test]
fn a_wrong_farkas_combination_is_refused() {
    let (solver, explanation) = ring_conflict(4);
    assert!(accepts(&solver, &explanation));
    let mut raised = explanation.clone();
    raised.conflict.premises[0].1 = raised.conflict.premises[0].1.add(&q("1"));
    assert!(!accepts(&solver, &raised));
    let mut dropped = explanation.clone();
    dropped.conflict.premises.pop();
    assert!(!accepts(&solver, &dropped));
    let mut repeated = explanation.clone();
    let first = repeated.conflict.premises[0].clone();
    repeated.conflict.premises.push(first);
    assert!(!accepts(&solver, &repeated));
    let mut misnamed = explanation.clone();
    misnamed.clause.pop();
    assert!(!accepts(&solver, &misnamed));
}

/// A premise must be the strongest asserted bound on its variable and side:
/// once `x_0 >= 2` is asserted, a combination over `x_0 >= 1` is refused.
#[test]
fn a_premise_weaker_than_an_asserted_bound_is_refused() {
    let (mut solver, explanation) = ring_conflict(4);
    assert!(accepts(&solver, &explanation));
    let tighter = solver
        .intern(
            &super::expression(&[(0, "1")], "0"),
            Relation::GreaterEqual,
            &super::expression(&[], "2"),
        )
        .unwrap();
    solver.assert(tighter).unwrap();
    assert!(!accepts(&solver, &explanation));
}

/// A constant contradiction's bound has no variable: it is read from its
/// literal's recipe and accepted alone.
#[test]
fn a_constant_contradiction_is_cross_checked() {
    let mut table = AtomTable::new(1).unwrap();
    let never = intern(&mut table, &[], Relation::GreaterEqual, "1");
    let mut solver = AtomSolver::new(table);
    solver.assert(never).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("0 >= 1 is a conflict");
    };
    assert!(accepts(&solver, &explanation));
}

/// The extra premise changes neither the sum nor the contradiction; its
/// zero multiplier must be refused independently of the arithmetic.
fn zero_weight_explanation() -> (AtomSolver, Explanation) {
    let (solver, mut explanation) = ring_conflict(4);
    let tag = solver
        .assertion_order()
        .iter()
        .flat_map(|&literal| literal_tags(&solver, literal))
        .find(|tag| {
            !explanation
                .conflict
                .premises
                .iter()
                .any(|(premise, _)| premise == *tag)
        })
        .copied()
        .unwrap();
    explanation.conflict.premises.push((tag, q("0")));
    explanation
        .clause
        .push(solver.table().bound(tag).unwrap().literal.complement());
    explanation.clause.sort();
    explanation.clause.dedup();
    (solver, explanation)
}

/// Both asserted bounds are strongest, but their sum is the tautology
/// `0 <= 0`, with no strict inequality to make it contradictory.
fn non_strict_zero_explanation() -> (AtomSolver, Explanation) {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
    let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(lower).unwrap();
    solver.assert(upper).unwrap();
    let premises = [lower, upper]
        .into_iter()
        .map(|literal| (literal_tags(&solver, literal)[0], q("1")))
        .collect();
    let mut clause = vec![lower.complement(), upper.complement()];
    clause.sort();
    let explanation = Explanation {
        conflict: super::super::super::tableau::Conflict { premises },
        clause,
    };
    (solver, explanation)
}

/// The arithmetic still refutes, but one of its premises is absent from
/// the assertions of the solver receiving the explanation.
fn unasserted_premise_explanation() -> (AtomSolver, Explanation) {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
    let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(lower).unwrap();
    solver.push();
    solver.assert(upper).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("x >= 1 and x <= 0 is a conflict");
    };
    solver.pop(1).unwrap();
    (solver, explanation)
}

#[test]
fn combination_refuses_zero_weight_premise() {
    let (solver, explanation) = zero_weight_explanation();
    assert!(!combination_refutes(&solver, &explanation, &mut 0));
}

#[test]
fn clause_refuses_zero_weight_premise() {
    let (solver, explanation) = zero_weight_explanation();
    assert!(!clause_follows(&solver, &explanation, &mut 0));
}

#[test]
fn combination_refuses_non_strict_zero_sum() {
    let (solver, explanation) = non_strict_zero_explanation();
    assert!(!combination_refutes(&solver, &explanation, &mut 0));
}

#[test]
fn clause_refuses_non_strict_zero_sum() {
    let (solver, explanation) = non_strict_zero_explanation();
    assert!(!clause_follows(&solver, &explanation, &mut 0));
}

#[test]
fn combination_refuses_unasserted_premise() {
    let (solver, explanation) = unasserted_premise_explanation();
    assert!(!combination_refutes(&solver, &explanation, &mut 0));
}

#[test]
fn clause_refuses_unasserted_premise() {
    let (solver, explanation) = unasserted_premise_explanation();
    assert!(!clause_follows(&solver, &explanation, &mut 0));
}

#[test]
fn combination_accepts_genuine_conflict() {
    let (solver, explanation) = ring_conflict(4);
    assert!(combination_refutes(&solver, &explanation, &mut 0));
}

#[test]
fn clause_accepts_genuine_conflict() {
    let (solver, explanation) = ring_conflict(4);
    assert!(clause_follows(&solver, &explanation, &mut 0));
}
