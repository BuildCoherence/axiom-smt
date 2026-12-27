//! The maximal-gap (Frobenius coin problem) shape over one free integer:
//! `x >= 0`, `x` is not a non-negative combination of a fixed set of
//! positive coins, and every integer that is not such a combination is at
//! most `x`. The witness is the Frobenius number, computed from the Apery
//! set of the smallest coin (shortest paths on residues modulo it).
//!
//! The computation is not trusted: the returned distance vector is
//! re-verified before any model is published. Each distance must be
//! congruent to its residue, must be representable along its predecessor
//! chain, and must satisfy the Bellman inequalities
//! `w[(r + c) mod a0] <= w[r] + c` for every residue `r` and coin `c`.
//! Those inequalities imply by induction on the number of coins that every
//! representable number `n` of residue `r` satisfies `n >= w[r]`, so
//! `w[f mod a0] > f` proves `f` is a gap, and `w[r] <= max w` with
//! `f = max w - a0` proves every `n > f` is representable (its residue
//! distance differs from `n` by a multiple of `a0` and exceeds `-a0`).
//! Any deviation from the exact shape abstains.

use super::*;
use crate::elaboration::real_syntax::RealSyntaxEnvironment;

const MAX_APERY_RESIDUES: usize = 100_000;

pub(super) fn model(
    originals: &[Expression],
    environment: &RealSyntaxEnvironment,
    control: &Rc<CheckControl>,
) -> Option<ScriptModel> {
    control.poll().ok()?;
    let [symbol] = environment.symbols.as_slice() else {
        return None;
    };
    if !symbol.arg_sorts.is_empty() || symbol.result_sort != Ty::Integer {
        return None;
    }
    let [assertion] = originals else {
        return None;
    };
    let free = "v0";
    let Expression::Application(Op::And, Ty::Boolean, conjuncts) = assertion else {
        return None;
    };
    if conjuncts.len() != 3 {
        return None;
    }
    let mut nonneg = false;
    let mut gap: Option<Vec<i128>> = None;
    let mut maximal: Option<Vec<i128>> = None;
    for conjunct in conjuncts {
        if nonneg_var(conjunct) == Some(free) {
            if nonneg {
                return None;
            }
            nonneg = true;
        } else if let Some(coins) = parse_gap(conjunct, free) {
            if gap.replace(coins).is_some() {
                return None;
            }
        } else if let Some(coins) = parse_maximal(conjunct, free) {
            if maximal.replace(coins).is_some() {
                return None;
            }
        } else {
            return None;
        }
    }
    let (gap, maximal) = (gap?, maximal?);
    if !nonneg || gap.len() != maximal.len() {
        return None;
    }
    let mut gap_sorted = gap.clone();
    let mut maximal_sorted = maximal;
    gap_sorted.sort_unstable();
    maximal_sorted.sort_unstable();
    if gap_sorted != maximal_sorted {
        return None;
    }
    let value = frobenius_number(&gap_sorted, control)?;
    Some(ScriptModel::from_constants(vec![(
        free.to_owned(),
        "Int",
        value.to_string(),
    )]))
}

fn integer_literal(expression: &Expression) -> Option<i128> {
    let Expression::Number(value, Ty::Integer) = expression else {
        return None;
    };
    (*value.denom() == 1).then(|| value.numer().to_i128())?
}

fn is_zero(expression: &Expression) -> bool {
    integer_literal(expression) == Some(0)
}

fn free_var(expression: &Expression) -> Option<&str> {
    let Expression::Variable(name, Ty::Integer) = expression else {
        return None;
    };
    Some(name)
}

fn nonneg_var(expression: &Expression) -> Option<&str> {
    let Expression::Application(op, Ty::Boolean, args) = expression else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    match op {
        Op::Geq if is_zero(right) => free_var(left),
        Op::Leq if is_zero(left) => free_var(right),
        _ => None,
    }
}

fn nonneg_bound(expression: &Expression) -> Option<usize> {
    let Expression::Application(op, Ty::Boolean, args) = expression else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    let bound = |expression: &Expression| {
        let Expression::Bound(index, Ty::Integer) = expression else {
            return None;
        };
        Some(*index)
    };
    match op {
        Op::Geq if is_zero(right) => bound(left),
        Op::Leq if is_zero(left) => bound(right),
        _ => None,
    }
}

fn peel_universal_int(mut expression: &Expression) -> (usize, &Expression) {
    let mut count = 0;
    while let Expression::Quantifier(true, Ty::Integer, body) = expression {
        count += 1;
        expression = body;
    }
    (count, expression)
}

fn and_args(expression: &Expression) -> Option<&[Expression]> {
    let Expression::Application(Op::And, Ty::Boolean, args) = expression else {
        return None;
    };
    (!args.is_empty()).then_some(args.as_slice())
}

/// The bound indices of a conjunction of non-negativity hypotheses, when
/// it mentions each index below `count` exactly once.
fn nonneg_set(expression: &Expression, count: usize) -> Option<()> {
    let args = and_args(expression)?;
    if args.len() != count {
        return None;
    }
    let mut seen = vec![false; count];
    for argument in args {
        let index = nonneg_bound(argument)?;
        if index >= count || seen[index] {
            return None;
        }
        seen[index] = true;
    }
    Some(())
}

fn disequality(expression: &Expression) -> Option<(&Expression, &Expression)> {
    let Expression::Application(Op::Not, Ty::Boolean, args) = expression else {
        return None;
    };
    let [inner] = args.as_slice() else {
        return None;
    };
    let Expression::Application(Op::Equal, Ty::Boolean, args) = inner else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    Some((left, right))
}

fn collect_sum(expression: &Expression, count: usize, acc: &mut [Option<i128>]) -> Option<()> {
    match expression {
        Expression::Application(Op::Add, Ty::Integer, args) => {
            for arg in args {
                collect_sum(arg, count, acc)?;
            }
            Some(())
        }
        Expression::Application(Op::Mul, Ty::Integer, args) => {
            let [left, right] = args.as_slice() else {
                return None;
            };
            let (bound, coefficient) = match (left, right) {
                (Expression::Bound(index, Ty::Integer), other) => (*index, other),
                (other, Expression::Bound(index, Ty::Integer)) => (*index, other),
                _ => return None,
            };
            let coefficient = integer_literal(coefficient)?;
            if coefficient <= 0 || bound >= count || acc[bound].is_some() {
                return None;
            }
            acc[bound] = Some(coefficient);
            Some(())
        }
        Expression::Bound(index, Ty::Integer) if *index < count && acc[*index].is_none() => {
            acc[*index] = Some(1);
            Some(())
        }
        _ => None,
    }
}

/// The coin for each bound index of a homogeneous sum, or `None` when the
/// term is not exactly one positive-coefficient term per bound variable.
fn sum_coins(expression: &Expression, count: usize) -> Option<Vec<i128>> {
    let mut acc = vec![None; count];
    collect_sum(expression, count, &mut acc)?;
    acc.into_iter().collect()
}

fn implication(expression: &Expression) -> Option<(&Expression, &Expression)> {
    let Expression::Application(Op::Implies, Ty::Boolean, args) = expression else {
        return None;
    };
    let [hypothesis, body] = args.as_slice() else {
        return None;
    };
    Some((hypothesis, body))
}

/// `forall` over `count` coin variables: every non-negative combination is
/// different from `free`. Returns the coins in bound-index order.
fn parse_gap(expression: &Expression, free: &str) -> Option<Vec<i128>> {
    let (count, body) = peel_universal_int(expression);
    if count == 0 {
        return None;
    }
    let (hypothesis, conclusion) = implication(body)?;
    nonneg_set(hypothesis, count)?;
    let (left, right) = disequality(conclusion)?;
    match (free_var(left), free_var(right)) {
        (Some(name), _) if name == free => sum_coins(right, count),
        (_, Some(name)) if name == free => sum_coins(left, count),
        _ => None,
    }
}
/// `forall y, (y is a gap => y <= free)`, with the gap test quantified
/// over the same coin variables. Returns the coins in bound-index order.
fn parse_maximal(expression: &Expression, free: &str) -> Option<Vec<i128>> {
    let (outer, body) = peel_universal_int(expression);
    if outer != 1 {
        return None;
    }
    let (inner, conclusion) = implication(body)?;
    let Expression::Application(op, Ty::Boolean, args) = conclusion else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    let bound = |expression: &Expression| matches!(expression, Expression::Bound(0, Ty::Integer));
    let ordered = match op {
        Op::Leq if bound(left) => free_var(right) == Some(free),
        Op::Geq if bound(right) => free_var(left) == Some(free),
        _ => false,
    };
    if !ordered {
        return None;
    }
    let (count, inner_body) = peel_universal_int(inner);
    if count == 0 {
        return None;
    }
    let (hypothesis, conclusion) = implication(inner_body)?;
    nonneg_set(hypothesis, count)?;
    let (left, right) = disequality(conclusion)?;
    let target = |expression: &Expression| matches!(expression, Expression::Bound(index, Ty::Integer) if *index == count);
    if target(left) {
        sum_coins(right, count)
    } else if target(right) {
        sum_coins(left, count)
    } else {
        None
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    a.abs()
}

/// The Frobenius number of `coins` (sorted, deduplicated), if the Apery
/// computation succeeds and its certificate verifies.
fn frobenius_number(coins: &[i128], control: &CheckControl) -> Option<i128> {
    if coins.len() < 2 || coins.iter().any(|&coin| coin <= 0) {
        return None;
    }
    if coins.windows(2).any(|pair| pair[0] == pair[1]) {
        return None;
    }
    if coins.iter().fold(0i128, |acc, &coin| gcd(acc, coin)) != 1 {
        return None;
    }
    let a0 = usize::try_from(coins[0]).ok()?;
    if !(2..=MAX_APERY_RESIDUES).contains(&a0) {
        return None;
    }
    let mut dist: Vec<Option<i128>> = vec![None; a0];
    let mut prev: Vec<Option<(usize, i128)>> = vec![None; a0];
    dist[0] = Some(0);
    let mut heap: std::collections::BinaryHeap<std::cmp::Reverse<(i128, usize)>> =
        std::collections::BinaryHeap::new();
    heap.push(std::cmp::Reverse((0, 0)));
    while let Some(std::cmp::Reverse((value, residue))) = heap.pop() {
        control.poll().ok()?;
        if dist[residue] != Some(value) {
            continue;
        }
        for &coin in coins {
            control.poll().ok()?;
            let next = (residue + usize::try_from(coin % coins[0]).ok()?) % a0;
            let candidate = value.checked_add(coin)?;
            if dist[next].is_none_or(|known| candidate < known) {
                dist[next] = Some(candidate);
                prev[next] = Some((residue, coin));
                heap.push(std::cmp::Reverse((candidate, next)));
            }
        }
    }
    let dist: Vec<i128> = dist.into_iter().collect::<Option<Vec<_>>>()?;
    if dist[0] != 0 || prev[0].is_some() {
        return None;
    }
    // Representability of each distance along its predecessor chain.
    for (residue, &distance) in dist.iter().enumerate() {
        if distance % coins[0] != residue as i128 {
            return None;
        }
        control.poll().ok()?;
        // A positive coin forces strict descent. Checking one edge per
        // residue proves the entire chain ends at zero without retracing it.
        if residue != 0 {
            let (previous, coin) = prev[residue]?;
            if coins.binary_search(&coin).is_err()
                || dist.get(previous)?.checked_add(coin)? != distance
            {
                return None;
            }
        }
    }
    // Bellman inequalities: the certificate of minimality.
    for residue in 0..a0 {
        for &coin in coins {
            control.poll().ok()?;
            let next = (residue + usize::try_from(coin % coins[0]).ok()?) % a0;
            if dist[next] > dist[residue].checked_add(coin)? {
                return None;
            }
        }
    }
    let largest = *dist.iter().max()?;
    let value = largest.checked_sub(coins[0])?;
    if value < 0 || dist[usize::try_from(value % coins[0]).ok()?] <= value {
        return None;
    }
    Some(value)
}

#[cfg(test)]
mod tests {
    fn frobenius_number(coins: &[i128]) -> Option<i128> {
        super::frobenius_number(
            coins,
            &super::CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }

    #[test]
    fn two_coins() {
        assert_eq!(frobenius_number(&[3, 5]), Some(7));
        assert_eq!(frobenius_number(&[4, 7]), Some(17));
        assert_eq!(frobenius_number(&[2, 3]), Some(1));
        assert_eq!(frobenius_number(&[6, 11]), Some(49));
    }

    #[test]
    fn three_coins() {
        assert_eq!(frobenius_number(&[3, 4, 5]), Some(2));
        assert_eq!(frobenius_number(&[6, 10, 15]), Some(29));
    }

    #[test]
    fn abstains_without_coprime_set() {
        assert_eq!(frobenius_number(&[4, 6]), None);
        assert_eq!(frobenius_number(&[5]), None);
        assert_eq!(frobenius_number(&[1, 7]), None);
    }
}
