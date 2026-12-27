//! Propose a lattice point for a narrow polyhedron with one free direction.
//! All floating-point calculations here are speculative. Only the caller's
//! exact validation against the original assertions can accept a model.
use super::super::{pipe, q, Boolean, ExactRational, Lowered, Relation};
use super::{Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;

struct Row {
    coefficients: Vec<f64>,
    bound: f64,
}

fn integer(value: &ExactRational) -> Option<f64> {
    let (value, 1) = value.as_small()? else {
        return None;
    };
    Some(value as f64)
}

fn rows(lowered: &Lowered, meter: &mut Meter<'_>) -> Option<Vec<Row>> {
    let input = &lowered.input;
    let n = input.integer_variables as usize;
    let m = input.atoms.len();
    if !(2..=128).contains(&n)
        || !(n..=4 * n).contains(&m)
        || input.boolean_variables != 0
        || lowered.integer_symbols.len() != n
    {
        return None;
    }
    meter.take(input.nodes.len()).ok()?;
    if !input.nodes.iter().all(|node| {
        matches!(
            node,
            Boolean::And(..) | Boolean::Atom(_) | Boolean::Constant(true)
        )
    }) {
        return None;
    }
    let mut rows = Vec::with_capacity(m);
    let mut nonzero = 0;
    for (left, relation, right) in &input.atoms {
        let (lhs, rhs) = match relation {
            Relation::Greater | Relation::GreaterEqual => (left, right),
            Relation::Less | Relation::LessEqual => (right, left),
            _ => return None,
        };
        meter.take(n + lhs.terms.len() + rhs.terms.len()).ok()?;
        let mut coefficients = vec![0.; n];
        for (expr, sign) in [(lhs, 1.), (rhs, -1.)] {
            for (index, value) in &expr.terms {
                coefficients[*index as usize] += sign * integer(value)?;
            }
        }
        nonzero += coefficients.iter().filter(|&&c| c != 0.).count();
        let strict = matches!(relation, Relation::Less | Relation::Greater);
        let bound = integer(&rhs.constant)? - integer(&lhs.constant)? + f64::from(strict);
        rows.push(Row {
            coefficients,
            bound,
        });
    }
    (4 * nonzero >= m * n).then_some(rows)
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

struct Line {
    point: Vec<f64>,
    margin: Vec<f64>,
    direction: Vec<f64>,
    transverse: Vec<f64>,
}

fn normalize(vector: &mut [f64]) {
    let max = vector.iter().map(|x| x.abs()).fold(0., f64::max);
    for value in vector {
        *value /= max;
    }
}

// Fit A x ≈ b + margin to the inequality faces. Column-pivoted Householder
// QR handles both right-hand sides (b and ones) in one pass. Row scaling
// lets us try distances to faces as well as algebraic residuals.
fn fit(rows: &[Row], scaled: bool, meter: &mut Meter<'_>) -> Option<Line> {
    let m = rows.len();
    let n = rows[0].coefficients.len();
    let mut cols = vec![vec![0.; m]; n + 2];
    for (i, row) in rows.iter().enumerate() {
        let a = &row.coefficients;
        let weight = if scaled { dot(a, a).sqrt().recip() } else { 1. };
        if !weight.is_finite() {
            return None;
        }
        for (col, value) in cols.iter_mut().zip(a) {
            col[i] = weight * value;
        }
        cols[n][i] = weight * row.bound;
        cols[n + 1][i] = weight;
    }
    let mut order: Vec<_> = (0..n).collect();
    let mut threshold = 0.;
    let free = n - 1;
    for k in 0..n {
        meter.take(4 * (m - k) * (n + 2 - k)).ok()?;
        let (pivot, norm2) = (k..n)
            .map(|j| {
                let tail = &cols[j][k..];
                (j, dot(tail, tail))
            })
            .max_by(|a, b| a.1.total_cmp(&b.1))?;
        let norm = norm2.sqrt();
        if k == 0 {
            threshold = norm * 1e-9;
        }
        if k == free {
            if norm > threshold {
                return None;
            }
            break;
        }
        if norm <= threshold {
            return None;
        }
        order.swap(pivot, k);
        cols.swap(pivot, k);
        let mut v = cols[k][k..].to_vec();
        v[0] += norm.copysign(v[0]);
        let beta = 2. / dot(&v, &v);
        for col in &mut cols[k..] {
            let tail = &mut col[k..];
            let factor = beta * dot(&v, tail);
            for (value, entry) in tail.iter_mut().zip(&v) {
                *value -= factor * entry;
            }
        }
    }
    let solve = |rhs: &[f64]| {
        let mut x = vec![0.; n];
        for i in (0..free).rev() {
            let sum = (i + 1..free).map(|j| cols[j][i] * x[order[j]]).sum::<f64>();
            x[order[i]] = (rhs[i] - sum) / cols[i][i];
        }
        x
    };
    // Solve R y = last column of R, so (y, -1) follows the null space.
    let mut direction = solve(&cols[free]);
    direction[order[free]] = -1.;
    normalize(&mut direction);
    // The last independent pivot has the smallest diagonal magnitude.
    // Vary just that transformed equation, removing the free component
    // so the extra trials actually move across the fitted line.
    let mut unit = vec![0.; free];
    unit[free - 1] = 1.;
    let mut transverse = solve(&unit);
    let projection = dot(&transverse, &direction) / dot(&direction, &direction);
    for (value, d) in transverse.iter_mut().zip(&direction) {
        *value -= projection * d;
    }
    normalize(&mut transverse);
    Some(Line {
        point: solve(&cols[n]),
        margin: solve(&cols[n + 1]),
        direction,
        transverse,
    })
}

pub(in super::super) fn propose(
    originals: &Originals,
    lowered: &Lowered,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let rows = rows(lowered, &mut meter)?;
    let mut lines = Vec::with_capacity(2);
    let mut rounded = vec![0.; rows[0].coefficients.len()];
    for offset in [0., 0.5, -0.5, 1., -1., 1.5, -1.5, 2., -2.] {
        for index in 0..2 {
            if lines.len() == index {
                lines.push(fit(&rows, index != 0, &mut meter)?);
            }
            let Line {
                point,
                margin,
                direction,
                transverse,
            } = &lines[index];
            for slack in [0., 0.5, -0.5, 1., 2.] {
                let origin: Vec<_> = point
                    .iter()
                    .zip(margin)
                    .zip(transverse)
                    .map(|((x, d), w)| x + slack * d + offset * w)
                    .collect();
                // Start near the minimum-norm solution. Step at most a quarter
                // of an integer in any coordinate before rounding again.
                let center = -dot(&origin, direction) / dot(direction, direction);
                for step in -16..=16 {
                    meter.take(rows.len() * point.len()).ok()?;
                    let t = center + f64::from(step) * 0.25;
                    for ((value, x), d) in rounded.iter_mut().zip(&origin).zip(direction) {
                        *value = (x + t * d).round();
                    }
                    if rounded.iter().all(|x| x.abs() < (1u64 << 53) as f64)
                        && rows
                            .iter()
                            .all(|row| dot(&row.coefficients, &rounded) >= row.bound)
                    {
                        let integers: Vec<_> = rounded.iter().map(|&x| q(x as i64)).collect();
                        return pipe::candidate(originals, lowered, &integers, &[], &mut meter)
                            .ok();
                    }
                }
            }
        }
    }
    None
}
