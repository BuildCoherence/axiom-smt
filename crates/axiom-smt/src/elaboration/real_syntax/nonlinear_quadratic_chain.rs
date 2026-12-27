//! Complete a guarded conjunction by propagating equations with a single
//! remaining unknown. Only rational roots are tried. Free parameters can
//! start at zero or a boundary, so failure is always inconclusive.

use super::*;
use std::collections::HashSet;

#[path = "nonlinear_quadratic_coefficient.rs"]
mod coefficient;

struct Row {
    kind: K,
    poly: Polynomial,
    variables: u128,
    squares: u128,
}

pub(super) fn search(
    nodes: &[RealNode],
    roots: &[RealRoot],
    count: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    if count > 96 || !nodes.iter().any(|n| n.kind == K::Mul) {
        return None;
    }
    let polys = polynomials(nodes, control)?;
    let mut rows = Vec::new();
    let mut cubic = false;
    let mut seen = HashSet::new();
    for id in clauses(nodes, roots, control)? {
        control.poll().ok()?;
        if !seen.insert(id) {
            continue;
        }
        let node = &nodes[id];
        if !matches!(
            node.kind,
            K::Equal | K::GreaterEqual | K::LessEqual | K::GreaterThan | K::LessThan
        ) {
            continue;
        }
        let [x, y] = node.args.as_ref() else { continue };
        let (Some(a), Some(b)) = (&polys[*x as usize], &polys[*y as usize]) else {
            continue;
        };
        let poly = a.add(b, -1);
        if poly.0.len() > 32 {
            return None;
        }
        for term in poly.0.keys() {
            match term.iter().map(|p| p.1).sum::<u32>() {
                0..=2 => (),
                3 => cubic = true,
                _ => return None,
            }
        }
        let mut variables = 0;
        let mut squares = 0;
        for (var, degree) in poly.degrees() {
            variables |= 1u128 << var;
            if degree == 2 {
                squares |= 1u128 << var;
            }
        }
        rows.push(Row {
            kind: node.kind,
            poly,
            variables,
            squares,
        });
    }
    if !rows.iter().any(|r| r.kind == K::Equal && r.squares != 0) {
        return None;
    }
    let mut values = vec![Rational::new(); count];
    if cubic {
        let (var, root) = coefficient::sample(&rows, count, control)?;
        return branch(&rows, &mut values, 0, (var, vec![root]), accept, control);
    }
    complete(&rows, &mut values, 0, accept, control)
}

fn complete(
    rows: &[Row],
    values: &mut [Rational],
    fixed: u128,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let mut free = None;
    let mut boundary = None;
    for row in rows {
        control.poll().ok()?;
        let left = row.variables & !fixed;
        match left.count_ones() {
            0 => {
                if !holds(row.kind, row.poly.value(values, 512, control)?.cmp0())? {
                    return None;
                }
            }
            1 => {
                let var = left.trailing_zeros();
                let p = row.poly.univariate(var, values)?;
                if p.is_empty() {
                    continue;
                }
                if row.kind != K::Equal {
                    if !holds(row.kind, p[0].cmp0())? {
                        boundary = Some((var, parameter::rational_roots(&p)));
                    }
                    continue;
                }
                let mut roots = parameter::rational_roots(&p);
                roots.dedup();
                roots.sort_by(|a, b| b.cmp(a));
                return branch(rows, values, fixed, (var, roots), accept, control);
            }
            2 if row.kind == K::Equal && (left & row.squares).count_ones() == 1 => {
                free = Some((left & row.squares).trailing_zeros());
            }
            _ => (),
        }
    }
    if let Some(var) = free {
        let mut samples = vec![Rational::new()];
        // An adjacent equation may change sign between samples.
        // Unassigned slots are zero, so restricting it to this variable
        // samples the point where the other unknown vanishes.
        for row in rows {
            control.poll().ok()?;
            let left = row.variables & !fixed;
            if row.kind != K::Equal || left.count_ones() != 2 || left & (1u128 << var) == 0 {
                continue;
            }
            let p = row.poly.univariate(var, values)?;
            if p.len() == 2 {
                let root = parameter::rational_roots(&p).pop()?;
                if !samples.contains(&root) {
                    samples.push(root);
                    if samples.len() == 5 {
                        break;
                    }
                }
            }
        }
        return branch(rows, values, fixed, (var, samples), accept, control);
    }
    if let Some(choice) = boundary {
        return branch(rows, values, fixed, choice, accept, control);
    }
    let point: Vec<_> = values
        .iter()
        .cloned()
        .map(|r| {
            let (n, d) = r.into_numer_denom();
            RealEvalValue::Real(RealRational::from_parts(n, d))
        })
        .collect();
    accept(&point).then_some(point)
}

fn branch(
    rows: &[Row],
    values: &mut [Rational],
    fixed: u128,
    (var, roots): (u32, Vec<Rational>),
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    for root in roots {
        control.poll().ok()?;
        if root.numer().significant_bits() > 256 || root.denom().significant_bits() > 256 {
            continue;
        }
        values[var as usize] = root;
        let result = complete(rows, values, fixed | (1u128 << var), accept, control);
        values[var as usize] = Rational::new();
        if result.is_some() {
            return result;
        }
    }
    None
}
