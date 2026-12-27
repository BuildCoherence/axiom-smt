//! For a coefficient multiplying a square, try small rational values
//! of the squared variable and solve the resulting linear equation for
//! the coefficient. Keep only guesses inside all known unary bounds.

use super::*;

pub(super) fn sample(
    rows: &[Row],
    count: usize,
    control: &CheckControl,
) -> Option<(u32, Rational)> {
    let mut values = vec![Rational::new(); count];
    for row in rows {
        control.poll().ok()?;
        if row.kind == K::Equal && row.variables.count_ones() == 1 {
            let var = row.variables.trailing_zeros();
            let p = row.poly.univariate(var, &values)?;
            if p.len() == 2 {
                values[var as usize] = parameter::rational_roots(&p).pop()?;
            }
        }
    }
    for row in rows {
        control.poll().ok()?;
        if row.kind != K::Equal {
            continue;
        }
        for term in row.poly.0.keys() {
            let (coeff, square) = match term.as_slice() {
                [(c, 1), (s, 2)] | [(s, 2), (c, 1)] => (*c, *s),
                _ => continue,
            };
            let mut bounds = Vec::new();
            for bound in rows {
                control.poll().ok()?;
                if bound.variables == 1u128 << coeff {
                    bounds.push((bound.kind, bound.poly.univariate(coeff, &values)?));
                }
            }
            if bounds.is_empty() {
                continue;
            }
            let mut seed = values.clone();
            for denominator in 1..=5 {
                for numerator in 1..=2 * denominator {
                    control.poll().ok()?;
                    seed[square as usize] = Rational::from((numerator, denominator));
                    let p = row.poly.univariate(coeff, &seed)?;
                    if p.len() != 2 {
                        continue;
                    }
                    let root = parameter::rational_roots(&p).pop()?;
                    if bounds
                        .iter()
                        .all(|(kind, p)| holds(*kind, evaluate(p, &root).cmp0()) == Some(true))
                    {
                        return Some((coeff, root));
                    }
                }
            }
        }
    }
    None
}
