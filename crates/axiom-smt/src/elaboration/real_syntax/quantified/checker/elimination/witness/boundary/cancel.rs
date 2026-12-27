//! Eliminate a shared term from two equations, then cancel a linear
//! factor that a strict inequality proves nonzero.
use super::*;

fn quotient(e: &mut Elimination, p: &Poly, factor: &Poly) -> Option<Poly> {
    let (x, c) = factor.terms.first_key_value()?;
    if x.contains('*') || independent(p, x) {
        return None;
    }
    // Divide in x. For p = f*x² + d*x + h and factor = c*x + r,
    // the leading coefficient of the quotient is f/c.
    let [_, mut d, f] = coefficients(p, x)?;
    let inv = c.clone().recip();
    let lead = f.scaled(&inv);
    let mut rest = factor.clone();
    rest.terms.remove(x);
    d.add(&multiply(e, &lead, &rest)?, &(-1).into());
    let mut q = d.scaled(&inv);
    let variable = Poly {
        terms: BTreeMap::from([(x.clone(), 1.into())]),
        ..Poly::default()
    };
    q.add(&multiply(e, &lead, &variable)?, &1.into());
    (multiply(e, &q, factor)? == *p).then_some(q)
}

fn consequences(e: &mut Elimination, rows: &[Bound]) -> Option<Vec<Bound>> {
    let factors: Vec<_> = rows
        .iter()
        .filter(|r| {
            r.strict && r.value.terms.len() == 2 && r.value.terms.keys().all(|x| !x.contains('*'))
        })
        .collect();
    if factors.is_empty() {
        return None;
    }
    let mut equations = Vec::<&Poly>::new();
    let mut extra = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let p = &row.value;
        if p.terms.len() < 2 {
            continue;
        }
        let opposite = negative(p);
        if !rows[..i].iter().any(|r| r.value == opposite) {
            continue;
        }
        for &q in &equations {
            for (x, c) in &p.terms {
                e.charge(0).ok()?;
                let Some(d) = q.terms.get(x) else {
                    continue;
                };
                let mut difference = p.clone();
                difference.add(q, &-Rational::from(c / d));
                for factor in &factors {
                    let Some(value) = quotient(e, &difference, &factor.value) else {
                        continue;
                    };
                    extra.push(Bound {
                        value: negative(&value),
                        strict: false,
                    });
                    extra.push(Bound {
                        value,
                        strict: false,
                    });
                    if extra.len() > 16 {
                        return None;
                    }
                }
            }
        }
        equations.push(p);
    }
    (!extra.is_empty()).then_some(extra)
}

pub(super) fn refute(e: &mut Elimination, rows: &[Bound]) -> Option<()> {
    let mut extended = consequences(e, rows)?;
    extended.extend_from_slice(rows);
    signed_monomials(e, &mut extended)?;
    // Multiply by each one-variable lower and upper bound. Both
    // factors are nonpositive, so their negated product is <= 0.
    let count = extended.len();
    for bound in rows {
        let Some((x, c)) = bound.value.terms.first_key_value() else {
            continue;
        };
        if bound.value.terms.len() != 1
            || x.contains('*')
            || !rows.iter().any(|other| {
                (bound.value.constant != 0 || other.value.constant != 0)
                    && other.value.terms.len() == 1
                    && other
                        .value
                        .terms
                        .get(x)
                        .is_some_and(|d| (c < &0) != (d < &0))
            })
        {
            continue;
        }
        for i in 0..count {
            if extended.len() >= 160 {
                return None;
            }
            let value = negative(&multiply(e, &bound.value, &extended[i].value)?);
            extended.push(Bound {
                value,
                strict: false,
            });
        }
    }
    project(e, extended)
}
