use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Magnitude,
    Monotonicity,
    Corners,
}

pub(super) fn planes(
    originals: &Originals,
    abstraction: &Abstraction,
    reachable: &[bool],
    values: &[Option<refinement::Value>],
    remaining: &mut usize,
    meter: &mut Meter<'_>,
    mode: Mode,
) -> Result<Vec<(String, Claim)>, String> {
    let number = |id: u32| match values.get(id as usize)?.as_ref()? {
        refinement::Value::Number(value) => Some(value),
        _ => None,
    };
    let mut lemmas = Vec::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        if !reachable[id] || !abstraction.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        let (Some(a), Some(b), Some(t)) = (number(left), number(right), number(id as u32)) else {
            continue;
        };
        let product = Rational::from(a * b);
        let lower = t.clone().abs() < product.clone().abs();
        if a == &0
            || b == &0
            || t.clone().abs() == product.clone().abs()
            || (mode != Mode::Monotonicity && !lower)
        {
            continue;
        }
        let round = |value: &Rational| {
            let value = value.clone().abs();
            if lower {
                value.floor()
            } else {
                value.ceil()
            }
        };
        let abs_a = round(a);
        let abs_b = round(b);
        let bound = Rational::from(&abs_a * &abs_b);
        if abs_a == 0
            || abs_b == 0
            || (lower && t.clone().abs() >= bound)
            || (!lower && t.clone().abs() <= bound)
        {
            continue;
        }
        // Opposite zero-coordinate anchors cover all outward sign regions
        // while keeping the coefficient on the smaller factor.
        let anchors = if mode == Mode::Magnitude {
            let (a, b) = if abs_a <= abs_b {
                (abs_a, Rational::from(0))
            } else {
                (Rational::from(0), abs_b)
            };
            vec![
                (a.clone(), b.clone(), true),
                (a.clone(), b.clone(), false),
                (-a.clone(), -b.clone(), true),
                (-a.clone(), -b.clone(), false),
            ]
        } else if mode == Mode::Corners {
            vec![
                (abs_a.clone(), abs_b.clone(), true),
                (abs_a.clone(), -abs_b.clone(), false),
                (-abs_a.clone(), abs_b.clone(), false),
                (-abs_a.clone(), -abs_b.clone(), true),
            ]
        } else {
            let a = if a < &0 { -abs_a } else { abs_a };
            let b = if b < &0 { -abs_b } else { abs_b };
            let positive = product > 0;
            if lower {
                vec![(a, b, positive)]
            } else {
                vec![(a, Rational::from(0), !positive)]
            }
        };
        for (a, b, lower) in anchors {
            if *remaining == 0 {
                return Ok(lemmas);
            }
            *remaining -= 1;
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            lemmas.extend(
                refinement::integer_planes(
                    &abstraction.names,
                    id as u32,
                    [left, right],
                    [&a, &b],
                    meter.bits,
                )
                .into_iter()
                .filter(|(_, claim)| {
                    matches!(claim.schema, Schema::ProductPlane { lower: direction, .. } if direction == lower)
                }),
            );
        }
    }
    Ok(lemmas)
}
