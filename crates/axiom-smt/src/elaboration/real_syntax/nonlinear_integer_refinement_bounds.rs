use super::*;

pub(in super::super) const NARROW_WIDTH: u32 = 4;

pub(in super::super) type Interval = (Option<Rational>, Option<Rational>);

fn constants(
    original: &Originals,
    meter: &mut Meter<'_>,
) -> Result<Vec<Option<refinement::Value>>, String> {
    meter
        .take(original.nodes.len())
        .map_err(|reason| format!("{reason:?}"))?;
    Ok(refinement::values(
        &original.nodes,
        &[],
        &vec![false; original.nodes.len()],
        &HashMap::new(),
        &[],
        meter.bits,
    ))
}

fn variable_intervals(
    original: &Originals,
    constants: &[Option<refinement::Value>],
    meter: &mut Meter<'_>,
) -> Result<Vec<Interval>, String> {
    let clauses = search::clauses(&original.nodes, &original.roots, meter.control)
        .ok_or_else(|| "integer factor bounds stopped".to_string())?;
    meter
        .take(original.symbols.len())
        .map_err(|reason| format!("{reason:?}"))?;
    let mut intervals = vec![(None, None); original.symbols.len()];
    for id in clauses {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        let node = &original.nodes[id];
        let (node, negated) = if node.kind == K::Not && node.args.len() == 1 {
            (&original.nodes[node.args[0] as usize], true)
        } else {
            (node, false)
        };
        let kind = match (node.kind, negated) {
            (K::LessThan, true) => K::GreaterEqual,
            (K::LessEqual, true) => K::GreaterThan,
            (K::GreaterThan, true) => K::LessEqual,
            (K::GreaterEqual, true) => K::LessThan,
            (kind, false)
                if matches!(
                    kind,
                    K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual | K::Equal
                ) =>
            {
                kind
            }
            _ => continue,
        };
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        for (variable, constant, reversed) in [(left, right, false), (right, left, true)] {
            let K::Variable(symbol) = original.nodes[variable as usize].kind else {
                continue;
            };
            let Some(refinement::Value::Number(value)) = constants[constant as usize].as_ref()
            else {
                continue;
            };
            if *value.denom() != 1 {
                continue;
            }
            let kind = match (kind, reversed) {
                (K::LessThan, true) => K::GreaterThan,
                (K::LessEqual, true) => K::GreaterEqual,
                (K::GreaterThan, true) => K::LessThan,
                (K::GreaterEqual, true) => K::LessEqual,
                _ => kind,
            };
            let lower = match kind {
                K::GreaterThan => Some(value.clone() + 1),
                K::GreaterEqual | K::Equal => Some(value.clone()),
                _ => None,
            };
            let upper = match kind {
                K::LessThan => Some(value.clone() - 1),
                K::LessEqual | K::Equal => Some(value.clone()),
                _ => None,
            };
            let (low, high) = &mut intervals[symbol as usize];
            if let Some(value) = lower {
                if low.as_ref().is_none_or(|previous| value > *previous) {
                    *low = Some(value);
                }
            }
            if let Some(value) = upper {
                if high.as_ref().is_none_or(|previous| value < *previous) {
                    *high = Some(value);
                }
            }
        }
    }
    Ok(intervals)
}

pub(in super::super) fn intervals(
    original: &Originals,
    meter: &mut Meter<'_>,
) -> Result<Vec<Interval>, String> {
    let constants = constants(original, meter)?;
    variable_intervals(original, &constants, meter)
}

/// Signed widths covering unconditional integer bounds, capped by the current model probe.
pub(in crate::elaboration::real_syntax) fn variable_widths(
    original: &Originals,
    maximum: u32,
    meter: &mut Meter<'_>,
) -> Result<Vec<u32>, String> {
    intervals(original, meter)?
        .into_iter()
        .map(|(low, high)| {
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            Ok(match (low, high) {
                (Some(low), Some(high)) if low <= high => maximum.min(
                    low.numer()
                        .signed_bits()
                        .max(high.numer().signed_bits())
                        .max(1),
                ),
                _ => maximum,
            })
        })
        .collect()
}

/// The smallest unsigned width holding every value in a span, at least one bit. Computed
/// from the span alone so the encoding and its eligibility checks never disagree.
pub(in crate::elaboration::real_syntax) fn unsigned_offset_width(span: i128) -> u32 {
    debug_assert!(span >= 1);
    let mut bits = 1u32;
    let mut capacity = 2u128;
    let span = span as u128;
    while capacity < span {
        bits += 1;
        capacity <<= 1;
    }
    bits
}

/// The whole finite, consistent integer range of each symbol, for the bounded unsigned offset
/// encoding. `None` when the symbol has missing, contradictory or non-integer bounds, or when
/// the whole range does not fit the original signed probe width; the legacy width term covers
/// those symbols instead.
pub(in crate::elaboration::real_syntax) fn bounded_offsets(
    original: &Originals,
    maximum: u32,
    meter: &mut Meter<'_>,
) -> Result<Vec<Option<(i128, i128)>>, String> {
    intervals(original, meter)?
        .into_iter()
        .map(|(low, high)| {
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            let Some(low) = low else {
                return Ok(None);
            };
            let Some(high) = high else {
                return Ok(None);
            };
            if low > high || *low.denom() != 1 || *high.denom() != 1 {
                return Ok(None);
            }
            let signed = low
                .numer()
                .signed_bits()
                .max(high.numer().signed_bits())
                .max(1);
            if signed > maximum {
                return Ok(None);
            }
            let (Some(low), Some(high)) = (low.numer().to_i128(), high.numer().to_i128()) else {
                return Ok(None);
            };
            let Some(span) = high.checked_sub(low).and_then(|span| span.checked_add(1)) else {
                return Ok(None);
            };
            let bits = unsigned_offset_width(span);
            if bits >= signed {
                return Ok(None);
            }
            Ok(Some((low, high)))
        })
        .collect()
}

pub(super) fn node_intervals(
    original: &Originals,
    meter: &mut Meter<'_>,
) -> Result<Vec<Option<(Rational, Rational)>>, String> {
    let constants = constants(original, meter)?;
    let intervals = variable_intervals(original, &constants, meter)?;
    let mut lifted: Vec<Option<(Rational, Rational)>> = Vec::with_capacity(original.nodes.len());
    for node in &original.nodes {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        let interval = match node.kind {
            K::Variable(symbol) => {
                let (low, high) = &intervals[symbol as usize];
                low.clone().zip(high.clone())
            }
            K::UnaryMinus if node.args.len() == 1 => lifted[node.args[0] as usize]
                .as_ref()
                .map(|(low, high)| (-high.clone(), -low.clone())),
            K::Add | K::Sub | K::Mul => {
                meter
                    .take(node.args.len())
                    .map_err(|reason| format!("{reason:?}"))?;
                let mut variable = None;
                let mut offset = Rational::new();
                let mut negative = false;
                let mut compatible = true;
                for (position, &arg) in node.args.iter().enumerate() {
                    let subtract = node.kind == K::Sub && (node.args.len() == 1 || position != 0);
                    match constants[arg as usize].as_ref() {
                        Some(refinement::Value::Number(value)) if *value.denom() == 1 => {
                            if node.kind == K::Mul {
                                if value == &-1 {
                                    negative = !negative;
                                } else if value != &1 {
                                    compatible = false;
                                    break;
                                }
                            } else {
                                if subtract {
                                    offset -= value;
                                } else {
                                    offset += value;
                                }
                                if !refinement::within(&offset, meter.bits) {
                                    compatible = false;
                                    break;
                                }
                            }
                        }
                        None if variable.is_none() => {
                            let Some((low, high)) = lifted[arg as usize].as_ref() else {
                                compatible = false;
                                break;
                            };
                            variable = Some(if subtract {
                                (-high.clone(), -low.clone())
                            } else {
                                (low.clone(), high.clone())
                            });
                        }
                        _ => {
                            compatible = false;
                            break;
                        }
                    }
                }
                variable.filter(|_| compatible).map(|(low, high)| {
                    if node.kind == K::Mul {
                        if negative {
                            (-high, -low)
                        } else {
                            (low, high)
                        }
                    } else {
                        (low + &offset, high + &offset)
                    }
                })
            }
            _ => None,
        };
        lifted.push(interval.filter(|(low, high)| {
            low <= high
                && refinement::within(low, meter.bits)
                && refinement::within(high, meter.bits)
        }));
    }
    Ok(lifted)
}

pub(super) fn narrow(original: &Originals, meter: &mut Meter<'_>) -> Result<Vec<bool>, String> {
    node_intervals(original, meter)?
        .into_iter()
        .map(|interval| {
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            Ok(interval.is_some_and(|(low, high)| high - low <= NARROW_WIDTH))
        })
        .collect()
}
