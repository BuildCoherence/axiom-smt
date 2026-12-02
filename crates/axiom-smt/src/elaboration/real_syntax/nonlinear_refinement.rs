//! Refinement lemmas for nonlinear products and divisions.
//!
//! Product facts use zero, sign and tangent-plane schemas; division uses a fixed nonzero
//! divisor. SAT requires exact original evaluation; Real
//! refutations also require independent schema admission and a checked linear contradiction.

use std::collections::{HashMap, HashSet};

use rug::{Integer, Rational};

use crate::certify::real_eval::{
    RealEvalValue, RealNode, RealNodeKind as K, RealRational, RealSort,
};
use crate::certify::real_relaxation::refinement::{Claim, Schema};
use crate::check_control::CheckControl;

/// The value of one original node when every fresh term takes its abstract value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Value {
    Number(Rational),
    Truth(bool),
}

fn value_of(value: &RealEvalValue) -> Option<Value> {
    match value {
        RealEvalValue::Int(value) => Some(Value::Number(Rational::from(value.clone()))),
        RealEvalValue::Real(value) => Some(Value::Number(Rational::from((
            value.numerator().clone(),
            value.denominator().clone(),
        )))),
        RealEvalValue::Boolean(value) => Some(Value::Truth(*value)),
        _ => None,
    }
}

/// Euclidean quotient and remainder; `None` for a zero divisor or a non-integer operand.
fn euclidean(dividend: &Rational, divisor: &Rational) -> Option<(Integer, Integer)> {
    if *dividend.denom() != 1 || *divisor.denom() != 1 || *divisor.numer() == 0 {
        return None;
    }
    let modulus = Integer::from(divisor.numer().abs_ref());
    let remainder = Integer::from(dividend.numer().modulo_ref(&modulus));
    let quotient = (dividend.numer().clone() - &remainder) / divisor.numer();
    Some((quotient, remainder))
}

/// The value of every original node: a fresh node takes its abstract value, a symbol its model
/// value, and every other node is computed from its children; `None` where a value is not
/// computed or exceeds `bits`.
pub(super) fn values(
    nodes: &[RealNode],
    names: &[String],
    fresh: &[bool],
    abstract_values: &HashMap<&str, &RealEvalValue>,
    symbols: &[RealEvalValue],
    bits: usize,
) -> Vec<Option<Value>> {
    values_with_zero(
        nodes,
        names,
        fresh,
        abstract_values,
        symbols,
        bits,
        &mut |_, _, _| None,
    )
}

pub(super) fn values_with_zero(
    nodes: &[RealNode],
    names: &[String],
    fresh: &[bool],
    abstract_values: &HashMap<&str, &RealEvalValue>,
    symbols: &[RealEvalValue],
    bits: usize,
    zero: &mut impl FnMut(usize, K, &Rational) -> Option<Rational>,
) -> Vec<Option<Value>> {
    let mut values: Vec<Option<Value>> = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        let value = if fresh[id] {
            bounded_value(
                abstract_values
                    .get(names[id].as_str())
                    .and_then(|value| value_of(value)),
                bits,
            )
        } else {
            value_at_with_zero(id, node, &values, symbols, bits, zero)
        };
        values.push(value);
    }
    values
}

fn bounded_value(value: Option<Value>, bits: usize) -> Option<Value> {
    value.filter(|value| match value {
        Value::Number(number) => within(number, bits),
        Value::Truth(_) => true,
    })
}

pub(super) fn value_at(
    id: usize,
    node: &RealNode,
    values: &[Option<Value>],
    symbols: &[RealEvalValue],
    bits: usize,
) -> Option<Value> {
    value_at_with_zero(id, node, values, symbols, bits, &mut |_, _, _| None)
}

fn value_at_with_zero(
    id: usize,
    node: &RealNode,
    values: &[Option<Value>],
    symbols: &[RealEvalValue],
    bits: usize,
    zero: &mut impl FnMut(usize, K, &Rational) -> Option<Rational>,
) -> Option<Value> {
    let child = |index: usize| values[node.args[index] as usize].clone();
    let numbers = || -> Option<Vec<Rational>> {
        (0..node.args.len())
            .map(|index| match child(index)? {
                Value::Number(value) => Some(value),
                Value::Truth(_) => None,
            })
            .collect()
    };
    let truths = || -> Option<Vec<bool>> {
        (0..node.args.len())
            .map(|index| match child(index)? {
                Value::Truth(value) => Some(value),
                Value::Number(_) => None,
            })
            .collect()
    };
    let value = match node.kind {
        K::Variable(symbol) => symbols.get(symbol as usize).and_then(value_of),
        K::IntNumeral | K::RealNumeral => node.constant.as_ref().map(|value| {
            Value::Number(Rational::from((
                value.numerator().clone(),
                value.denominator().clone(),
            )))
        }),
        K::BoolLiteral(value) => Some(Value::Truth(value)),
        K::UnaryMinus => numbers().map(|v| Value::Number(-v[0].clone())),
        K::Sub => numbers().map(|v| match v.split_first() {
            Some((first, [])) => Value::Number(-first.clone()),
            Some((first, rest)) => {
                Value::Number(rest.iter().fold(first.clone(), |sum, value| sum - value))
            }
            None => Value::Number(Rational::new()),
        }),
        K::Add => numbers()
            .map(|v| Value::Number(v.iter().fold(Rational::new(), |sum, value| sum + value))),
        K::Mul => numbers().map(|v| {
            Value::Number(
                v.iter()
                    .fold(Rational::from(1), |product, value| product * value),
            )
        }),
        K::Div => numbers().and_then(|v| {
            let (first, rest) = v.split_first()?;
            let mut quotient = first.clone();
            for divisor in rest {
                if *divisor == 0 {
                    quotient = zero(id, K::Div, &quotient)?;
                } else {
                    quotient /= divisor;
                }
            }
            Some(Value::Number(quotient))
        }),
        K::IntDiv | K::IntMod => numbers().and_then(|v| {
            let numerator = v.first()?;
            let divisor = v.get(1)?;
            if *divisor == 0 {
                return zero(id, node.kind, numerator).map(Value::Number);
            }
            let (quotient, remainder) = euclidean(numerator, divisor)?;
            let value = if node.kind == K::IntDiv {
                quotient
            } else {
                remainder
            };
            Some(Value::Number(Rational::from(value)))
        }),
        K::IntAbs => numbers().map(|v| Value::Number(v[0].clone().abs())),
        K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual => numbers().map(|v| {
            Value::Truth(v.windows(2).all(|pair| match node.kind {
                K::LessThan => pair[0] < pair[1],
                K::LessEqual => pair[0] <= pair[1],
                K::GreaterThan => pair[0] > pair[1],
                _ => pair[0] >= pair[1],
            }))
        }),
        K::Equal => numbers()
            .map(|v| Value::Truth(v.windows(2).all(|pair| pair[0] == pair[1])))
            .or_else(|| {
                truths().map(|v| Value::Truth(v.windows(2).all(|pair| pair[0] == pair[1])))
            }),
        K::Distinct => numbers().map(|v| {
            Value::Truth(
                v.iter()
                    .enumerate()
                    .all(|(index, value)| !v[index + 1..].contains(value)),
            )
        }),
        K::Itte => match child(0) {
            Some(Value::Truth(true)) => child(1),
            Some(Value::Truth(false)) => child(2),
            _ => None,
        },
        K::Not => truths().map(|v| Value::Truth(!v[0])),
        // A known false conjunct or true disjunct decides the node even when another is unknown.
        K::And | K::Or => {
            let decisive = node.kind == K::Or;
            let operands: Vec<Option<bool>> = (0..node.args.len())
                .map(|index| match child(index) {
                    Some(Value::Truth(value)) => Some(value),
                    _ => None,
                })
                .collect();
            if operands.contains(&Some(decisive)) {
                Some(Value::Truth(decisive))
            } else if operands.iter().all(Option::is_some) {
                Some(Value::Truth(!decisive))
            } else {
                None
            }
        }
        K::Xor => truths().map(|v| Value::Truth(v.iter().fold(false, |acc, value| acc ^ value))),
        K::Implies => truths().and_then(|v| {
            let (last, rest) = v.split_last()?;
            Some(Value::Truth(
                rest.iter()
                    .rev()
                    .fold(*last, |acc, premise| !premise || acc),
            ))
        }),
        _ => None,
    };
    bounded_value(value, bits)
}

pub(super) fn within(value: &Rational, bits: usize) -> bool {
    let size = value.numer().significant_bits() + value.denom().significant_bits();
    usize::try_from(size).is_ok_and(|size| size <= bits)
}

pub(super) fn product_basics(x: &str, y: &str, t: &str, integer: bool) -> Vec<(String, Schema)> {
    let zero = if integer { "0" } else { "0.0" };
    let mut lemmas = vec![(
        format!("(= (= {t} {zero}) (or (= {x} {zero}) (= {y} {zero})))"),
        Schema::ProductZero,
    )];
    for (left_sign, right_sign, sign) in [
        (">", ">", ">"),
        ("<", "<", ">"),
        (">", "<", "<"),
        ("<", ">", "<"),
    ] {
        lemmas.push((
            format!(
                "(=> (and ({left_sign} {x} {zero}) ({right_sign} {y} {zero})) ({sign} {t} {zero}))"
            ),
            Schema::ProductSign {
                left_positive: left_sign == ">",
                right_positive: right_sign == ">",
            },
        ));
    }
    lemmas
}

fn plane(x: &str, y: &str, t: &str, a: &str, b: &str, product: &str, lower: bool) -> String {
    let expression = format!("(- (+ (* {b} {x}) (* {a} {y})) {product})");
    if lower {
        format!("(=> (or (and (>= {x} {a}) (>= {y} {b})) (and (<= {x} {a}) (<= {y} {b}))) (>= {t} {expression}))")
    } else {
        format!("(=> (or (and (>= {x} {a}) (<= {y} {b})) (and (<= {x} {a}) (>= {y} {b}))) (<= {t} {expression}))")
    }
}

pub(super) fn eager_products(
    nodes: &[RealNode],
    names: &[String],
    fresh: &[bool],
    control: &CheckControl,
) -> Option<Vec<(String, Claim)>> {
    let mut lemmas = Vec::new();
    let mut seen = HashSet::new();
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if node.kind != K::Mul || node.sort != RealSort::Real || !fresh[id] {
            continue;
        }
        let &[left, right] = &node.args[..] else {
            continue;
        };
        if !seen.insert(&names[id]) {
            continue;
        }
        let (x, y, t) = (&names[left as usize], &names[right as usize], &names[id]);
        let claim = |schema| Claim {
            node: id as u32,
            schema,
        };
        lemmas.extend(
            product_basics(x, y, t, false)
                .into_iter()
                .map(|(text, schema)| (text, claim(schema))),
        );
        for (a, b) in [(1, 0), (-1, 0), (0, 1), (0, -1)] {
            let (a, b) = (Rational::from(a), Rational::from(b));
            let (a_text, b_text) = (numeral(false, &a)?, numeral(false, &b)?);
            for lower in [true, false] {
                lemmas.push((
                    plane(x, y, t, &a_text, &b_text, "0.0", lower),
                    claim(Schema::ProductPlane {
                        lower,
                        a: a.clone(),
                        b: b.clone(),
                    }),
                ));
            }
        }
    }
    Some(lemmas)
}

pub(super) fn integer_planes(
    names: &[String],
    id: u32,
    args: [u32; 2],
    anchors: [&Rational; 2],
    bits: usize,
) -> Vec<(String, Claim)> {
    let rounded = |value: &Rational| {
        let floor = value.clone().floor();
        let ceil = value.clone().ceil();
        if floor == ceil {
            vec![floor]
        } else {
            vec![floor, ceil]
        }
    };
    let (left, right) = (rounded(anchors[0]), rounded(anchors[1]));
    let (x, y, t) = (
        &names[args[0] as usize],
        &names[args[1] as usize],
        &names[id as usize],
    );
    let mut lemmas = Vec::new();
    for a in &left {
        for b in &right {
            let product = Rational::from(a * b);
            if ![a, b, &product].iter().all(|value| within(value, bits)) {
                continue;
            }
            let (Some(a_text), Some(b_text), Some(product_text)) =
                (numeral(true, a), numeral(true, b), numeral(true, &product))
            else {
                continue;
            };
            for lower in [true, false] {
                lemmas.push((
                    plane(x, y, t, &a_text, &b_text, &product_text, lower),
                    Claim {
                        node: id,
                        schema: Schema::ProductPlane {
                            lower,
                            a: a.clone(),
                            b: b.clone(),
                        },
                    },
                ));
            }
        }
    }
    lemmas
}

/// The numeral of `value` on the lane; an Integer lane refuses a fraction.
fn numeral(integer: bool, value: &Rational) -> Option<String> {
    if integer {
        (*value.denom() == 1).then(|| super::super::script::integer(value.numer()))
    } else {
        Some(super::super::script::real(&RealRational::from_parts(
            value.numer().clone(),
            value.denom().clone(),
        )))
    }
}

/// Lemma assertions over the abstraction's names for every fresh binary product or division whose
/// abstract value differs from the value of its operands.
pub(super) fn lemmas(
    nodes: &[RealNode],
    names: &[String],
    fresh: &[bool],
    values: &[Option<Value>],
    integer: bool,
    zero_anchor_planes: bool,
) -> Vec<(String, Option<Claim>)> {
    let number = |id: u32| match &values[id as usize] {
        Some(Value::Number(value)) => Some(value.clone()),
        _ => None,
    };
    let mut lemmas = Vec::new();
    let mut zero_planes = Vec::new();
    for (id, node) in nodes.iter().enumerate() {
        let &[left, right] = &node.args[..] else {
            continue;
        };
        if !fresh[id] {
            continue;
        }
        let (Some(a), Some(b), Some(abstract_value)) =
            (number(left), number(right), number(id as u32))
        else {
            continue;
        };
        let claim = |schema| {
            (!integer).then_some(Claim {
                node: id as u32,
                schema,
            })
        };
        let (anchor_a, anchor_b) = (a.clone(), b.clone());
        let (x, y, t) = (&names[left as usize], &names[right as usize], &names[id]);
        match node.kind {
            K::Mul => {
                let product = Rational::from(&a * &b);
                if abstract_value == product {
                    continue;
                }
                // Keep the existing lemma prefix. A violated closed sign bound adds a cheap cut
                // without putting every zero-anchor plane into every linear query.
                if zero_anchor_planes && !integer && (anchor_a != 0 || anchor_b != 0) {
                    let same_sign =
                        (anchor_a >= 0 && anchor_b >= 0) || (anchor_a <= 0 && anchor_b <= 0);
                    let opposite_sign =
                        (anchor_a >= 0 && anchor_b <= 0) || (anchor_a <= 0 && anchor_b >= 0);
                    for (lower, violated) in [
                        (true, same_sign && abstract_value < 0),
                        (false, opposite_sign && abstract_value > 0),
                    ] {
                        if violated {
                            zero_planes.push((
                                plane(x, y, t, "0.0", "0.0", "0.0", lower),
                                claim(Schema::ProductPlane {
                                    lower,
                                    a: Rational::new(),
                                    b: Rational::new(),
                                }),
                            ));
                        }
                    }
                }
                let (Some(a), Some(b), Some(product)) = (
                    numeral(integer, &a),
                    numeral(integer, &b),
                    numeral(integer, &product),
                ) else {
                    continue;
                };
                lemmas.extend(
                    product_basics(x, y, t, integer)
                        .into_iter()
                        .map(|(text, schema)| (text, claim(schema))),
                );
                for lower in [true, false] {
                    lemmas.push((
                        plane(x, y, t, &a, &b, &product, lower),
                        claim(Schema::ProductPlane {
                            lower,
                            a: anchor_a.clone(),
                            b: anchor_b.clone(),
                        }),
                    ));
                }
            }
            K::IntDiv | K::IntMod | K::Div => {
                if b == 0 {
                    continue;
                }
                let exact = match node.kind {
                    K::Div => Some(Rational::from(&a / &b)),
                    kind => euclidean(&a, &b).map(|(quotient, remainder)| {
                        Rational::from(if kind == K::IntDiv {
                            quotient
                        } else {
                            remainder
                        })
                    }),
                };
                if exact.as_ref() == Some(&abstract_value) {
                    continue;
                }
                let Some(divisor) = numeral(integer, &b) else {
                    continue;
                };
                let head = match node.kind {
                    K::IntDiv => "div",
                    K::IntMod => "mod",
                    _ => "/",
                };
                // A function at a fixed nonzero divisor is a linear term.
                lemmas.push((
                    format!("(=> (= {y} {divisor}) (= {t} ({head} {x} {divisor})))"),
                    claim(Schema::FixedRealDivisor { divisor: anchor_b }),
                ));
            }
            _ => {}
        }
    }
    lemmas.extend(zero_planes);
    lemmas
}
