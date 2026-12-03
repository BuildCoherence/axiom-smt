use rug::{Integer, Rational};

use super::{Blast, Id, Kind, Op};
use crate::term::floating_point::{Format, Sort, REAL_NUMERATOR_BITS as NUMERATOR_BITS};

const DENOMINATOR_BITS: u32 = 16;
pub(super) const MAX_REAL_BITS: u32 = 4096;

impl Blast {
    fn real_parts(&self, value: Id) -> (Id, Id, u32) {
        let width = value.width.unwrap() / 2;
        if let Some(rational) = self.real_value(value) {
            let mask: Integer = (Integer::from(1) << width) - 1;
            return (
                self.decimal((rational.numer().clone() & mask).to_string(), width),
                self.decimal(rational.denom().to_string(), width),
                width,
            );
        }
        (
            self.ext(value, 2 * width - 1, width),
            self.ext(value, width - 1, 0),
            width,
        )
    }

    fn real_pack(&self, numerator: Id, denominator: Id) -> Id {
        debug_assert_eq!(numerator.width, denominator.width);
        // Rational metadata retains a distinct identity from literal FP bit patterns.
        self.intern(
            Kind::Apply(Op::Concat, vec![numerator, denominator]),
            Some(numerator.width.unwrap() + denominator.width.unwrap()),
        )
    }

    fn real_widen(&self, value: Id, width: u32) -> (Id, Id) {
        let (n, d, old) = self.real_parts(value);
        (
            self.op(Op::SignExtend(width - old), &[n]),
            self.resize(d, width),
        )
    }

    fn real_width(width: u32) -> Result<u32, String> {
        if width <= MAX_REAL_BITS {
            Ok(width)
        } else {
            Err("bounded rational expression is too wide".into())
        }
    }

    pub(crate) fn real_literal(&self, value: &Rational) -> Result<Id, String> {
        let width = Self::real_width(
            value
                .numer()
                .significant_bits()
                .max(value.denom().significant_bits())
                + 1,
        )?;
        let numerator = if value < &0 {
            value.numer().clone() + (Integer::from(1) << width)
        } else {
            value.numer().clone()
        };
        let id = self.real_pack(
            self.decimal(numerator.to_string(), width),
            self.decimal(value.denom().to_string(), width),
        );
        self.known_reals.borrow_mut().insert(id, value.clone());
        Ok(id)
    }

    pub(crate) fn real_value(&self, id: Id) -> Option<Rational> {
        self.known_reals.borrow().get(&id).cloned()
    }

    pub(super) fn real_variable(&self, ordinal: usize) -> Id {
        let raw = self.variable(ordinal, Sort::Bits(NUMERATOR_BITS + DENOMINATOR_BITS));
        let n = self.ext(raw, NUMERATOR_BITS + DENOMINATOR_BITS - 1, DENOMINATOR_BITS);
        let d = self.add(
            self.resize(self.ext(raw, DENOMINATOR_BITS - 1, 0), NUMERATOR_BITS),
            self.literal(1, NUMERATOR_BITS),
        );
        self.real_pack(n, d)
    }

    pub(crate) fn real_ite(&self, condition: Id, a: Id, b: Id) -> Id {
        let width = (a.width.unwrap().max(b.width.unwrap())) / 2;
        let (an, ad) = self.real_widen(a, width);
        let (bn, bd) = self.real_widen(b, width);
        self.real_pack(self.ite(condition, an, bn), self.ite(condition, ad, bd))
    }

    pub(crate) fn real_apply(&self, name: &str, args: &[Id]) -> Result<Id, String> {
        if let Some(values) = args
            .iter()
            .map(|id| self.real_value(*id))
            .collect::<Option<Vec<_>>>()
        {
            if let [a] = values.as_slice() {
                if name == "-" {
                    return self.real_literal(&-a.clone());
                }
            }
            if let [a, b] = values.as_slice() {
                let value = match name {
                    "+" => Some(a.clone() + b),
                    "-" => Some(a.clone() - b),
                    "*" => Some(a.clone() * b),
                    "/" if b != &0 => Some(a.clone() / b),
                    "/" => None,
                    _ => None,
                };
                if let Some(value) = value {
                    return self.real_literal(&value);
                }
            }
        }
        if args.len() == 1 && name == "-" {
            let (n, d, width) = self.real_parts(args[0]);
            let width = Self::real_width(width + 1)?;
            return Ok(self.real_pack(
                self.op(Op::Negate, &[self.op(Op::SignExtend(1), &[n])]),
                self.resize(d, width),
            ));
        }
        if args.len() != 2 {
            return Err("invalid rational operation arity".into());
        }
        let old = args.iter().map(|a| a.width.unwrap() / 2).max().unwrap();
        let width = Self::real_width(2 * old + 2)?;
        let (an, ad) = self.real_widen(args[0], width);
        let (bn, bd) = self.real_widen(args[1], width);
        let left = self.op(Op::Multiply, &[an, bd]);
        let right = self.op(Op::Multiply, &[bn, ad]);
        if matches!(name, "=" | "<" | "<=" | ">" | ">=") {
            return Ok(self.op(
                match name {
                    "=" => Op::Equal,
                    "<" => Op::Slt,
                    "<=" => Op::Sle,
                    ">" => Op::Sgt,
                    _ => Op::Sge,
                },
                &[left, right],
            ));
        }
        let d = self.op(Op::Multiply, &[ad, bd]);
        let (n, d) = match name {
            "+" => (self.add(left, right), d),
            "-" => (self.sub(left, right), d),
            "*" => (self.op(Op::Multiply, &[an, bn]), d),
            "/" => {
                self.requirements.borrow_mut().push(self.nonzero(bn));
                let negative = self.bit(bn, width - 1);
                let n = self.op(Op::Multiply, &[an, bd]);
                let d = self.op(Op::Multiply, &[ad, bn]);
                (
                    self.ite(negative, self.op(Op::Negate, &[n]), n),
                    self.ite(negative, self.op(Op::Negate, &[d]), d),
                )
            }
            _ => return Err("unsupported rational operation".into()),
        };
        Ok(self.real_pack(n, d))
    }

    pub(crate) fn fp_to_real(&self, format: Format, value: Id) -> Result<Id, String> {
        let literal = self.nodes.borrow()[value.index].clone();
        if let Kind::Literal(digits, _) = literal {
            let bits: u128 = digits.parse().map_err(|_| "invalid FP literal")?;
            let exponent = (bits >> (format.precision - 1)) & ((1u128 << format.exponent) - 1);
            if exponent == (1u128 << format.exponent) - 1 {
                return Err("underspecified exceptional fp.to_real".into());
            }
            let fraction = bits & ((1u128 << (format.precision - 1)) - 1);
            let significand = fraction
                | if exponent == 0 {
                    0
                } else {
                    1u128 << (format.precision - 1)
                };
            let power = (if exponent == 0 { 1 } else { exponent as i32 })
                - format.bias()
                - format.precision as i32
                + 1;
            let mut rational = Rational::from(significand);
            if power >= 0 {
                rational *= Integer::from(1) << power as u32;
            } else {
                rational /= Integer::from(1) << (-power) as u32;
            }
            if bits >> (format.width() - 1) != 0 {
                rational = -rational;
            }
            return self.real_literal(&rational);
        }
        let width = Self::real_width(format.bias() as u32 + format.precision + 2)?;
        let exponent = self.ext(value, format.width() - 2, format.precision - 1);
        let normal = self.nonzero(exponent);
        let sig = self.cat(
            self.as_bit(normal),
            self.ext(value, format.precision - 2, 0),
        );
        self.requirements.borrow_mut().push(self.not(self.or(
            self.classify(format, value, "fp.isNaN"),
            self.classify(format, value, "fp.isInfinite"),
        )));
        let ew = Self::exp_width(format);
        let power = self.sub(
            self.ite(normal, self.resize(exponent, ew), self.literal(1, ew)),
            self.literal((format.bias() as u32 + format.precision - 1) as u128, ew),
        );
        let negative_power = self.bit(power, ew - 1);
        let nshift = self.ite(negative_power, self.literal(0, ew), power);
        let dshift = self.ite(
            negative_power,
            self.op(Op::Negate, &[power]),
            self.literal(0, ew),
        );
        let n = self.op(
            Op::Shl,
            &[self.resize(sig, width), self.resize(nshift, width)],
        );
        let d = self.op(
            Op::Shl,
            &[self.literal(1, width), self.resize(dshift, width)],
        );
        let sign = self.bit(value, format.width() - 1);
        Ok(self.real_pack(self.ite(sign, self.op(Op::Negate, &[n]), n), d))
    }

    pub(super) fn real_normalize(&self, mut value: Id) -> (Id, Id) {
        let width = value.width.unwrap();
        let mut exponent = self.literal((width - 1) as u128, 18);
        let mut shift = width.next_power_of_two() / 2;
        while shift != 0 {
            if shift < width {
                let empty = self.not(self.nonzero(self.ext(value, width - 1, width - shift)));
                value = self.ite(
                    empty,
                    self.op(Op::Shl, &[value, self.literal(shift as u128, width)]),
                    value,
                );
                exponent = self.ite(
                    empty,
                    self.sub(exponent, self.literal(shift as u128, 18)),
                    exponent,
                );
            }
            shift /= 2;
        }
        (value, exponent)
    }

    pub(crate) fn real_to_fp(&self, format: Format, rm: Id, value: Id) -> Id {
        let (n, d, width) = self.real_parts(value);
        let sign = self.bit(n, width - 1);
        let magnitude = self.ite(sign, self.op(Op::Negate, &[n]), n);
        let (n, ne) = self.real_normalize(magnitude);
        let (d, de) = self.real_normalize(d);
        let wide = width + format.precision + 3;
        let numerator = self.cat(n, self.literal(0, format.precision + 3));
        let denominator = self.resize(d, wide);
        let quotient = self.op(Op::Udiv, &[numerator, denominator]);
        let remainder = self.nonzero(self.op(Op::Urem, &[numerator, denominator]));
        let sig = self.op(
            Op::OrBits,
            &[
                self.resize(quotient, format.precision + 4),
                self.resize(self.as_bit(remainder), format.precision + 4),
            ],
        );
        let sig = self.jam(sig, self.literal(1, 18));
        let result = self.round(format, rm, sign, self.sub(ne, de), sig);
        self.ite(
            self.nonzero(magnitude),
            result,
            self.special(format, "+zero"),
        )
    }
}
