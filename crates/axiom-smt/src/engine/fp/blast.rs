#[cfg(test)]
mod array_tests;
mod constant;
#[cfg(test)]
mod constant_tests;
mod real;

use std::cell::RefCell;
use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::query::{Logic, SessionConfig};
use crate::session::Session;
use crate::term::{BitVectorOperator as Op, Term};

use crate::term::floating_point::{Format, Sort};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Id {
    index: usize,
    width: Option<u32>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Kind {
    Boolean(bool),
    Literal(String, u32),
    Variable(usize, Option<u32>),
    ArrayVariable(usize, u32, u32),
    Select(Id, Id),
    Store(Id, Id, Id),
    Apply(Op, Vec<Id>),
}

#[derive(Default)]
pub(crate) struct Blast {
    nodes: RefCell<Vec<Kind>>,
    cache: RefCell<HashMap<Kind, Id>>,
    pub(super) requirements: RefCell<Vec<Id>>,
    known_reals: RefCell<HashMap<Id, rug::Rational>>,
    #[cfg(test)]
    pub(super) skip_constant_folding: std::cell::Cell<bool>,
}

struct Unpacked {
    sign: Id,
    exp: Id,
    sig: Id,
    zero: Id,
    inf: Id,
    nan: Id,
}

impl Blast {
    fn intern(&self, kind: Kind, width: Option<u32>) -> Id {
        if let Some(&id) = self.cache.borrow().get(&kind) {
            return id;
        }
        let id = Id {
            index: self.nodes.borrow().len(),
            width,
        };
        self.nodes.borrow_mut().push(kind.clone());
        self.cache.borrow_mut().insert(kind, id);
        id
    }

    pub(crate) fn boolean(&self, value: bool) -> Id {
        self.intern(Kind::Boolean(value), None)
    }

    pub(crate) fn literal(&self, value: u128, width: u32) -> Id {
        self.decimal(value.to_string(), width)
    }

    pub(crate) fn decimal(&self, value: String, width: u32) -> Id {
        self.intern(Kind::Literal(value, width), Some(width))
    }

    pub(super) fn is_literal(&self, id: Id) -> bool {
        matches!(self.nodes.borrow()[id.index], Kind::Literal(..))
    }

    pub(crate) fn variable(&self, ordinal: usize, sort: Sort) -> Id {
        if sort == Sort::Real {
            return self.real_variable(ordinal);
        }
        if let Some((index, element)) = sort.array_parts() {
            return self.intern(
                Kind::ArrayVariable(ordinal, index, element.packed_width().unwrap()),
                None,
            );
        }
        self.intern(Kind::Variable(ordinal, sort.width()), sort.width())
    }

    pub(crate) fn pack_element(&self, sort: Sort, value: Id) -> Id {
        match sort {
            Sort::Bool => self.as_bit(value),
            Sort::Float(f) => self.ite(
                self.classify(f, value, "fp.isNaN"),
                self.special(f, "NaN"),
                value,
            ),
            Sort::Bits(_) => value,
            _ => unreachable!("scalar FP array element"),
        }
    }

    pub(crate) fn unpack_element(&self, sort: Sort, value: Id) -> Id {
        if sort == Sort::Bool {
            self.eq(value, self.literal(1, 1))
        } else {
            value
        }
    }

    pub(crate) fn select(
        &self,
        mut array: Id,
        index: Id,
        element_width: u32,
        control: &CheckControl,
    ) -> Result<Id, String> {
        // Bound a single read's store-chain work; a residual select preserves the rest.
        let mut remaining = 1024;
        while remaining > 0 {
            remaining -= 1;
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let next = {
                let nodes = self.nodes.borrow();
                let Kind::Store(previous, stored_index, value) = nodes[array.index] else {
                    break;
                };
                if stored_index == index {
                    return Ok(value);
                }
                match (&nodes[index.index], &nodes[stored_index.index]) {
                    (Kind::Literal(a, aw), Kind::Literal(b, bw)) if aw == bw && *aw <= 128 => {
                        match (a.parse::<u128>(), b.parse::<u128>()) {
                            (Ok(a), Ok(b)) if a == b => return Ok(value),
                            (Ok(_), Ok(_)) => Some(previous),
                            _ => None,
                        }
                    }
                    _ => Self::distinct_indices(
                        &nodes,
                        index,
                        stored_index,
                        &mut remaining,
                        control,
                    )?
                    .then_some(previous),
                }
            };
            let Some(previous) = next else { break };
            array = previous;
        }
        Ok(self.intern(Kind::Select(array, index), Some(element_width)))
    }

    fn distinct_indices(
        nodes: &[Kind],
        a: Id,
        b: Id,
        remaining: &mut usize,
        control: &CheckControl,
    ) -> Result<bool, String> {
        let literal = |id: Id| match &nodes[id.index] {
            Kind::Literal(value, width) if (1..=128).contains(width) => {
                value.parse::<u128>().ok().map(|value| (*width, value))
            }
            _ => None,
        };
        let (target, other) = if let Some(value) = literal(a) {
            (value, b)
        } else if let Some(value) = literal(b) {
            (value, a)
        } else {
            return Ok(false);
        };
        let mut stack = [other; 64];
        let mut length = 1;
        while length != 0 {
            if *remaining == 0 {
                return Ok(false);
            }
            *remaining -= 1;
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            length -= 1;
            let id = stack[length];
            if let Some((width, value)) = literal(id) {
                if width != target.0 || value == target.1 {
                    return Ok(false);
                }
            } else if let Kind::Apply(Op::Ite, args) = &nodes[id.index] {
                if args.len() != 3 || length + 2 > stack.len() {
                    return Ok(false);
                }
                stack[length] = args[1];
                stack[length + 1] = args[2];
                length += 2;
            } else {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn store(&self, array: Id, index: Id, value: Id) -> Id {
        self.intern(Kind::Store(array, index, value), None)
    }

    pub(crate) fn op(&self, op: Op, args: &[Id]) -> Id {
        #[cfg(test)]
        let fold = !self.skip_constant_folding.get();
        #[cfg(not(test))]
        let fold = true;
        if fold {
            if let Some(value) = self.fold_constant(op, args) {
                return value;
            }
        }
        if matches!(op, Op::And | Op::Or) {
            if args.is_empty() {
                return self.boolean(op == Op::And);
            }
            if args.len() == 1 {
                return args[0];
            }
        }
        let width = match op {
            Op::Not
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Implies
            | Op::Equal
            | Op::Distinct
            | Op::Ult
            | Op::Ule
            | Op::Ugt
            | Op::Uge
            | Op::Slt
            | Op::Sle
            | Op::Sgt
            | Op::Sge => None,
            Op::Ite => args[1].width,
            Op::Concat => Some(args.iter().map(|a| a.width.unwrap()).sum()),
            Op::Extract(h, l) => Some(h - l + 1),
            Op::ZeroExtend(n) | Op::SignExtend(n) => Some(args[0].width.unwrap() + n),
            Op::Repeat(n) => Some(args[0].width.unwrap() * n),
            Op::Comp => Some(1),
            _ => args[0].width,
        };
        self.intern(Kind::Apply(op, args.to_vec()), width)
    }

    fn eq(&self, a: Id, b: Id) -> Id {
        self.op(Op::Equal, &[a, b])
    }
    fn not(&self, a: Id) -> Id {
        self.op(Op::Not, &[a])
    }
    fn and(&self, a: Id, b: Id) -> Id {
        self.op(Op::And, &[a, b])
    }
    fn or(&self, a: Id, b: Id) -> Id {
        self.op(Op::Or, &[a, b])
    }
    fn ite(&self, c: Id, a: Id, b: Id) -> Id {
        self.op(Op::Ite, &[c, a, b])
    }
    fn ext(&self, a: Id, high: u32, low: u32) -> Id {
        self.op(Op::Extract(high, low), &[a])
    }
    fn cat(&self, a: Id, b: Id) -> Id {
        self.op(Op::Concat, &[a, b])
    }
    fn add(&self, a: Id, b: Id) -> Id {
        self.op(Op::Add, &[a, b])
    }
    fn sub(&self, a: Id, b: Id) -> Id {
        self.op(Op::Subtract, &[a, b])
    }
    fn bit(&self, a: Id, n: u32) -> Id {
        self.eq(self.ext(a, n, n), self.literal(1, 1))
    }
    fn nonzero(&self, a: Id) -> Id {
        self.not(self.eq(a, self.literal(0, a.width.unwrap())))
    }
    fn as_bit(&self, a: Id) -> Id {
        self.ite(a, self.literal(1, 1), self.literal(0, 1))
    }
    fn resize(&self, a: Id, width: u32) -> Id {
        match width.cmp(&a.width.unwrap()) {
            std::cmp::Ordering::Less => self.ext(a, width - 1, 0),
            std::cmp::Ordering::Equal => a,
            std::cmp::Ordering::Greater => self.op(Op::ZeroExtend(width - a.width.unwrap()), &[a]),
        }
    }

    fn exp_width(_f: Format) -> u32 {
        18
    }

    fn arithmetic_exp_width(f: Format) -> u32 {
        // Bounds include raw exceptional exponents, normalization and rounding carries.
        match (f.exponent, f.precision) {
            (8, 24) => 10,
            (11, 53) => 13,
            _ => Self::exp_width(f),
        }
    }
    fn signed(&self, n: i32, width: u32) -> Id {
        self.literal((n as i128 as u128) & ((1u128 << width) - 1), width)
    }

    pub(crate) fn special(&self, f: Format, name: &str) -> Id {
        let exp = ((1u128 << f.exponent) - 1) << (f.precision - 1);
        let sign = 1u128 << (f.width() - 1);
        let bits = match name {
            "+zero" => 0,
            "-zero" => sign,
            "+oo" => exp,
            "-oo" => sign | exp,
            "NaN" => exp | (1u128 << (f.precision - 2)),
            _ => unreachable!("validated special value"),
        };
        self.literal(bits, f.width())
    }

    pub(crate) fn classify(&self, f: Format, a: Id, name: &str) -> Id {
        let exponent = self.ext(a, f.width() - 2, f.precision - 1);
        let fraction = self.ext(a, f.precision - 2, 0);
        let exp_zero = self.eq(exponent, self.literal(0, f.exponent));
        let exp_max = self.eq(exponent, self.literal((1 << f.exponent) - 1, f.exponent));
        let frac_zero = self.eq(fraction, self.literal(0, f.precision - 1));
        let nan = self.and(exp_max, self.not(frac_zero));
        match name {
            "fp.isNaN" => nan,
            "fp.isInfinite" => self.and(exp_max, frac_zero),
            "fp.isZero" => self.and(exp_zero, frac_zero),
            "fp.isNormal" => self.and(self.not(exp_zero), self.not(exp_max)),
            "fp.isSubnormal" => self.and(exp_zero, self.not(frac_zero)),
            "fp.isNegative" => self.and(self.not(nan), self.bit(a, f.width() - 1)),
            "fp.isPositive" => self.and(self.not(nan), self.not(self.bit(a, f.width() - 1))),
            _ => unreachable!("validated classification"),
        }
    }

    pub(crate) fn equal(&self, f: Format, a: Id, b: Id, ieee: bool) -> Id {
        let an = self.classify(f, a, "fp.isNaN");
        let bn = self.classify(f, b, "fp.isNaN");
        if ieee {
            let zeros = self.and(
                self.classify(f, a, "fp.isZero"),
                self.classify(f, b, "fp.isZero"),
            );
            self.and(self.not(self.or(an, bn)), self.or(self.eq(a, b), zeros))
        } else {
            self.or(self.and(an, bn), self.eq(a, b))
        }
    }

    pub(crate) fn less(&self, f: Format, a: Id, b: Id) -> Id {
        let negative_a = self.bit(a, f.width() - 1);
        let negative_b = self.bit(b, f.width() - 1);
        let same_sign = self.eq(negative_a, negative_b);
        let ordered = self.ite(
            same_sign,
            self.ite(
                negative_a,
                self.op(Op::Ugt, &[a, b]),
                self.op(Op::Ult, &[a, b]),
            ),
            negative_a,
        );
        let neither_nan = self.not(self.or(
            self.classify(f, a, "fp.isNaN"),
            self.classify(f, b, "fp.isNaN"),
        ));
        self.and(
            neither_nan,
            self.and(self.not(self.equal(f, a, b, true)), ordered),
        )
    }

    fn unpack(&self, f: Format, a: Id) -> Unpacked {
        self.unpack_with_width(f, a, Self::exp_width(f))
    }

    fn unpack_with_width(&self, f: Format, a: Id, ew: u32) -> Unpacked {
        let raw_exp = self.ext(a, f.width() - 2, f.precision - 1);
        let normal = self.nonzero(raw_exp);
        let exp = self.sub(
            self.ite(normal, self.resize(raw_exp, ew), self.literal(1, ew)),
            self.signed(f.bias(), ew),
        );
        let sig = self.cat(self.as_bit(normal), self.ext(a, f.precision - 2, 0));
        let (normalized, position) = self.real_normalize(sig);
        let amount = self.sub(
            self.literal((f.precision - 1) as u128, position.width.unwrap()),
            position,
        );
        let exp = self.ite(
            self.nonzero(sig),
            self.sub(exp, self.resize(amount, ew)),
            exp,
        );
        let sig = normalized;
        Unpacked {
            sign: self.bit(a, f.width() - 1),
            exp,
            sig,
            zero: self.classify(f, a, "fp.isZero"),
            inf: self.classify(f, a, "fp.isInfinite"),
            nan: self.classify(f, a, "fp.isNaN"),
        }
    }

    fn jam(&self, a: Id, amount: Id) -> Id {
        let width = a.width.unwrap();
        let too_far = self.op(
            Op::Uge,
            &[amount, self.literal(width as u128, amount.width.unwrap())],
        );
        let amount = self.resize(amount, width);
        let shifted = self.op(Op::Lshr, &[a, amount]);
        let restored = self.op(Op::Shl, &[shifted, amount]);
        let lost = self.not(self.eq(a, restored));
        let sticky = self.resize(self.as_bit(lost), width);
        self.ite(
            too_far,
            self.resize(self.as_bit(self.nonzero(a)), width),
            self.op(Op::OrBits, &[shifted, sticky]),
        )
    }

    fn pack(&self, f: Format, sign: Id, exponent: Id, fraction: Id) -> Id {
        self.cat(
            self.as_bit(sign),
            self.cat(
                self.resize(exponent, f.exponent),
                self.resize(fraction, f.precision - 1),
            ),
        )
    }

    fn infinity(&self, f: Format, sign: Id) -> Id {
        self.ite(sign, self.special(f, "-oo"), self.special(f, "+oo"))
    }

    fn round_increment(&self, rm: Id, sign: Id, sig: Id) -> Id {
        let discarded = self.nonzero(self.ext(sig, 2, 0));
        let guard = self.bit(sig, 2);
        let below = self.nonzero(self.ext(sig, 1, 0));
        let odd = self.bit(sig, 3);
        let nearest_even = self.and(guard, self.or(below, odd));
        let toward_sign = self.or(
            self.and(self.eq(rm, self.literal(2, 3)), self.not(sign)),
            self.and(self.eq(rm, self.literal(3, 3)), sign),
        );
        self.or(
            self.and(self.eq(rm, self.literal(0, 3)), nearest_even),
            self.or(
                self.and(self.eq(rm, self.literal(1, 3)), guard),
                self.and(toward_sign, discarded),
            ),
        )
    }

    fn round(&self, f: Format, rm: Id, sign: Id, mut exp: Id, mut sig: Id) -> Id {
        let ew = exp.width.unwrap();
        let width = f.precision + 4;
        debug_assert_eq!(sig.width, Some(width));
        let carry = self.bit(sig, width - 1);
        sig = self.ite(carry, self.jam(sig, self.literal(1, ew)), sig);
        exp = self.ite(carry, self.add(exp, self.literal(1, ew)), exp);
        (sig, exp) = self.normalize_rounded_sig(ew, width, exp, sig);
        let tiny = self.op(Op::Slt, &[exp, self.signed(1 - f.bias(), ew)]);
        let underflow = self.sub(self.signed(1 - f.bias(), ew), exp);
        sig = self.ite(tiny, self.jam(sig, underflow), sig);
        exp = self.ite(tiny, self.signed(1 - f.bias(), ew), exp);
        let increment = self.round_increment(rm, sign, sig);
        let mantissa = self.add(
            self.ext(sig, width - 1, 3),
            self.resize(self.as_bit(increment), f.precision + 1),
        );
        let rounded_carry = self.bit(mantissa, f.precision);
        exp = self.ite(rounded_carry, self.add(exp, self.literal(1, ew)), exp);
        let mantissa = self.ite(
            rounded_carry,
            self.op(Op::Lshr, &[mantissa, self.literal(1, f.precision + 1)]),
            mantissa,
        );
        let normal = self.bit(mantissa, f.precision - 1);
        let biased = self.ite(
            normal,
            self.add(exp, self.signed(f.bias(), ew)),
            self.literal(0, ew),
        );
        let finite = self.pack(f, sign, biased, mantissa);
        let overflow = self.and(
            self.nonzero(mantissa),
            self.op(Op::Sgt, &[exp, self.signed(f.bias(), ew)]),
        );
        let nearest = self.op(Op::Ule, &[rm, self.literal(1, 3)]);
        let to_inf = self.or(
            nearest,
            self.or(
                self.and(self.eq(rm, self.literal(2, 3)), self.not(sign)),
                self.and(self.eq(rm, self.literal(3, 3)), sign),
            ),
        );
        let max_exp = self.literal((1 << f.exponent) - 2, ew);
        let max_frac = self.op(Op::NotBits, &[self.literal(0, f.precision - 1)]);
        let max_finite = self.pack(f, sign, max_exp, max_frac);
        self.ite(
            overflow,
            self.ite(to_inf, self.infinity(f, sign), max_finite),
            finite,
        )
    }

    /// Staged post-carry normalization: carry handling has cleared the top bit,
    /// so the low `width - 1` word is normalized and zero-extended back to `width`.
    /// The exponent drops by the returned amount only for a nonzero post-carry word.
    fn normalize_rounded_sig(&self, ew: u32, width: u32, exp: Id, post_carry: Id) -> (Id, Id) {
        let (normalized, position) = self.real_normalize(self.ext(post_carry, width - 2, 0));
        let amount = self.sub(self.literal((width - 2) as u128, 18), position);
        let sig = self.resize(normalized, width);
        let exp = self.ite(
            self.nonzero(post_carry),
            self.sub(exp, self.resize(amount, ew)),
            exp,
        );
        (sig, exp)
    }

    pub(crate) fn sqrt(&self, f: Format, rm: Id, a: Id) -> Id {
        let x = self.unpack(f, a);
        let ew = Self::exp_width(f);
        let p = f.precision;
        let width = p + 4;
        let radicand_width = 2 * (p + 3);
        let padded = self.resize(self.cat(x.sig, self.literal(0, p + 5)), radicand_width);
        let radicand = self.ite(
            self.bit(x.exp, 0),
            self.op(Op::Shl, &[padded, self.literal(1, radicand_width)]),
            padded,
        );
        let mut root = self.literal(0, width);
        let mut remainder = self.literal(0, width + 1);
        for pair in (0..p + 3).rev() {
            remainder = self.op(
                Op::OrBits,
                &[
                    self.op(Op::Shl, &[remainder, self.literal(2, width + 1)]),
                    self.resize(self.ext(radicand, 2 * pair + 1, 2 * pair), width + 1),
                ],
            );
            let trial = self.op(
                Op::OrBits,
                &[
                    self.op(
                        Op::Shl,
                        &[self.resize(root, width + 1), self.literal(2, width + 1)],
                    ),
                    self.literal(1, width + 1),
                ],
            );
            let take = self.op(Op::Uge, &[remainder, trial]);
            remainder = self.ite(take, self.sub(remainder, trial), remainder);
            root = self.op(
                Op::OrBits,
                &[
                    self.op(Op::Shl, &[root, self.literal(1, width)]),
                    self.resize(self.as_bit(take), width),
                ],
            );
        }
        let sig = self.op(
            Op::OrBits,
            &[
                root,
                self.resize(self.as_bit(self.nonzero(remainder)), width),
            ],
        );
        let exponent = self.op(Op::Ashr, &[x.exp, self.literal(1, ew)]);
        let ordinary = self.round(f, rm, self.boolean(false), exponent, sig);
        let invalid = self.or(x.nan, self.and(x.sign, self.not(x.zero)));
        self.ite(
            invalid,
            self.special(f, "NaN"),
            self.ite(self.or(x.zero, x.inf), a, ordinary),
        )
    }

    pub(crate) fn round_integral(&self, f: Format, rm: Id, a: Id) -> Id {
        let x = self.unpack(f, a);
        let ew = Self::exp_width(f);
        let width = f.precision + 4;
        let integral_exp = self.signed(f.precision as i32 - 1, ew);
        let amount = self.sub(integral_exp, x.exp);
        let sig = self.jam(
            self.cat(self.literal(0, 1), self.cat(x.sig, self.literal(0, 3))),
            amount,
        );
        let increment = self.round_increment(rm, x.sign, sig);
        let magnitude = self.add(
            self.ext(sig, width - 1, 3),
            self.resize(self.as_bit(increment), f.precision + 1),
        );
        let unsigned = self.convert_bits(f, self.literal(0, 3), magnitude, false);
        let signed = self.op(
            Op::XorBits,
            &[
                unsigned,
                self.ite(
                    x.sign,
                    self.literal(1 << (f.width() - 1), f.width()),
                    self.literal(0, f.width()),
                ),
            ],
        );
        let unchanged = self.or(
            self.or(x.nan, x.inf),
            self.or(x.zero, self.op(Op::Sge, &[x.exp, integral_exp])),
        );
        self.ite(unchanged, a, signed)
    }

    pub(crate) fn fma(&self, f: Format, rm: Id, a: Id, b: Id, c: Id) -> Id {
        let (a, b) = if a.index > b.index { (b, a) } else { (a, b) };
        let x = self.unpack(f, a);
        let y = self.unpack(f, b);
        let z = self.unpack(f, c);
        let p = f.precision;
        let ew = Self::exp_width(f);
        let width = 2 * p + 4;
        let product_sign = self.op(Op::Xor, &[x.sign, y.sign]);
        let product_zero = self.or(x.zero, y.zero);
        let product = self.op(
            Op::Multiply,
            &[self.resize(x.sig, 2 * p), self.resize(y.sig, 2 * p)],
        );
        let high = self.bit(product, 2 * p - 1);
        let product = self.cat(self.literal(0, 1), self.cat(product, self.literal(0, 3)));
        let product = self.ite(
            high,
            product,
            self.op(Op::Shl, &[product, self.literal(1, width)]),
        );
        let product_exp = self.add(self.add(x.exp, y.exp), self.resize(self.as_bit(high), ew));
        let addend = self.cat(self.literal(0, 1), self.cat(z.sig, self.literal(0, p + 3)));
        let product_bigger = self.or(
            z.zero,
            self.and(
                self.not(product_zero),
                self.or(
                    self.op(Op::Sgt, &[product_exp, z.exp]),
                    self.and(
                        self.eq(product_exp, z.exp),
                        self.op(Op::Uge, &[product, addend]),
                    ),
                ),
            ),
        );
        let mut exp = self.ite(product_bigger, product_exp, z.exp);
        let lower_exp = self.ite(product_bigger, z.exp, product_exp);
        let large = self.ite(product_bigger, product, addend);
        let small = self.ite(product_bigger, addend, product);
        let small = self.jam(small, self.sub(exp, lower_exp));
        let opposite = self.op(Op::Xor, &[product_sign, z.sign]);
        let mut sig = self.ite(opposite, self.sub(large, small), self.add(large, small));
        let zero_sign = self.ite(
            self.and(
                self.and(product_zero, z.zero),
                self.eq(product_sign, z.sign),
            ),
            product_sign,
            self.eq(rm, self.literal(3, 3)),
        );
        let sign = self.ite(
            self.nonzero(sig),
            self.ite(product_bigger, product_sign, z.sign),
            zero_sign,
        );
        let carry = self.bit(sig, width - 1);
        sig = self.ite(carry, self.jam(sig, self.literal(1, ew)), sig);
        exp = self.ite(carry, self.add(exp, self.literal(1, ew)), exp);
        // Cancellation can expose every product bit before the final precision reduction.
        for _ in 0..2 * p + 2 {
            let shift = self.and(self.not(self.bit(sig, width - 2)), self.nonzero(sig));
            sig = self.ite(shift, self.op(Op::Shl, &[sig, self.literal(1, width)]), sig);
            exp = self.ite(shift, self.sub(exp, self.literal(1, ew)), exp);
        }
        let sig = self.resize(self.jam(sig, self.literal(p as u128, ew)), p + 4);
        let ordinary = self.round(f, rm, sign, exp, sig);
        let product_inf = self.or(x.inf, y.inf);
        let invalid = self.or(
            self.or(self.and(x.inf, y.zero), self.and(y.inf, x.zero)),
            self.and(self.and(product_inf, z.inf), opposite),
        );
        let nan = self.or(self.or(self.or(x.nan, y.nan), z.nan), invalid);
        let exceptional = self.ite(product_inf, self.infinity(f, product_sign), c);
        self.ite(
            nan,
            self.special(f, "NaN"),
            self.ite(self.or(product_inf, z.inf), exceptional, ordinary),
        )
    }

    pub(crate) fn arithmetic(&self, f: Format, name: &str, rm: Id, a: Id, b: Id) -> Id {
        let (a, b) = if matches!(name, "fp.add" | "fp.mul") && a.index > b.index {
            (b, a)
        } else {
            (a, b)
        };
        let b = if name == "fp.sub" {
            self.op(
                Op::XorBits,
                &[b, self.literal(1 << (f.width() - 1), f.width())],
            )
        } else {
            b
        };
        let ew = if name == "fp.div" {
            Self::exp_width(f)
        } else {
            Self::arithmetic_exp_width(f)
        };
        let x = self.unpack_with_width(f, a, ew);
        let y = self.unpack_with_width(f, b, ew);
        let p = f.precision;
        let width = p + 4;
        let sign_xor = self.op(Op::Xor, &[x.sign, y.sign]);
        let (sign, exp, sig, invalid, special) = match name {
            "fp.add" | "fp.sub" => {
                let x_bigger = self.op(
                    Op::Uge,
                    &[self.ext(a, f.width() - 2, 0), self.ext(b, f.width() - 2, 0)],
                );
                let large = self.ite(
                    x_bigger,
                    self.resize(x.sig, width),
                    self.resize(y.sig, width),
                );
                let small = self.ite(
                    x_bigger,
                    self.resize(y.sig, width),
                    self.resize(x.sig, width),
                );
                let exp = self.ite(x_bigger, x.exp, y.exp);
                let lower_exp = self.ite(x_bigger, y.exp, x.exp);
                let large = self.op(Op::Shl, &[large, self.literal(3, width)]);
                let small = self.jam(
                    self.op(Op::Shl, &[small, self.literal(3, width)]),
                    self.sub(exp, lower_exp),
                );
                let sig = self.ite(sign_xor, self.sub(large, small), self.add(large, small));
                let both_zero_sign = self.ite(
                    self.eq(x.sign, y.sign),
                    x.sign,
                    self.eq(rm, self.literal(3, 3)),
                );
                let sign = self.ite(
                    self.nonzero(sig),
                    self.ite(x_bigger, x.sign, y.sign),
                    both_zero_sign,
                );
                let invalid = self.and(self.and(x.inf, y.inf), sign_xor);
                let special = self.ite(x.inf, self.infinity(f, x.sign), self.infinity(f, y.sign));
                (sign, exp, sig, invalid, special)
            }
            "fp.mul" => {
                let product = self.op(
                    Op::Multiply,
                    &[self.resize(x.sig, 2 * p), self.resize(y.sig, 2 * p)],
                );
                let aligned = if p >= 4 {
                    self.jam(product, self.literal((p - 4) as u128, ew))
                } else {
                    self.op(
                        Op::Shl,
                        &[
                            self.resize(product, width),
                            self.literal((4 - p) as u128, width),
                        ],
                    )
                };
                let sig = self.resize(aligned, width);
                let invalid = self.or(self.and(x.inf, y.zero), self.and(y.inf, x.zero));
                (
                    sign_xor,
                    self.add(x.exp, y.exp),
                    sig,
                    invalid,
                    self.infinity(f, sign_xor),
                )
            }
            "fp.div" => {
                let numerator = self.cat(x.sig, self.literal(0, p + 3));
                let denominator = self.resize(y.sig, 2 * p + 3);
                let quotient = self.op(Op::Udiv, &[numerator, denominator]);
                let remainder = self.nonzero(self.op(Op::Urem, &[numerator, denominator]));
                let sig = self.op(
                    Op::OrBits,
                    &[
                        self.resize(quotient, width),
                        self.resize(self.as_bit(remainder), width),
                    ],
                );
                let invalid = self.or(self.and(x.zero, y.zero), self.and(x.inf, y.inf));
                let special = self.ite(
                    self.or(x.inf, y.zero),
                    self.infinity(f, sign_xor),
                    self.pack(
                        f,
                        sign_xor,
                        self.literal(0, f.exponent),
                        self.literal(0, p - 1),
                    ),
                );
                (sign_xor, self.sub(x.exp, y.exp), sig, invalid, special)
            }
            _ => unreachable!("admitted arithmetic operation"),
        };
        let sig = if name == "fp.div" {
            self.jam(sig, self.literal(1, ew))
        } else {
            sig
        };
        let ordinary = self.round(f, rm, sign, exp, sig);
        let any_inf = self.or(x.inf, y.inf);
        let special_case = if name == "fp.div" {
            self.or(any_inf, y.zero)
        } else {
            any_inf
        };
        let nan = self.or(self.or(x.nan, y.nan), invalid);
        self.ite(
            nan,
            self.special(f, "NaN"),
            self.ite(special_case, special, ordinary),
        )
    }

    pub(crate) fn convert(&self, from: Format, to: Format, rm: Id, a: Id) -> Id {
        let x = self.unpack(from, a);
        let ew = Self::exp_width(to);
        let old_ew = Self::exp_width(from);
        let exp = if ew >= old_ew {
            self.op(Op::SignExtend(ew - old_ew), &[x.exp])
        } else {
            self.resize(x.exp, ew)
        };
        let padded = self.cat(x.sig, self.literal(0, 3));
        let shifted = if from.precision > to.precision {
            self.jam(
                padded,
                self.literal((from.precision - to.precision) as u128, old_ew),
            )
        } else {
            self.op(
                Op::Shl,
                &[
                    self.resize(padded, to.precision + 4),
                    self.literal((to.precision - from.precision) as u128, to.precision + 4),
                ],
            )
        };
        let ordinary = self.round(to, rm, x.sign, exp, self.resize(shifted, to.precision + 4));
        self.ite(
            x.nan,
            self.special(to, "NaN"),
            self.ite(x.inf, self.infinity(to, x.sign), ordinary),
        )
    }

    pub(crate) fn convert_bits(&self, f: Format, rm: Id, a: Id, signed: bool) -> Id {
        let n = a.width.unwrap();
        let sign = if signed {
            self.bit(a, n - 1)
        } else {
            self.boolean(false)
        };
        let mut magnitude = self.ite(sign, self.op(Op::Negate, &[a]), a);
        let mut exponent = self.signed(n as i32 - 1, 18);
        for _ in 0..n - 1 {
            let shift = self.and(
                self.not(self.bit(magnitude, n - 1)),
                self.nonzero(magnitude),
            );
            magnitude = self.ite(
                shift,
                self.op(Op::Shl, &[magnitude, self.literal(1, n)]),
                magnitude,
            );
            exponent = self.ite(shift, self.sub(exponent, self.literal(1, 18)), exponent);
        }
        let width = f.precision + 4;
        let sig = if n > f.precision + 3 {
            self.resize(
                self.jam(magnitude, self.literal((n - f.precision - 3) as u128, 18)),
                width,
            )
        } else {
            self.op(
                Op::Shl,
                &[
                    self.resize(magnitude, width),
                    self.literal((f.precision + 3 - n) as u128, width),
                ],
            )
        };
        self.round(f, rm, sign, exponent, sig)
    }

    pub(crate) fn to_bits(&self, f: Format, rm: Id, a: Id, bits: u32, signed: bool) -> Id {
        let (value, valid) = self.to_bits_partial(f, rm, a, bits, signed);
        self.requirements.borrow_mut().push(valid);
        value
    }

    pub(crate) fn to_bits_partial(
        &self,
        f: Format,
        rm: Id,
        a: Id,
        bits: u32,
        signed: bool,
    ) -> (Id, Id) {
        let x = self.unpack(f, a);
        let ew = Self::exp_width(f);
        let width = bits.max(f.precision) + 1;
        let padded = self.cat(self.resize(x.sig, width), self.literal(0, 3));
        let integral_exp = self.signed(f.precision as i32 - 1, ew);
        let fractional = self.op(Op::Slt, &[x.exp, integral_exp]);
        let aligned = self.ite(
            fractional,
            self.jam(padded, self.sub(integral_exp, x.exp)),
            self.op(
                Op::Shl,
                &[
                    padded,
                    self.resize(self.sub(x.exp, integral_exp), width + 3),
                ],
            ),
        );
        let increment = self.round_increment(rm, x.sign, aligned);
        let magnitude = self.add(
            self.ext(aligned, width + 2, 3),
            self.resize(self.as_bit(increment), width),
        );
        let limit = self.op(
            Op::Shl,
            &[
                self.literal(1, width),
                self.literal((bits - u32::from(signed)) as u128, width),
            ],
        );
        let range = if signed {
            self.op(
                Op::Ule,
                &[
                    magnitude,
                    self.ite(x.sign, limit, self.sub(limit, self.literal(1, width))),
                ],
            )
        } else {
            self.and(
                self.op(Op::Ult, &[magnitude, limit]),
                self.or(self.not(x.sign), self.not(self.nonzero(magnitude))),
            )
        };
        // The exponent bound prevents a large left shift from wrapping into range.
        let exponent = self.or(
            x.zero,
            self.op(Op::Slt, &[x.exp, self.signed(bits as i32, ew)]),
        );
        let valid = self.op(
            Op::And,
            &[
                self.not(x.nan),
                self.not(x.inf),
                self.op(Op::Ule, &[rm, self.literal(4, 3)]),
                exponent,
                range,
            ],
        );
        let magnitude = self.resize(magnitude, bits);
        (
            self.ite(x.sign, self.op(Op::Negate, &[magnitude]), magnitude),
            valid,
        )
    }

    pub(crate) fn lower(
        &self,
        roots: &[Id],
        control: &CheckControl,
    ) -> Result<(Session, Vec<Term>), String> {
        let (mut session, terms) = self.prepare(control)?;
        for root in roots.iter().chain(self.requirements.borrow().iter()) {
            session
                .assert(terms[root.index], None)
                .map_err(|e| format!("BV assertion: {e:?}"))?;
        }
        Ok((session, terms))
    }

    pub(crate) fn prepare(&self, control: &CheckControl) -> Result<(Session, Vec<Term>), String> {
        let config = SessionConfig {
            logic: if self
                .nodes
                .borrow()
                .iter()
                .any(|n| matches!(n, Kind::ArrayVariable(..)))
            {
                Logic::QfAbv
            } else {
                Logic::QfBv
            },
            ..SessionConfig::default()
        };
        let mut session = match control.runtime() {
            Some(runtime) => Session::try_with_runtime(config, runtime),
            None => Session::try_with_config(config),
        }
        .map_err(|e| format!("BV session: {e:?}"))?;
        if config.logic == Logic::QfAbv {
            session.mark_fp_array_lowering();
        }
        let mut terms = Vec::new();
        self.extend(&mut session, &mut terms, control)?;
        Ok((session, terms))
    }

    pub(crate) fn extend(
        &self,
        session: &mut Session,
        terms: &mut Vec<Term>,
        control: &CheckControl,
    ) -> Result<(), String> {
        self.extend_bound(session, terms, &[], control)
    }

    pub(crate) fn extend_bound(
        &self,
        session: &mut Session,
        terms: &mut Vec<Term>,
        bindings: &[Term],
        control: &CheckControl,
    ) -> Result<(), String> {
        for kind in &self.nodes.borrow()[terms.len()..] {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let term = match kind {
                Kind::Boolean(b) => session.bool_const(*b),
                Kind::Literal(value, width) => session.bit_vector_literal(value, *width),
                Kind::ArrayVariable(n, index, element) => {
                    let name = format!("@fp{n}!{index}!{element}");
                    let index = session
                        .bit_vector_sort(*index)
                        .map_err(|e| format!("BV array index: {e:?}"))?;
                    let element = session
                        .bit_vector_sort(*element)
                        .map_err(|e| format!("BV array element: {e:?}"))?;
                    let sort = session
                        .intern_array_sort(index, element)
                        .map_err(|e| format!("BV array sort: {e:?}"))?;
                    let decl = session
                        .declare(name, &[], sort)
                        .map_err(|e| format!("BV array declaration: {e:?}"))?;
                    session.apply(decl, &[])
                }
                Kind::Select(array, index) | Kind::Store(array, index, _) => {
                    let array_term = terms[array.index];
                    let sort = session
                        .term_sort(array_term)
                        .map_err(|e| format!("BV array term: {e:?}"))?;
                    let mut args = vec![array_term, terms[index.index]];
                    let operation = if let Kind::Store(_, _, value) = kind {
                        args.push(terms[value.index]);
                        "store"
                    } else {
                        "select"
                    };
                    let decl = session
                        .array_operator(operation, sort)
                        .ok_or("missing BV array operator")?;
                    session.apply(decl, &args)
                }
                Kind::Variable(n, width) => {
                    let sort = match width {
                        Some(w) => session.bit_vector_sort(*w),
                        None => Ok(session.bool_sort()),
                    }
                    .map_err(|e| format!("BV sort: {e:?}"))?;
                    if let Some(term) = bindings.get(*n) {
                        if session
                            .term_sort(*term)
                            .map_err(|e| format!("BV binding sort: {e:?}"))?
                            != sort
                        {
                            return Err("BV binding sort mismatch".into());
                        }
                        terms.push(*term);
                        continue;
                    }
                    let decl = session
                        .declare(format!("@fp{n}"), &[], sort)
                        .map_err(|e| format!("BV declaration: {e:?}"))?;
                    session.apply(decl, &[])
                }
                Kind::Apply(op, args) => session.bit_vector_apply(
                    *op,
                    &args.iter().map(|a| terms[a.index]).collect::<Vec<_>>(),
                ),
            }
            .map_err(|e| format!("BV lowering: {e:?}"))?;
            terms.push(term);
        }
        Ok(())
    }

    pub(crate) fn term(id: Id, terms: &[Term]) -> Term {
        terms[id.index]
    }
}

#[cfg(test)]
mod call_cache_tests;

#[cfg(test)]
mod round_staged_tests;
