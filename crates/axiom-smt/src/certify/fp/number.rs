use std::cmp::Ordering;

use rug::{Integer, Rational};

use crate::term::floating_point::Format;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Float {
    pub(super) format: Format,
    pub(super) bits: u128,
}

impl Float {
    pub(super) fn sign(self) -> bool {
        self.bits >> (self.format.width() - 1) != 0
    }
    fn exponent(self) -> u128 {
        (self.bits >> (self.format.precision - 1)) & ((1 << self.format.exponent) - 1)
    }
    fn fraction(self) -> u128 {
        self.bits & ((1 << (self.format.precision - 1)) - 1)
    }
    pub(super) fn nan(self) -> bool {
        self.exponent() == (1 << self.format.exponent) - 1 && self.fraction() != 0
    }
    pub(super) fn inf(self) -> bool {
        self.exponent() == (1 << self.format.exponent) - 1 && self.fraction() == 0
    }
    pub(super) fn zero(self) -> bool {
        self.exponent() == 0 && self.fraction() == 0
    }
    pub(super) fn subnormal(self) -> bool {
        self.exponent() == 0 && self.fraction() != 0
    }
    pub(super) fn normal(self) -> bool {
        self.exponent() != 0 && self.exponent() != (1 << self.format.exponent) - 1
    }

    pub(super) fn special(format: Format, name: &str) -> Self {
        let sign = 1u128 << (format.width() - 1);
        let infinity = ((1 << format.exponent) - 1) << (format.precision - 1);
        Self {
            format,
            bits: match name {
                "+zero" => 0,
                "-zero" => sign,
                "+oo" => infinity,
                "-oo" => sign | infinity,
                "NaN" => infinity | 1,
                _ => unreachable!("validated special value"),
            },
        }
    }

    pub(super) fn equal(self, other: Self, ieee: bool) -> bool {
        self.format == other.format
            && if ieee {
                !self.nan()
                    && !other.nan()
                    && (self.bits == other.bits || (self.zero() && other.zero()))
            } else {
                self.bits == other.bits || (self.nan() && other.nan())
            }
    }

    pub(super) fn compare(self, other: Self) -> Option<Ordering> {
        if self.format != other.format || self.nan() || other.nan() {
            return None;
        }
        if self.zero() && other.zero() {
            return Some(Ordering::Equal);
        }
        if self.inf() {
            return Some(if other.inf() && self.sign() == other.sign() {
                Ordering::Equal
            } else if self.sign() {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        if other.inf() {
            return Some(if other.sign() {
                Ordering::Greater
            } else {
                Ordering::Less
            });
        }
        Some(self.rational().cmp(&other.rational()))
    }

    pub(super) fn rational(self) -> Rational {
        debug_assert!(!self.nan() && !self.inf());
        let p = self.format.precision;
        let e = self.exponent();
        let significand = self.fraction() + if e == 0 { 0 } else { 1 << (p - 1) };
        let power = (if e == 0 { 1 } else { e as i32 }) - self.format.bias() - (p as i32 - 1);
        let mut numerator = Integer::from(significand);
        let mut denominator = Integer::from(1);
        if power >= 0 {
            numerator <<= power as u32;
        } else {
            denominator <<= (-power) as u32;
        }
        if self.sign() {
            numerator = -numerator;
        }
        Rational::from((numerator, denominator))
    }

    pub(super) fn neg(self) -> Self {
        Self {
            bits: self.bits ^ (1 << (self.format.width() - 1)),
            ..self
        }
    }
    pub(super) fn abs(self) -> Self {
        Self {
            bits: self.bits & !(1 << (self.format.width() - 1)),
            ..self
        }
    }

    pub(super) fn round(
        format: Format,
        rm: u8,
        value: Rational,
        negative_zero: bool,
    ) -> Result<Self, String> {
        if rm > 4 {
            return Err("invalid rounding mode".into());
        }
        let sign = value < 0 || (value == 0 && negative_zero);
        if value == 0 {
            return Ok(Self::special(format, if sign { "-zero" } else { "+zero" }));
        }
        let numerator = value.numer().clone().abs();
        let denominator = value.denom().clone();
        let mut exponent =
            numerator.significant_bits() as i32 - denominator.significant_bits() as i32;
        let below = if exponent >= 0 {
            numerator < (denominator.clone() << exponent as u32)
        } else {
            (numerator.clone() << (-exponent) as u32) < denominator
        };
        if below {
            exponent -= 1;
        }
        let p = format.precision as i32;
        let mut unit = (exponent - (p - 1)).max(1 - format.bias() - (p - 1));
        let mut n = numerator;
        let mut d = denominator;
        if unit >= 0 {
            d <<= unit as u32;
        } else {
            n <<= (-unit) as u32;
        }
        let mut q = Integer::from(&n / &d);
        let remainder = Integer::from(&n % &d);
        let twice = remainder.clone() << 1u32;
        let increment = match rm {
            0 => twice > d || (twice == d && q.is_odd()),
            1 => twice >= d,
            2 => !sign && remainder != 0,
            3 => sign && remainder != 0,
            4 => false,
            _ => unreachable!(),
        };
        if increment {
            q += 1;
        }
        if q.significant_bits() > format.precision {
            q >>= 1u32;
            unit += 1;
        }
        let normal = q.significant_bits() >= format.precision;
        let e = unit + p - 1;
        if normal && e > format.bias() {
            let to_infinity = rm <= 1 || (rm == 2 && !sign) || (rm == 3 && sign);
            if to_infinity {
                return Ok(Self::special(format, if sign { "-oo" } else { "+oo" }));
            }
            let bits = (((1 << format.exponent) - 2) << (format.precision - 1))
                | ((1 << (format.precision - 1)) - 1);
            return Ok(Self {
                format,
                bits: bits | if sign { 1 << (format.width() - 1) } else { 0 },
            });
        }
        let fraction = q.to_u128().ok_or("floating-point significand overflow")?
            & ((1 << (format.precision - 1)) - 1);
        let raw_exponent = if normal {
            (e + format.bias()) as u128
        } else {
            0
        };
        Ok(Self {
            format,
            bits: (if sign { 1 << (format.width() - 1) } else { 0 })
                | (raw_exponent << (format.precision - 1))
                | fraction,
        })
    }

    pub(super) fn sqrt(self, rm: u8) -> Result<Self, String> {
        if rm > 4 {
            return Err("invalid rounding mode".into());
        }
        if self.nan() || (self.sign() && !self.zero()) {
            return Ok(Self::special(self.format, "NaN"));
        }
        if self.zero() || self.inf() {
            return Ok(self);
        }
        let value = self.rational();
        let mut low = 0;
        let mut high = (((1u128 << self.format.exponent) - 1) << (self.format.precision - 1)) - 1;
        while low < high {
            let middle = low + (high - low).div_ceil(2);
            let candidate = Self {
                bits: middle,
                ..self
            }
            .rational();
            if candidate.clone() * candidate <= value {
                low = middle;
            } else {
                high = middle - 1;
            }
        }
        let lower = Self { bits: low, ..self };
        let exact = lower.rational();
        if exact.clone() * &exact == value || rm >= 3 {
            return Ok(lower);
        }
        let upper = Self {
            bits: low + 1,
            ..self
        };
        let midpoint: Rational = (exact + upper.rational()) / 2;
        let threshold = midpoint.clone() * midpoint;
        let increment =
            rm == 2 || value > threshold || (value == threshold && (rm == 1 || low & 1 != 0));
        Ok(if increment { upper } else { lower })
    }

    pub(super) fn round_integral(self, rm: u8) -> Result<Self, String> {
        if rm > 4 {
            return Err("invalid rounding mode".into());
        }
        if self.nan() || self.inf() || self.zero() {
            return Ok(self);
        }
        let integer = self.round_integer(rm)?;
        Self::round(self.format, 0, Rational::from(integer), self.sign())
    }

    pub(super) fn round_integer(self, rm: u8) -> Result<Integer, String> {
        if self.nan() || self.inf() {
            return Err("exceptional FP integer conversion".into());
        }
        if rm > 4 {
            return Err("invalid rounding mode".into());
        }
        Ok(Self::rounded_integer(&self.rational(), rm))
    }

    fn rounded_integer(value: &Rational, rm: u8) -> Integer {
        let negative = value < &0;
        let n = value.numer().clone().abs();
        let d = value.denom();
        let mut integer = Integer::from(&n / d);
        let remainder = Integer::from(&n % d);
        let twice = remainder.clone() << 1u32;
        let increment = match rm {
            0 => twice > *d || (twice == *d && integer.is_odd()),
            1 => twice >= *d,
            2 => !negative && remainder != 0,
            3 => negative && remainder != 0,
            4 => false,
            _ => unreachable!(),
        };
        if increment {
            integer += 1;
        }
        if negative {
            integer = -integer;
        }
        integer
    }

    pub(super) fn remainder(self, divisor: Self) -> Result<Self, String> {
        if self.nan() || divisor.nan() || self.inf() || divisor.zero() {
            return Ok(Self::special(self.format, "NaN"));
        }
        if divisor.inf() || self.zero() {
            return Ok(self);
        }
        // Round the exact quotient directly to the nearest even integer.
        // Rounding it to the input format first can change that integer.
        let x = self.rational();
        let y = divisor.rational();
        let n = Self::rounded_integer(&(x.clone() / &y), 0);
        Self::round(self.format, 0, x - y * n, self.sign())
    }

    pub(super) fn arithmetic(self, name: &str, rm: u8, mut other: Self) -> Result<Self, String> {
        if self.format != other.format || rm > 4 {
            return Err("FP arithmetic sort mismatch".into());
        }
        if name == "fp.sub" {
            other = other.neg();
        }
        let f = self.format;
        let nan = Self::special(f, "NaN");
        if self.nan() || other.nan() {
            return Ok(nan);
        }
        let negative = self.sign() != other.sign();
        let infinity = Self::special(f, if negative { "-oo" } else { "+oo" });
        let zero = Self::special(f, if negative { "-zero" } else { "+zero" });
        match name {
            "fp.add" | "fp.sub" => {
                if self.inf() && other.inf() && self.sign() != other.sign() {
                    return Ok(nan);
                }
                if self.inf() {
                    return Ok(self);
                }
                if other.inf() {
                    return Ok(other);
                }
                let negative_zero = if self.zero() && other.zero() && self.sign() == other.sign() {
                    self.sign()
                } else {
                    rm == 3
                };
                Self::round(f, rm, self.rational() + other.rational(), negative_zero)
            }
            "fp.mul" => {
                if (self.zero() && other.inf()) || (self.inf() && other.zero()) {
                    return Ok(nan);
                }
                if self.inf() || other.inf() {
                    return Ok(infinity);
                }
                Self::round(f, rm, self.rational() * other.rational(), negative)
            }
            "fp.div" => {
                if (self.zero() && other.zero()) || (self.inf() && other.inf()) {
                    return Ok(nan);
                }
                if self.inf() || other.zero() {
                    return Ok(infinity);
                }
                if other.inf() {
                    return Ok(zero);
                }
                Self::round(f, rm, self.rational() / other.rational(), negative)
            }
            _ => Err("unsupported FP arithmetic".into()),
        }
    }

    pub(super) fn fma(self, rm: u8, other: Self, addend: Self) -> Result<Self, String> {
        if self.format != other.format || self.format != addend.format || rm > 4 {
            return Err("FP fused arithmetic sort mismatch".into());
        }
        let f = self.format;
        let nan = Self::special(f, "NaN");
        if self.nan() || other.nan() || addend.nan() {
            return Ok(nan);
        }
        if (self.inf() && other.zero()) || (self.zero() && other.inf()) {
            return Ok(nan);
        }
        let negative = self.sign() != other.sign();
        if self.inf() || other.inf() {
            if addend.inf() && negative != addend.sign() {
                return Ok(nan);
            }
            return Ok(Self::special(f, if negative { "-oo" } else { "+oo" }));
        }
        if addend.inf() {
            return Ok(addend);
        }
        let negative_zero =
            if (self.zero() || other.zero()) && addend.zero() && negative == addend.sign() {
                negative
            } else {
                rm == 3
            };
        let value = self.rational() * other.rational() + addend.rational();
        Self::round(f, rm, value, negative_zero)
    }

    pub(super) fn convert(self, format: Format, rm: u8) -> Result<Self, String> {
        if self.nan() {
            return Ok(Self::special(format, "NaN"));
        }
        if self.inf() {
            return Ok(Self::special(
                format,
                if self.sign() { "-oo" } else { "+oo" },
            ));
        }
        Self::round(format, rm, self.rational(), self.sign())
    }
}
