pub(crate) mod algebraic;
pub(crate) mod polynomial;

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use rug::rational::MiniRational;
use rug::{Integer, Rational};

/// An exact integer with an inline small-value representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ExactInteger(IntegerRepr);

#[derive(Clone, Debug, Eq, PartialEq)]
enum IntegerRepr {
    Small(i64),
    Big(Integer),
}

/// An exact rational with a positive, reduced denominator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ExactRational(RationalRepr);

#[derive(Clone, Debug, Eq, PartialEq)]
enum RationalRepr {
    Small { numer: i64, denom: u64 },
    Big(Rational),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExactNumberError {
    Malformed,
    ZeroDenominator,
    NonExactDivision,
}

fn valid_integer(input: &str) -> bool {
    let digits = input
        .strip_prefix('-')
        .or_else(|| input.strip_prefix('+'))
        .unwrap_or(input);
    !digits.is_empty() && digits.bytes().all(|digit| digit.is_ascii_digit())
}

impl ExactInteger {
    pub(crate) fn parse(input: &str) -> Result<Self, ExactNumberError> {
        if !valid_integer(input) {
            return Err(ExactNumberError::Malformed);
        }
        if let Ok(small) = input.parse::<i64>() {
            return Ok(Self(IntegerRepr::Small(small)));
        }
        let parsed = Integer::parse(input).map_err(|_| ExactNumberError::Malformed)?;
        Ok(Self::from_rug(Integer::from(parsed)))
    }

    pub(crate) fn from_rug(value: Integer) -> Self {
        match value.to_i64() {
            Some(small) => Self(IntegerRepr::Small(small)),
            None => Self(IntegerRepr::Big(value)),
        }
    }

    pub(crate) fn as_small(&self) -> Option<i64> {
        match &self.0 {
            IntegerRepr::Small(value) => Some(*value),
            IntegerRepr::Big(_) => None,
        }
    }

    pub(crate) fn is_negative(&self) -> bool {
        match &self.0 {
            IntegerRepr::Small(value) => *value < 0,
            IntegerRepr::Big(value) => value < &0,
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        match &self.0 {
            IntegerRepr::Small(value) => *value == 0,
            IntegerRepr::Big(value) => value == &0,
        }
    }

    /// The bit length of the absolute value; zero has none.
    #[allow(
        dead_code,
        reason = "Read by the dormant original-string evaluator ahead of the public wiring."
    )]
    pub(crate) fn significant_bits(&self) -> u64 {
        match &self.0 {
            IntegerRepr::Small(value) => u64::from(64 - value.unsigned_abs().leading_zeros()),
            IntegerRepr::Big(value) => u64::from(value.significant_bits()),
        }
    }

    pub(crate) fn into_rug(self) -> Integer {
        match self.0 {
            IntegerRepr::Small(value) => Integer::from(value),
            IntegerRepr::Big(value) => value,
        }
    }

    pub(crate) fn to_rug(&self) -> Integer {
        match &self.0 {
            IntegerRepr::Small(value) => Integer::from(*value),
            IntegerRepr::Big(value) => value.clone(),
        }
    }

    pub(crate) fn add(&self, other: &Self) -> Self {
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => {
                let sum = i128::from(*left) + i128::from(*right);
                i64::try_from(sum)
                    .map(Self::from)
                    .unwrap_or_else(|_| Self::from_rug(Integer::from(sum)))
            }
            _ => Self::from_rug(self.to_rug() + &other.to_rug()),
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Self {
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => {
                let difference = i128::from(*left) - i128::from(*right);
                i64::try_from(difference)
                    .map(Self::from)
                    .unwrap_or_else(|_| Self::from_rug(Integer::from(difference)))
            }
            _ => Self::from_rug(self.to_rug() - &other.to_rug()),
        }
    }

    pub(crate) fn mul(&self, other: &Self) -> Self {
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => {
                let product = i128::from(*left) * i128::from(*right);
                i64::try_from(product)
                    .map(Self::from)
                    .unwrap_or_else(|_| Self::from_rug(Integer::from(product)))
            }
            _ => Self::from_rug(self.to_rug() * &other.to_rug()),
        }
    }

    pub(crate) fn neg(&self) -> Self {
        match &self.0 {
            IntegerRepr::Small(value) => {
                let negated = -i128::from(*value);
                i64::try_from(negated)
                    .map(Self::from)
                    .unwrap_or_else(|_| Self::from_rug(Integer::from(negated)))
            }
            IntegerRepr::Big(value) => Self::from_rug(-value.clone()),
        }
    }

    pub(crate) fn abs(&self) -> Self {
        if self.is_negative() {
            self.neg()
        } else {
            self.clone()
        }
    }

    /// The sign of the value: -1, 0, or 1.
    pub(crate) fn sign(&self) -> i8 {
        if self.is_zero() {
            0
        } else if self.is_negative() {
            -1
        } else {
            1
        }
    }

    /// The quotient, only when the divisor divides the dividend exactly.
    pub(crate) fn div_exact(&self, other: &Self) -> Result<Self, ExactNumberError> {
        if other.is_zero() {
            return Err(ExactNumberError::ZeroDenominator);
        }
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => {
                let left = i128::from(*left);
                let right = i128::from(*right);
                if left % right != 0 {
                    return Err(ExactNumberError::NonExactDivision);
                }
                let quotient = left / right;
                i64::try_from(quotient)
                    .map(Self::from)
                    .map(Ok)
                    .unwrap_or_else(|_| Ok(Self::from_rug(Integer::from(quotient))))
            }
            _ => {
                let dividend = self.to_rug();
                let divisor = other.to_rug();
                let quotient = dividend.clone() / &divisor;
                let remainder = dividend - quotient.clone() * &divisor;
                if remainder != 0 {
                    return Err(ExactNumberError::NonExactDivision);
                }
                Ok(Self::from_rug(quotient))
            }
        }
    }

    /// The non-negative gcd; gcd(0, 0) is 0.
    pub(crate) fn gcd(&self, other: &Self) -> Self {
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => {
                let divisor = gcd(left.unsigned_abs(), right.unsigned_abs());
                i64::try_from(divisor)
                    .map(Self::from)
                    .unwrap_or_else(|_| Self::from_rug(Integer::from(divisor)))
            }
            _ => Self::from_rug(self.to_rug().gcd(&other.to_rug())),
        }
    }

    /// The exact power; 0^0 is the empty product, 1.
    pub(crate) fn pow(&self, exponent: u32) -> Self {
        match &self.0 {
            IntegerRepr::Small(base) => {
                if let Some(value) = i128::from(*base).checked_pow(exponent) {
                    return i64::try_from(value)
                        .map(Self::from)
                        .unwrap_or_else(|_| Self::from_rug(Integer::from(value)));
                }
                Self::from_rug(big_integer_pow(&Integer::from(*base), exponent))
            }
            IntegerRepr::Big(base) => Self::from_rug(big_integer_pow(base, exponent)),
        }
    }
}

impl From<i64> for ExactInteger {
    fn from(value: i64) -> Self {
        Self(IntegerRepr::Small(value))
    }
}

impl Hash for ExactInteger {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match &self.0 {
            IntegerRepr::Small(value) => value.hash(state),
            IntegerRepr::Big(value) => value.hash(state),
        }
    }
}

impl fmt::Display for ExactInteger {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            IntegerRepr::Small(value) => value.fmt(formatter),
            IntegerRepr::Big(value) => value.fmt(formatter),
        }
    }
}

impl Ord for ExactInteger {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (IntegerRepr::Small(left), IntegerRepr::Small(right)) => left.cmp(right),
            (IntegerRepr::Big(left), IntegerRepr::Big(right)) => left.cmp(right),
            (IntegerRepr::Small(left), IntegerRepr::Big(right)) => Integer::from(*left).cmp(right),
            (IntegerRepr::Big(left), IntegerRepr::Small(right)) => left.cmp(&Integer::from(*right)),
        }
    }
}

impl PartialOrd for ExactInteger {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Binary (Stein) gcd: shifts and subtractions in place of the division of Euclid's steps; gcd(0, 0) is 0.
fn gcd(mut left: u64, mut right: u64) -> u64 {
    if left == 0 || right == 1 {
        return right;
    }
    if right == 0 || left == 1 {
        return left;
    }
    let shift = (left | right).trailing_zeros();
    left >>= left.trailing_zeros();
    loop {
        right >>= right.trailing_zeros();
        if left > right {
            std::mem::swap(&mut left, &mut right);
        }
        right -= left;
        if right == 0 {
            return left << shift;
        }
    }
}

fn gcd_i128(left: i128, right: i128) -> i128 {
    let (mut left, mut right) = (left.unsigned_abs(), right.unsigned_abs());
    if let (Ok(left), Ok(right)) = (u64::try_from(left), u64::try_from(right)) {
        return i128::from(gcd(left, right));
    }
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left as i128
}

fn rational_from_parts(numer: i128, denom: i128) -> ExactRational {
    debug_assert!(denom != 0);
    if numer == 0 {
        return ExactRational(RationalRepr::Small { numer: 0, denom: 1 });
    }
    let divisor = gcd_i128(numer, denom);
    let (numer, denom) = if divisor == 1 {
        (numer, denom)
    } else {
        (numer / divisor, denom / divisor)
    };
    rational_from_reduced_parts(numer, denom)
}

fn rational_from_reduced_parts(numer: i128, denom: i128) -> ExactRational {
    let (numer, denom) = if denom < 0 {
        (-numer, -denom)
    } else {
        (numer, denom)
    };
    match (i64::try_from(numer), u64::try_from(denom)) {
        (Ok(numer), Ok(denom)) => ExactRational(RationalRepr::Small { numer, denom }),
        _ => {
            // SAFETY: The caller reduced the components; the sign adjustment makes the denominator positive.
            ExactRational::from_rug(unsafe { Rational::from_canonical(numer, denom) })
        }
    }
}

fn rational_sum(
    (left, left_denom): (i64, u64),
    (right, right_denom): (i64, u64),
    subtract: bool,
) -> Option<ExactRational> {
    if left_denom == 1 && right_denom == 1 {
        let (left, right) = (i128::from(left), i128::from(right));
        return Some(rational_from_reduced_parts(
            if subtract { left - right } else { left + right },
            1,
        ));
    }
    let common = gcd(left_denom, right_denom);
    let left_scale = right_denom / common;
    let right_scale = left_denom / common;
    let left = i128::from(left) * i128::from(left_scale);
    let right = i128::from(right) * i128::from(right_scale);
    let numer = if subtract {
        left.checked_sub(right)?
    } else {
        left.checked_add(right)?
    };
    if numer == 0 {
        return Some(ExactRational::from_integer(ExactInteger::from(0)));
    }
    let divisor = if common == 1 {
        1
    } else {
        let remainder = match u64::try_from(numer.unsigned_abs()) {
            Ok(numer) => numer % common,
            Err(_) => (numer.unsigned_abs() % u128::from(common)) as u64,
        };
        gcd(remainder, common)
    };
    let numer = if divisor == 1 {
        numer
    } else {
        numer / i128::from(divisor)
    };
    let denom = i128::from(right_scale).checked_mul(i128::from(right_denom / divisor))?;
    Some(rational_from_reduced_parts(numer, denom))
}

fn cancelled_numerator(numer: i64, divisor: u64) -> i128 {
    let magnitude = i128::from(numer.unsigned_abs() / divisor);
    if numer < 0 {
        -magnitude
    } else {
        magnitude
    }
}

fn integer_from_u64(value: u64) -> ExactInteger {
    match i64::try_from(value) {
        Ok(small) => ExactInteger::from(small),
        Err(_) => ExactInteger::from_rug(Integer::from(value)),
    }
}

fn big_integer_pow(base: &Integer, exponent: u32) -> Integer {
    let mut result = Integer::from(1);
    let mut current = base.clone();
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result *= &current;
        }
        remaining >>= 1;
        if remaining > 0 {
            current = current.clone() * &current;
        }
    }
    result
}

impl ExactRational {
    pub(crate) fn new(
        numerator: ExactInteger,
        denominator: ExactInteger,
    ) -> Result<Self, ExactNumberError> {
        if denominator.is_zero() {
            return Err(ExactNumberError::ZeroDenominator);
        }
        if let (Some(numer), Some(denom)) = (numerator.as_small(), denominator.as_small()) {
            let divisor = gcd(numer.unsigned_abs(), denom.unsigned_abs());
            let signed_numer = i128::from(numer) / i128::from(divisor);
            let signed_denom = i128::from(denom) / i128::from(divisor);
            let (signed_numer, signed_denom) = if signed_denom < 0 {
                (-signed_numer, -signed_denom)
            } else {
                (signed_numer, signed_denom)
            };
            if let Ok(numer) = i64::try_from(signed_numer) {
                return Ok(Self(RationalRepr::Small {
                    numer,
                    denom: signed_denom as u64,
                }));
            }
        }
        Ok(Self::from_rug(Rational::from((
            numerator.into_rug(),
            denominator.into_rug(),
        ))))
    }

    pub(crate) fn parse(input: &str) -> Result<Self, ExactNumberError> {
        match input.split_once('/') {
            Some((numer, denom)) if !denom.contains('/') => {
                Self::new(ExactInteger::parse(numer)?, ExactInteger::parse(denom)?)
            }
            Some(_) => Err(ExactNumberError::Malformed),
            None => Self::new(ExactInteger::parse(input)?, ExactInteger::from(1)),
        }
    }

    pub(crate) fn from_rug(value: Rational) -> Self {
        match (value.numer().to_i64(), value.denom().to_u64()) {
            (Some(numer), Some(denom)) => Self(RationalRepr::Small { numer, denom }),
            _ => Self(RationalRepr::Big(value)),
        }
    }

    pub(crate) fn as_small(&self) -> Option<(i64, u64)> {
        match &self.0 {
            RationalRepr::Small { numer, denom } => Some((*numer, *denom)),
            RationalRepr::Big(_) => None,
        }
    }

    pub(crate) fn to_rug(&self) -> Rational {
        self.with_rug(|value| value.clone())
    }

    fn with_rug<T>(&self, operation: impl FnOnce(&Rational) -> T) -> T {
        match &self.0 {
            RationalRepr::Small { numer, denom } => {
                // SAFETY: Small values already have coprime components and a positive denominator.
                let value = unsafe { MiniRational::from_canonical(*numer, *denom) };
                operation(&value.borrow())
            }
            RationalRepr::Big(value) => operation(value),
        }
    }

    pub(crate) fn from_integer(value: ExactInteger) -> Self {
        match value.0 {
            IntegerRepr::Small(small) => Self(RationalRepr::Small {
                numer: small,
                denom: 1,
            }),
            IntegerRepr::Big(value) => Self::from_rug(Rational::from((value, Integer::from(1)))),
        }
    }

    pub(crate) fn numerator(&self) -> ExactInteger {
        match &self.0 {
            RationalRepr::Small { numer, .. } => ExactInteger::from(*numer),
            RationalRepr::Big(value) => ExactInteger::from_rug(value.numer().clone()),
        }
    }

    pub(crate) fn denominator(&self) -> ExactInteger {
        match &self.0 {
            RationalRepr::Small { denom, .. } => integer_from_u64(*denom),
            RationalRepr::Big(value) => match value.denom().to_i64() {
                Some(small) => ExactInteger::from(small),
                None => ExactInteger::from_rug(value.denom().clone()),
            },
        }
    }

    /// The maximum bit length of the numerator and denominator (the zero
    /// rational reports its denominator's single bit).
    pub(crate) fn significant_bits(&self) -> u64 {
        let small_bits = |x: u64| -> u64 {
            if x == 0 {
                0
            } else {
                64 - x.leading_zeros() as u64
            }
        };
        match &self.0 {
            RationalRepr::Small { numer, denom } => {
                small_bits(numer.unsigned_abs()).max(small_bits(*denom))
            }
            RationalRepr::Big(value) => value
                .numer()
                .significant_bits()
                .max(value.denom().significant_bits())
                as u64,
        }
    }

    fn binary_parts(&self) -> Option<(i128, i128)> {
        match &self.0 {
            RationalRepr::Small { numer, denom } => Some((i128::from(*numer), i128::from(*denom))),
            RationalRepr::Big(_) => None,
        }
    }

    pub(crate) fn add(&self, other: &Self) -> Self {
        if let (
            RationalRepr::Small {
                numer: left,
                denom: 1,
            },
            RationalRepr::Small {
                numer: right,
                denom: 1,
            },
        ) = (&self.0, &other.0)
        {
            if let Some(numer) = left.checked_add(*right) {
                return Self(RationalRepr::Small { numer, denom: 1 });
            }
        }
        match (self.as_small(), other.as_small()) {
            (Some(left), Some(right)) => {
                if let Some(sum) = rational_sum(left, right, false) {
                    return sum;
                }
                self.with_rug(|left| {
                    other.with_rug(|right| Self::from_rug(Rational::from(left + right)))
                })
            }
            _ => self.with_rug(|left| {
                other.with_rug(|right| Self::from_rug(Rational::from(left + right)))
            }),
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Self {
        if let (
            RationalRepr::Small {
                numer: left,
                denom: 1,
            },
            RationalRepr::Small {
                numer: right,
                denom: 1,
            },
        ) = (&self.0, &other.0)
        {
            if let Some(numer) = left.checked_sub(*right) {
                return Self(RationalRepr::Small { numer, denom: 1 });
            }
        }
        match (self.as_small(), other.as_small()) {
            (Some(left), Some(right)) => {
                if let Some(difference) = rational_sum(left, right, true) {
                    return difference;
                }
                self.with_rug(|left| {
                    other.with_rug(|right| Self::from_rug(Rational::from(left - right)))
                })
            }
            _ => self.with_rug(|left| {
                other.with_rug(|right| Self::from_rug(Rational::from(left - right)))
            }),
        }
    }

    pub(crate) fn mul(&self, other: &Self) -> Self {
        if let (
            RationalRepr::Small {
                numer: left,
                denom: 1,
            },
            RationalRepr::Small {
                numer: right,
                denom: 1,
            },
        ) = (&self.0, &other.0)
        {
            if let Some(numer) = left.checked_mul(*right) {
                return Self(RationalRepr::Small { numer, denom: 1 });
            }
        }
        match (self.as_small(), other.as_small()) {
            (Some((left, left_denom)), Some((right, right_denom))) => {
                let left_divisor = gcd(left.unsigned_abs(), right_denom);
                let right_divisor = gcd(right.unsigned_abs(), left_denom);
                let numer = cancelled_numerator(left, left_divisor)
                    * cancelled_numerator(right, right_divisor);
                let denom = i128::from(left_denom / right_divisor)
                    .checked_mul(i128::from(right_denom / left_divisor));
                if let Some(denom) = denom {
                    return rational_from_reduced_parts(numer, denom);
                }
                self.with_rug(|left| {
                    other.with_rug(|right| Self::from_rug(Rational::from(left * right)))
                })
            }
            _ => self.with_rug(|left| {
                other.with_rug(|right| Self::from_rug(Rational::from(left * right)))
            }),
        }
    }

    /// The quotient; the zero divisor is refused.
    pub(crate) fn div(&self, other: &Self) -> Result<Self, ExactNumberError> {
        if other.is_zero() {
            return Err(ExactNumberError::ZeroDenominator);
        }
        match (self.as_small(), other.as_small()) {
            (Some((left, left_denom)), Some((right, right_denom))) => {
                let numer_divisor = gcd(left.unsigned_abs(), right.unsigned_abs());
                let denom_divisor = gcd(left_denom, right_denom);
                let numer = cancelled_numerator(left, numer_divisor)
                    * i128::from(right_denom / denom_divisor);
                let denom = i128::from(left_denom / denom_divisor)
                    * cancelled_numerator(right, numer_divisor);
                Ok(rational_from_reduced_parts(numer, denom))
            }
            _ => Ok(self.with_rug(|left| {
                other.with_rug(|right| Self::from_rug(Rational::from(left / right)))
            })),
        }
    }

    pub(crate) fn neg(&self) -> Self {
        match &self.0 {
            RationalRepr::Small { numer, denom } => {
                rational_from_reduced_parts(-i128::from(*numer), i128::from(*denom))
            }
            RationalRepr::Big(value) => Self::from_rug(-value.clone()),
        }
    }

    pub(crate) fn abs(&self) -> Self {
        if self.is_negative() {
            self.neg()
        } else {
            self.clone()
        }
    }

    /// The exact power; 0^0 is the empty product, 1.
    pub(crate) fn pow(&self, exponent: u32) -> Self {
        if let Some((numer, denom)) = self.binary_parts() {
            if let (Some(numer), Some(denom)) =
                (numer.checked_pow(exponent), denom.checked_pow(exponent))
            {
                return rational_from_parts(numer, denom);
            }
        }
        let (numer, denom) = match &self.0 {
            RationalRepr::Small { numer, denom } => (Integer::from(*numer), Integer::from(*denom)),
            RationalRepr::Big(value) => (value.numer().clone(), value.denom().clone()),
        };
        Self::from_rug(Rational::from((
            big_integer_pow(&numer, exponent),
            big_integer_pow(&denom, exponent),
        )))
    }

    fn is_negative(&self) -> bool {
        match &self.0 {
            RationalRepr::Small { numer, .. } => *numer < 0,
            RationalRepr::Big(value) => value < &0,
        }
    }

    /// Whether the value is the integer `value`.
    pub(crate) fn is_integer(&self, value: i64) -> bool {
        matches!(&self.0, RationalRepr::Small { numer, denom: 1 } if *numer == value)
    }

    pub(crate) fn is_zero(&self) -> bool {
        match &self.0 {
            RationalRepr::Small { numer, .. } => *numer == 0,
            RationalRepr::Big(value) => value == &0,
        }
    }
}

impl Hash for ExactRational {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match &self.0 {
            RationalRepr::Small { numer, denom } => {
                numer.hash(state);
                denom.hash(state);
            }
            RationalRepr::Big(value) => value.hash(state),
        }
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            // Denominators are positive, so equal ones leave the numerators to decide.
            (
                RationalRepr::Small { numer: a, denom: b },
                RationalRepr::Small { numer: c, denom: d },
            ) if b == d => a.cmp(c),
            (
                RationalRepr::Small { numer: a, denom: b },
                RationalRepr::Small { numer: c, denom: d },
            ) => (i128::from(*a) * i128::from(*d)).cmp(&(i128::from(*c) * i128::from(*b))),
            (RationalRepr::Big(a), RationalRepr::Big(b)) => a.cmp(b),
            (RationalRepr::Small { .. }, RationalRepr::Big(b)) => self.with_rug(|a| a.cmp(b)),
            (RationalRepr::Big(a), RationalRepr::Small { .. }) => other.with_rug(|b| a.cmp(b)),
        }
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ExactRational {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            RationalRepr::Small { numer, denom: 1 } => numer.fmt(formatter),
            RationalRepr::Small { numer, denom } => write!(formatter, "{numer}/{denom}"),
            RationalRepr::Big(value) => value.fmt(formatter),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;

    fn hash(value: &impl Hash) -> u64 {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    #[test]
    fn exact_rational_ordering_crosses_small_and_big_representations() {
        let texts = [
            "-9223372036854775809",
            "-9223372036854775808",
            "-2/3",
            "0",
            "1/18446744073709551617",
            "1/18446744073709551616",
            "1/2",
            "9223372036854775808",
        ];
        let values = texts.map(|text| ExactRational::parse(text).unwrap());
        for (i, a) in values.iter().enumerate() {
            for (j, b) in values.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j));
                assert_eq!(a.partial_cmp(b), Some(i.cmp(&j)));
            }
        }
        assert_eq!(
            ExactRational::parse("-12/-18")
                .unwrap()
                .cmp(&ExactRational::from_rug(Rational::from((2, 3)))),
            Ordering::Equal
        );
        let edge = ExactRational::new(i64::MIN.into(), i64::MIN.into()).unwrap();
        assert_eq!(
            edge.cmp(&ExactRational::parse("1").unwrap()),
            Ordering::Equal
        );
    }

    #[test]
    fn integers_round_trip_across_small_boundary() {
        for text in [
            "0",
            "-0",
            "+00042",
            "9223372036854775807",
            "-9223372036854775808",
            "9223372036854775808",
            "-9223372036854775809",
            "12345678901234567890123456789012345678901234567890",
        ] {
            let value = ExactInteger::parse(text).unwrap();
            let reparsed = ExactInteger::parse(&value.to_string()).unwrap();
            assert_eq!(value, reparsed);
            assert_eq!(hash(&value), hash(&reparsed));
            assert_eq!(hash(&value), hash(&value.clone()));
        }
        assert_eq!(ExactInteger::parse("+00042").unwrap().as_small(), Some(42));
        assert_eq!(
            ExactInteger::parse("9223372036854775808")
                .unwrap()
                .as_small(),
            None
        );
    }

    #[test]
    fn integer_significant_bits_match_rug_across_small_boundary() {
        for text in [
            "0",
            "1",
            "-1",
            "9223372036854775807",
            "-9223372036854775808",
            "9223372036854775808",
            "-18446744073709551616",
        ] {
            let value = ExactInteger::parse(text).unwrap();
            assert_eq!(
                value.significant_bits(),
                u64::from(value.to_rug().significant_bits()),
                "{text}"
            );
        }
    }

    #[test]
    fn rationals_canonicalize_sign_and_boundary_without_rounding() {
        for (left, right, canonical) in [
            ("-12/-18", "2/3", "2/3"),
            ("12/-18", "-2/3", "-2/3"),
            ("0/-9223372036854775808", "0", "0"),
            (
                "-9223372036854775808/-1",
                "9223372036854775808",
                "9223372036854775808",
            ),
            (
                "18446744073709551616/4",
                "4611686018427387904",
                "4611686018427387904",
            ),
            (
                "100000000000000000000000000000000000001/3",
                "100000000000000000000000000000000000001/3",
                "100000000000000000000000000000000000001/3",
            ),
        ] {
            let value = ExactRational::parse(left).unwrap();
            let equivalent = ExactRational::parse(right).unwrap();
            assert_eq!(value, equivalent);
            assert_eq!(value.to_string(), canonical);
            assert_eq!(hash(&value), hash(&equivalent));
            assert_eq!(hash(&value), hash(&value.clone()));
        }
        assert_eq!(
            ExactRational::parse("-12/-18").unwrap().as_small(),
            Some((2, 3))
        );
        assert_eq!(
            ExactRational::parse("-9223372036854775808/-1")
                .unwrap()
                .as_small(),
            None
        );
    }

    #[test]
    fn malformed_and_zero_denominator_are_rejected() {
        for text in [
            "", "+", "--1", "1.5", "1e10", " 1", "1 ", "1_0", "1//2", "1/", "/2",
        ] {
            assert_eq!(ExactRational::parse(text), Err(ExactNumberError::Malformed));
        }
        for text in ["1/0", "1/-0", "0/0", "9999999999999999999999999/0000"] {
            assert_eq!(
                ExactRational::parse(text),
                Err(ExactNumberError::ZeroDenominator)
            );
        }
    }

    #[test]
    fn large_value_clone_owns_its_snapshot_bytes() {
        let mut source = ExactRational::parse("123456789012345678901234567890/7").unwrap();
        let captured = source.clone();
        let original = captured.to_string();
        match &mut source.0 {
            RationalRepr::Big(value) => *value += 1,
            RationalRepr::Small { .. } => panic!("expected large rational"),
        }
        assert_eq!(captured.to_string(), original);
        assert_ne!(source, captured);
        assert_eq!(ExactRational::parse(&original), Ok(captured));
    }

    #[test]
    fn large_value_survives_source_drop_with_stable_hash() {
        let value = {
            let source = String::from("123456789012345678901234567890123456789/13");
            ExactRational::parse(&source).unwrap()
        };
        let snapshot = value.clone();
        let canonical = "123456789012345678901234567890123456789/13";
        assert_eq!(value.to_string(), canonical);
        assert_eq!(hash(&value), hash(&snapshot));
        assert_eq!(snapshot, ExactRational::parse(canonical).unwrap());
    }

    #[test]
    fn rationals_canonicalize_through_construction_and_arithmetic() {
        let half = ExactRational::new(2.into(), 4.into()).unwrap();
        assert_eq!(half, ExactRational::parse("1/2").unwrap());
        assert_eq!(half.as_small(), Some((1, 2)));
        assert_eq!(half.numerator().as_small(), Some(1));
        assert_eq!(half.denominator().as_small(), Some(2));

        let negative_denominator = ExactRational::new(3.into(), (-4).into()).unwrap();
        assert_eq!(negative_denominator, ExactRational::parse("-3/4").unwrap());
        assert_eq!(negative_denominator.as_small(), Some((-3, 4)));
        assert_eq!(negative_denominator.numerator().sign(), -1);
        assert_eq!(negative_denominator.denominator().sign(), 1);

        let zero = ExactRational::new(0.into(), 5.into()).unwrap();
        let negative_zero = ExactRational::new(0.into(), (-5).into()).unwrap();
        assert_eq!(zero, negative_zero);
        assert_eq!(zero, ExactRational::parse("0").unwrap());
        assert_eq!(zero.as_small(), Some((0, 1)));
        assert_eq!(zero.to_string(), "0");
        assert_eq!(zero.denominator(), ExactInteger::from(1));

        let product = ExactRational::parse("2/3")
            .unwrap()
            .mul(&ExactRational::parse("9/5").unwrap());
        assert_eq!(product, ExactRational::parse("6/5").unwrap());
        assert_eq!(product.as_small(), Some((6, 5)));

        let quotient = ExactRational::parse("1/2")
            .unwrap()
            .div(&ExactRational::parse("-3/2").unwrap())
            .unwrap();
        assert_eq!(quotient, ExactRational::parse("-1/3").unwrap());
        assert_eq!(quotient.as_small(), Some((-1, 3)));

        assert_eq!(
            ExactRational::parse("1/2").unwrap().neg(),
            ExactRational::parse("-1/2").unwrap()
        );
        assert_eq!(
            ExactRational::parse("-5/4").unwrap().abs(),
            ExactRational::parse("5/4").unwrap()
        );
    }

    #[test]
    fn rational_normalization_matches_gmp_across_word_boundaries() {
        let magnitudes = [
            0,
            1,
            2,
            3,
            i128::from(i64::MAX),
            i128::from(i64::MAX) + 1,
            i128::from(u64::MAX),
            i128::from(u64::MAX) + 1,
            i128::MAX / 2,
            i128::MAX,
        ];
        for left in magnitudes {
            for right in magnitudes.into_iter().skip(1) {
                for (numer, denom) in [(left, right), (-left, right), (left, -right)] {
                    let expected = ExactRational::from_rug(Rational::from((numer, denom)));
                    let actual = rational_from_parts(numer, denom);
                    assert_eq!(actual, expected, "{numer}/{denom}");
                    assert_eq!(actual.to_string(), expected.to_string());
                    assert_eq!(hash(&actual), hash(&expected));
                }
            }
        }
    }

    #[test]
    fn cancelled_rational_arithmetic_matches_gmp_and_canonical_hashes() {
        let texts = [
            "0",
            "1",
            "-1",
            "1/2",
            "-1/2",
            "2/3",
            "-5/6",
            "7/15",
            "-9223372036854775808",
            "9223372036854775807",
            "1/18446744073709551615",
            "2/18446744073709551615",
            "-1/18446744073709551613",
            "1/18446744073709551557",
            "9223372036854775807/18446744073709551615",
            "9223372036854775807/18446744073709551613",
            "-9223372036854775808/18446744073709551615",
            "6000000000000000001/12000000000000000014",
            "6000000000000000007/18000000000000000003",
            "9223372036854775808/3",
        ];
        let values = texts.map(|text| ExactRational::parse(text).unwrap());
        for left in &values {
            for right in &values {
                let left_big = left.to_rug();
                let right_big = right.to_rug();
                let mut results = vec![
                    (left.add(right), left_big.clone() + &right_big),
                    (left.sub(right), left_big.clone() - &right_big),
                    (left.mul(right), left_big.clone() * &right_big),
                ];
                if right.is_zero() {
                    assert_eq!(left.div(right), Err(ExactNumberError::ZeroDenominator));
                } else {
                    results.push((left.div(right).unwrap(), left_big / &right_big));
                }
                for (actual, expected) in results {
                    let expected = ExactRational::from_rug(expected);
                    assert_eq!(actual, expected, "{left}, {right}");
                    assert_eq!(actual.to_string(), expected.to_string());
                    assert_eq!(actual.as_small(), expected.as_small());
                    assert_eq!(hash(&actual), hash(&expected));
                }
            }
        }
    }

    #[test]
    fn borrowed_rational_arithmetic_matches_independently_parsed_gmp_values() {
        let texts = [
            "0",
            "1",
            "-1",
            "2/3",
            "-5/7",
            "-9223372036854775808",
            "9223372036854775807",
            "1/18446744073709551615",
            "-1/18446744073709551613",
            "9223372036854775807/18446744073709551615",
            "-9223372036854775808/18446744073709551613",
            "9223372036854775808/3",
            "-18446744073709551616/3",
            "1/18446744073709551617",
            "340282366920938463463374607431768211457/18446744073709551617",
            "-340282366920938463463374607431768211457/18446744073709551617",
        ];
        for left in texts {
            for right in texts {
                let a = ExactRational::parse(left).unwrap();
                let b = ExactRational::parse(right).unwrap();
                let expected_a = Rational::from(Rational::parse(left).unwrap());
                let expected_b = Rational::from(Rational::parse(right).unwrap());
                let mut results = vec![
                    (a.add(&b), Rational::from(&expected_a + &expected_b)),
                    (a.sub(&b), Rational::from(&expected_a - &expected_b)),
                    (a.mul(&b), Rational::from(&expected_a * &expected_b)),
                    (a.neg(), -expected_a.clone()),
                ];
                if expected_b != 0 {
                    results.push((
                        a.div(&b).unwrap(),
                        Rational::from(&expected_a / &expected_b),
                    ));
                } else {
                    assert_eq!(a.div(&b), Err(ExactNumberError::ZeroDenominator));
                }
                for (actual, expected) in results {
                    let expected = ExactRational::from_rug(expected);
                    assert_eq!(actual, expected, "{left}, {right}");
                    assert_eq!(actual.as_small(), expected.as_small());
                    assert_eq!(actual.to_string(), expected.to_string());
                    assert_eq!(hash(&actual), hash(&expected));
                }
                assert_eq!(a.to_rug(), expected_a);
                assert_eq!(b.to_rug(), expected_b);
                assert_eq!(a.cmp(&b), expected_a.cmp(&expected_b));
            }
        }
    }

    #[test]
    fn cancellation_keeps_reduced_results_small_before_forming_products() {
        let fraction = ExactRational::parse("9223372036854775807/9223372036854775806").unwrap();
        let reciprocal = ExactRational::parse("9223372036854775806/9223372036854775807").unwrap();
        assert_eq!(fraction.mul(&reciprocal).as_small(), Some((1, 1)));
        assert_eq!(fraction.div(&fraction).unwrap().as_small(), Some((1, 1)));
        assert_eq!(fraction.sub(&fraction).as_small(), Some((0, 1)));
        let first = ExactRational::parse("1/18446744073709551615").unwrap();
        let second = ExactRational::parse("2/18446744073709551615").unwrap();
        assert_eq!(
            first.add(&second).as_small(),
            Some((1, 6148914691236517205))
        );
        let minimum = ExactRational::parse("-9223372036854775808/3").unwrap();
        assert_eq!(minimum.div(&minimum).unwrap().as_small(), Some((1, 1)));
        assert_eq!(minimum.add(&minimum.neg()).as_small(), Some((0, 1)));
        let first = ExactRational::parse("6000000000000000001/12000000000000000014").unwrap();
        let second = ExactRational::parse("6000000000000000007/18000000000000000003").unwrap();
        assert!(first.as_small().is_some() && second.as_small().is_some());
        assert_eq!(first.mul(&second).as_small(), Some((1, 6)));
    }

    #[test]
    fn wide_arithmetic_continues_exactly_past_small_bounds() {
        let texts = [
            "-9223372036854775809",
            "-9223372036854775808",
            "9223372036854775807",
            "9223372036854775808",
            "170141183460469231731687303715884105727",
            "-170141183460469231731687303715884105727",
            "123456789012345678901234567890123456789",
        ];
        let values = texts.map(|text| ExactInteger::parse(text).unwrap());
        for left in &values {
            for right in &values {
                assert_eq!(
                    left.add(right),
                    ExactInteger::from_rug(left.to_rug() + &right.to_rug())
                );
                assert_eq!(
                    left.sub(right),
                    ExactInteger::from_rug(left.to_rug() - &right.to_rug())
                );
                assert_eq!(
                    left.mul(right),
                    ExactInteger::from_rug(left.to_rug() * &right.to_rug())
                );
                assert_eq!(
                    left.gcd(right),
                    ExactInteger::from_rug(left.to_rug().gcd(&right.to_rug()))
                );
                assert_eq!(left.neg().neg(), *left);
                assert_eq!(
                    left.abs(),
                    if left.is_negative() {
                        left.neg()
                    } else {
                        left.clone()
                    }
                );
                assert_eq!(left.sign(), if left.is_negative() { -1 } else { 1 });
            }
        }
        let boundary = ExactInteger::parse("9223372036854775807").unwrap();
        assert_eq!(
            boundary.add(&ExactInteger::from(1)).to_string(),
            "9223372036854775808"
        );
        assert_eq!(boundary.add(&boundary).to_string(), "18446744073709551614");

        let rational_texts = [
            "9223372036854775807/9223372036854775808",
            "9223372036854775808/3",
            "-1/18446744073709551617",
            "123456789012345678901234567890123456789/9999999999999999999999999999999999999999999999",
        ];
        let rationals = rational_texts.map(|text| ExactRational::parse(text).unwrap());
        for left in &rationals {
            for right in &rationals {
                assert_eq!(
                    left.add(right),
                    ExactRational::from_rug(left.to_rug() + &right.to_rug())
                );
                assert_eq!(
                    left.sub(right),
                    ExactRational::from_rug(left.to_rug() - &right.to_rug())
                );
                assert_eq!(
                    left.mul(right),
                    ExactRational::from_rug(left.to_rug() * &right.to_rug())
                );
                assert_eq!(
                    left.div(right).unwrap(),
                    ExactRational::from_rug(left.to_rug() / &right.to_rug())
                );
                assert_eq!(left.neg().add(left), ExactRational::parse("0").unwrap());
            }
        }
    }

    #[test]
    fn division_by_zero_and_nonexact_integer_division_are_rejected() {
        let zero = ExactRational::parse("0").unwrap();
        let five_sevenths = ExactRational::parse("5/7").unwrap();
        assert_eq!(
            five_sevenths.div(&zero),
            Err(ExactNumberError::ZeroDenominator)
        );
        assert_eq!(zero.div(&zero), Err(ExactNumberError::ZeroDenominator));
        assert_eq!(
            ExactRational::new(3.into(), 0.into()),
            Err(ExactNumberError::ZeroDenominator)
        );

        assert_eq!(
            ExactInteger::from(12).div_exact(&ExactInteger::from(4)),
            Ok(ExactInteger::from(3))
        );
        assert_eq!(
            ExactInteger::from(-12).div_exact(&ExactInteger::from(4)),
            Ok(ExactInteger::from(-3))
        );
        assert_eq!(
            ExactInteger::from(12).div_exact(&ExactInteger::from(-4)),
            Ok(ExactInteger::from(-3))
        );
        assert_eq!(
            ExactInteger::from(5).div_exact(&ExactInteger::from(2)),
            Err(ExactNumberError::NonExactDivision)
        );
        assert_eq!(
            ExactInteger::from(0).div_exact(&ExactInteger::from(0)),
            Err(ExactNumberError::ZeroDenominator)
        );
        let dividend = ExactInteger::from(10).pow(40);
        let divisor = ExactInteger::from(10).pow(10);
        assert_eq!(
            dividend.div_exact(&divisor),
            Ok(ExactInteger::from(10).pow(30))
        );
        let odd_wide = dividend.add(&ExactInteger::from(1));
        assert_eq!(
            odd_wide.div_exact(&divisor),
            Err(ExactNumberError::NonExactDivision),
            "a remainder beyond 64 bits is refused, not truncated"
        );
        assert_eq!(ExactInteger::from(-12).neg(), ExactInteger::from(12));
        assert_eq!(ExactInteger::from(12).neg(), ExactInteger::from(-12));
    }

    fn nonexact_division_and_malformed_parse_are_different_errors() {
        // A non-exact division and an unparseable text name different errors.
        let divided = ExactInteger::from(5).div_exact(&ExactInteger::from(2));
        let parsed = ExactInteger::parse("5x");
        assert_eq!(divided, Err(ExactNumberError::NonExactDivision));
        assert_eq!(parsed, Err(ExactNumberError::Malformed));
        // The same distinction on a pair beyond i64: the wide representation.
        let dividend = ExactInteger::from(2).pow(256).add(&ExactInteger::from(1));
        let divided_wide = dividend.div_exact(&ExactInteger::from(3));
        let parsed_wide = ExactInteger::parse("18446744073709551617x");
        assert_eq!(divided_wide, Err(ExactNumberError::NonExactDivision));
        assert_eq!(parsed_wide, Err(ExactNumberError::Malformed));
    }

    #[test]
    fn binary_gcd_matches_euclid() {
        fn euclid(mut left: u64, mut right: u64) -> u64 {
            while right != 0 {
                (left, right) = (right, left % right);
            }
            left
        }
        let edges = [
            0,
            1,
            2,
            3,
            4,
            6,
            12,
            97,
            1 << 32,
            (1 << 63) + 1,
            u64::MAX,
            u64::MAX - 1,
        ];
        for &left in &edges {
            for &right in &edges {
                assert_eq!(
                    super::gcd(left, right),
                    euclid(left, right),
                    "{left} {right}"
                );
            }
        }
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        for _ in 0..200_000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let left = state >> (state % 61);
            let right = state.rotate_left(29) >> (state % 53) | (state & 0x3f) << 7;
            assert_eq!(
                super::gcd(left, right),
                euclid(left, right),
                "{left} {right}"
            );
        }
    }

    fn check_gcd_and_sign_laws(left: &ExactInteger, right: &ExactInteger) {
        let divisor = left.gcd(right);
        assert!(!divisor.is_negative());
        assert_eq!(divisor, right.gcd(left));
        if divisor.is_zero() {
            assert_eq!(left.as_small(), Some(0));
            assert_eq!(right.as_small(), Some(0));
        } else {
            assert_eq!(left.to_rug() % &divisor.to_rug(), 0);
            assert_eq!(right.to_rug() % &divisor.to_rug(), 0);
        }
        assert_eq!(left.neg().sign(), -left.sign());
        assert_eq!(left.mul(right).sign(), left.sign() * right.sign());
        assert_eq!(left.abs().mul(&left.abs()), left.mul(left));
    }

    #[test]
    fn integer_gcd_and_sign_laws_hold_on_fixed_table() {
        let cases: [(i128, i128); 12] = [
            (0, 0),
            (0, 7),
            (7, 0),
            (-7, 0),
            (12, 18),
            (-12, 18),
            (12, -18),
            (-12, -18),
            (i64::MIN as i128, i64::MIN as i128 / 2),
            (i64::MIN as i128, 3),
            (9223372036854775807, 64),
            (
                100000000000000000000000000000000000000,
                333333333333333333333333333333333333,
            ),
        ];
        for (left_value, right_value) in cases {
            let left = ExactInteger::parse(&left_value.to_string()).unwrap();
            let right = ExactInteger::parse(&right_value.to_string()).unwrap();
            check_gcd_and_sign_laws(&left, &right);
        }
    }

    fn next_mixed(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *state >> 12
    }

    #[test]
    fn integer_gcd_and_sign_laws_hold_on_generated_table() {
        const SEED: u64 = 0x1234_5678_9ABC_DEF0;
        const PAIRS: usize = 2000;
        let mut state = SEED;
        for index in 0..PAIRS {
            let (left_value, right_value) = if index % 400 == 0 {
                (i64::MIN as i128, i64::MAX as i128)
            } else {
                let mut pick = || {
                    let magnitude = ((next_mixed(&mut state) as i128) << 60)
                        | (next_mixed(&mut state) >> 4) as i128;
                    if next_mixed(&mut state).is_multiple_of(2) {
                        magnitude
                    } else {
                        -magnitude
                    }
                };
                (pick(), pick())
            };
            let left = ExactInteger::parse(&left_value.to_string()).unwrap();
            let right = ExactInteger::parse(&right_value.to_string()).unwrap();
            check_gcd_and_sign_laws(&left, &right);
        }
    }

    #[test]
    fn exact_powers_stay_canonical_across_bounds() {
        assert_eq!(
            ExactInteger::from(2).pow(100),
            ExactInteger::parse("1267650600228229401496703205376").unwrap()
        );
        assert_eq!(ExactInteger::from(-2).pow(3), ExactInteger::from(-8));
        assert_eq!(ExactInteger::from(-2).pow(4), ExactInteger::from(16));
        assert_eq!(ExactInteger::from(0).pow(0), ExactInteger::from(1));
        assert_eq!(ExactInteger::from(0).pow(5), ExactInteger::from(0));
        let wide_base = ExactInteger::from(1000000000000000000);
        assert_eq!(
            wide_base.pow(2),
            ExactInteger::from_rug(wide_base.to_rug() * &wide_base.to_rug())
        );
        let boundary = ExactInteger::parse("9223372036854775807").unwrap();
        assert_eq!(
            boundary.pow(2),
            ExactInteger::from_rug(boundary.to_rug() * &boundary.to_rug())
        );

        assert_eq!(
            ExactRational::parse("-1/2").unwrap().pow(3),
            ExactRational::parse("-1/8").unwrap()
        );
        assert_eq!(
            ExactRational::parse("-1/2").unwrap().pow(4),
            ExactRational::parse("1/16").unwrap()
        );
        assert_eq!(
            ExactRational::parse("3/7").unwrap().pow(2),
            ExactRational::parse("9/49").unwrap()
        );
        assert_eq!(
            ExactRational::parse("0").unwrap().pow(0),
            ExactRational::parse("1").unwrap()
        );
        let base = ExactRational::parse("2/3").unwrap();
        assert_eq!(
            base.pow(40),
            ExactRational::from_rug(Rational::from((
                super::big_integer_pow(&Integer::from(2), 40),
                super::big_integer_pow(&Integer::from(3), 40),
            )))
        );
    }

    #[test]
    fn numerator_and_denominator_accessors_reconstruct_the_value() {
        let texts = [
            "-5/4",
            "1",
            "0",
            "9223372036854775808",
            "1/18446744073709551617",
            "-1/3",
        ];
        for text in texts {
            let value = ExactRational::parse(text).unwrap();
            let reconstructed = ExactRational::new(value.numerator(), value.denominator()).unwrap();
            assert_eq!(value, reconstructed);
            assert!(!value.denominator().is_negative());
            if value.is_zero() {
                assert_eq!(value.as_small(), Some((0, 1)));
                assert_eq!(value.denominator(), ExactInteger::from(1));
            }
        }
        assert_eq!(
            ExactRational::from_integer(ExactInteger::parse("9223372036854775808").unwrap()),
            ExactRational::parse("9223372036854775808").unwrap()
        );
        assert_eq!(
            ExactRational::from_integer(ExactInteger::from(-7)),
            ExactRational::parse("-7").unwrap()
        );
        assert_eq!(
            ExactRational::from_integer(ExactInteger::from(0)).as_small(),
            Some((0, 1))
        );
    }

    #[test]
    fn integer_ordering_crosses_small_and_big_representations() {
        let texts = [
            "-9223372036854775809",
            "-9223372036854775808",
            "-1",
            "0",
            "1",
            "9223372036854775807",
            "9223372036854775808",
        ];
        let values = texts.map(|text| ExactInteger::parse(text).unwrap());
        for (i, left) in values.iter().enumerate() {
            for (j, right) in values.iter().enumerate() {
                assert_eq!(left.cmp(right), i.cmp(&j));
                assert_eq!(left.partial_cmp(right), Some(i.cmp(&j)));
            }
        }
        assert_eq!(
            ExactRational::parse("2/3")
                .unwrap()
                .cmp(&ExactRational::parse("3/100").unwrap()),
            Ordering::Greater
        );
    }
}
