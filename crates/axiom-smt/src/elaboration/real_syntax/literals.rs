use crate::exact::{ExactInteger, ExactNumberError, ExactRational};
use rug::{Integer, Rational};

/// The exact value of a numeral or decimal token, in time linear in its length.
pub(super) fn exact_number(text: &str) -> Result<ExactRational, ExactNumberError> {
    let (int_part, frac_part) = match text.split_once('.') {
        Some((int_part, frac_part)) => (int_part, frac_part),
        None => (text, ""),
    };
    let well_formed = !int_part.is_empty() && int_part.bytes().all(|b| b.is_ascii_digit());
    let well_formed =
        well_formed && (frac_part.is_empty() || frac_part.bytes().all(|b| b.is_ascii_digit()));
    if !well_formed {
        return Err(ExactNumberError::Malformed);
    }
    if frac_part.is_empty() {
        return ExactInteger::parse(text).map(ExactRational::from_integer);
    }
    // value = N / 10^len(frac), where N parses the concatenated digit text.
    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    digits.push_str(int_part);
    digits.push_str(frac_part);
    let numer = Integer::parse(&digits).map_err(|_| ExactNumberError::Malformed)?;
    let denom = pow10(frac_part.len());
    Ok(ExactRational::from_rug(Rational::from((numer, denom))))
}

fn pow10(mut exponent: usize) -> Integer {
    let mut result = Integer::from(1);
    let mut base = Integer::from(10);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result *= &base;
        }
        exponent >>= 1;
        if exponent > 0 {
            base = base.clone() * &base;
        }
    }
    result
}
