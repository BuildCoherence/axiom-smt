use super::*;

#[derive(Clone)]
pub(super) struct Pair {
    quotient: Expression,
    remainder: Expression,
}

fn split(value: &Q, divisor: &rug::Integer) -> Result<(Q, Q), String> {
    let value = value.to_rug();
    if value.denom() != &1 {
        return Err("fractional integer division coefficient".into());
    }
    let (whole, remainder) = value.numer().clone().div_rem_euc(divisor.clone());
    Ok((
        Q::from_rug(Rational::from(whole)),
        Q::from_rug(Rational::from(remainder)),
    ))
}

impl Build<'_> {
    pub(super) fn integer_division(
        &mut self,
        arguments: [Id; 2],
        quotient: bool,
    ) -> Result<Expression, String> {
        let numerator = self.number(arguments[0])?;
        let divisor = self.number(arguments[1])?;
        if !divisor.terms.is_empty() {
            return Err("nonconstant integer divisor".into());
        }
        let divisor = divisor.constant.to_rug();
        if divisor.denom() != &1 || divisor == 0 {
            return Err("nonintegral or zero integer divisor".into());
        }
        let negative = divisor < 0;
        let modulus = Q::from_rug(divisor.clone().abs());
        let key = (arguments[0], modulus.clone());
        let pair = if let Some(pair) = self.divisions.get(&key) {
            pair.clone()
        } else {
            let divisor = divisor.numer().clone().abs();
            arithmetic_fits(&numerator.constant, &modulus, true)?;
            let (whole, remainder) = split(&numerator.constant, &divisor)?;
            let mut whole = constant(whole);
            let mut remainder = constant(remainder);
            for (column, coefficient) in &numerator.terms {
                self.control.poll().map_err(|e| format!("{e:?}"))?;
                if !self.integers.contains(column) {
                    return Err("noninteger division column".into());
                }
                arithmetic_fits(coefficient, &modulus, true)?;
                let (whole_coefficient, residual_coefficient) = split(coefficient, &divisor)?;
                if whole_coefficient != q(0) {
                    whole.terms.push((*column, whole_coefficient));
                }
                if residual_coefficient != q(0) {
                    remainder.terms.push((*column, residual_coefficient));
                }
            }
            if !remainder.terms.is_empty() {
                // The residual polynomial can be negative even though each coefficient is a residue.
                let residual_quotient = self.variable(&Sort::Int);
                let product = scale(&residual_quotient, &modulus.neg(), true)?;
                remainder = sum(&[remainder, product], true)?;
                whole = sum(&[whole, residual_quotient], true)?;
                let lower = self.atom(remainder.clone(), Relation::GreaterEqual, constant(q(0)));
                let upper = self.atom(remainder.clone(), Relation::Less, constant(modulus));
                self.problem.assertions.extend([lower, upper]);
            }
            let pair = Pair {
                quotient: whole,
                remainder,
            };
            self.divisions.insert(key, pair.clone());
            pair
        };
        if quotient {
            if negative {
                scale(&pair.quotient, &q(-1), true)
            } else {
                Ok(pair.quotient)
            }
        } else {
            Ok(pair.remainder)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractional_coefficients_are_refused_before_integer_division() {
        assert!(split(&Q::from_rug(Rational::from((1, 2))), &rug::Integer::from(3)).is_err());
    }
}
