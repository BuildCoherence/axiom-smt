//! Frozen data for real algebraic numbers: integer defining polynomials,
//! rational interval claims, and root selectors. Only structure is
//! validated; the isolation claim is checked on import, and no type here
//! is or becomes a validated number.

use super::{ExactInteger, ExactRational};
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AlgebraicDataError {
    /// The coefficient list is empty.
    ZeroPolynomial,
    /// The leading coefficient is zero.
    LeadingZero,
    /// The interval endpoints are not strictly ascending.
    ReversedInterval,
    /// The root index is at or above the polynomial degree.
    RootIndexOutOfRange,
}

/// An exact univariate polynomial over the integers, highest degree first,
/// with a nonzero leading coefficient. The zero polynomial has no form.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct UnivariatePolynomial {
    coefficients: Vec<ExactInteger>,
}

impl UnivariatePolynomial {
    pub(crate) fn new(coefficients: Vec<ExactInteger>) -> Result<Self, AlgebraicDataError> {
        match coefficients.first() {
            None => Err(AlgebraicDataError::ZeroPolynomial),
            Some(leading) if leading.is_zero() => Err(AlgebraicDataError::LeadingZero),
            Some(_) => Ok(Self { coefficients }),
        }
    }

    /// The degree; a nonzero constant polynomial has degree 0.
    pub(crate) fn degree(&self) -> usize {
        self.coefficients.len() - 1
    }

    pub(crate) fn leading_coefficient(&self) -> &ExactInteger {
        &self.coefficients[0]
    }

    /// The coefficient of x^position, counted up from the constant term.
    pub(crate) fn coefficient(&self, position: usize) -> &ExactInteger {
        &self.coefficients[self.coefficients.len() - 1 - position]
    }
}

/// A rational open interval (low, high) with strictly ascending endpoints.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct RationalInterval {
    low: ExactRational,
    high: ExactRational,
}

impl RationalInterval {
    pub(crate) fn new(low: ExactRational, high: ExactRational) -> Result<Self, AlgebraicDataError> {
        if low.cmp(&high) != Ordering::Less {
            return Err(AlgebraicDataError::ReversedInterval);
        }
        Ok(Self { low, high })
    }

    pub(crate) fn low(&self) -> &ExactRational {
        &self.low
    }

    pub(crate) fn high(&self) -> &ExactRational {
        &self.high
    }
}

/// A selected real root of a defining polynomial: the zero-based index of
/// the root among the ascending distinct real roots. The index is bounded by
/// the degree here; the exact real-root count is established on import.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct RootSelector {
    polynomial: UnivariatePolynomial,
    root_index: usize,
}

impl RootSelector {
    pub(crate) fn new(
        polynomial: UnivariatePolynomial,
        root_index: usize,
    ) -> Result<Self, AlgebraicDataError> {
        if root_index >= polynomial.degree() {
            return Err(AlgebraicDataError::RootIndexOutOfRange);
        }
        Ok(Self {
            polynomial,
            root_index,
        })
    }

    pub(crate) fn polynomial(&self) -> &UnivariatePolynomial {
        &self.polynomial
    }

    pub(crate) fn root_index(&self) -> usize {
        self.root_index
    }
}

/// A producer's claim that an open rational interval isolates the selected
/// root of the defining polynomial. The isolation is not proven here; a
/// claim is not a validated number and nothing in this module turns one
/// into the other.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct AlgebraicNumberClaim {
    selector: RootSelector,
    interval: RationalInterval,
}

impl AlgebraicNumberClaim {
    pub(crate) fn new(selector: RootSelector, interval: RationalInterval) -> Self {
        Self { selector, interval }
    }

    pub(crate) fn selector(&self) -> &RootSelector {
        &self.selector
    }

    pub(crate) fn interval(&self) -> &RationalInterval {
        &self.interval
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn polynomial(texts: &[&str]) -> Result<UnivariatePolynomial, AlgebraicDataError> {
        UnivariatePolynomial::new(
            texts
                .iter()
                .map(|text| ExactInteger::parse(text).unwrap())
                .collect(),
        )
    }

    fn interval(low: &str, high: &str) -> Result<RationalInterval, AlgebraicDataError> {
        RationalInterval::new(
            ExactRational::parse(low).unwrap(),
            ExactRational::parse(high).unwrap(),
        )
    }

    #[test]
    fn well_formed_claims_are_accepted() {
        let defining = polynomial(&["1", "0", "-2"]).unwrap();
        assert_eq!(defining.degree(), 2);
        assert_eq!(
            defining.leading_coefficient(),
            &ExactInteger::parse("1").unwrap()
        );
        assert_eq!(defining.coefficient(0), &ExactInteger::parse("-2").unwrap());
        assert_eq!(defining.coefficient(1).as_small(), Some(0));
        assert_eq!(defining.coefficient(2).as_small(), Some(1));

        for root_index in 0..2 {
            let selector = RootSelector::new(defining.clone(), root_index).unwrap();
            let claim = AlgebraicNumberClaim::new(selector, interval("-2", "2").unwrap());
            assert_eq!(claim.selector().root_index(), root_index);
            assert_eq!(claim.selector().polynomial(), &defining);
            assert_eq!(claim.interval().low(), &ExactRational::parse("-2").unwrap());
            assert_eq!(claim.interval().high(), &ExactRational::parse("2").unwrap());
        }

        let linear = RootSelector::new(polynomial(&["2", "-1"]).unwrap(), 0).unwrap();
        let claim = AlgebraicNumberClaim::new(linear, interval("0", "1").unwrap());
        assert_eq!(claim.selector().polynomial().degree(), 1);

        let cubic = polynomial(&["1", "0", "0", "-2"]).unwrap();
        assert_eq!(RootSelector::new(cubic, 1).unwrap().root_index(), 1);
        assert_eq!(
            UnivariatePolynomial::new(vec![
                ExactInteger::parse("123456789012345678901234567890").unwrap(),
                ExactInteger::from(-1)
            ])
            .unwrap()
            .degree(),
            1
        );
    }

    #[test]
    fn malformed_claims_are_rejected() {
        assert_eq!(
            interval("2", "-2"),
            Err(AlgebraicDataError::ReversedInterval)
        );
        assert_eq!(
            interval("1", "1"),
            Err(AlgebraicDataError::ReversedInterval)
        );

        let defining = polynomial(&["1", "0", "-2"]).unwrap();
        assert_eq!(
            RootSelector::new(defining.clone(), 2),
            Err(AlgebraicDataError::RootIndexOutOfRange)
        );
        assert_eq!(
            RootSelector::new(defining.clone(), 5),
            Err(AlgebraicDataError::RootIndexOutOfRange)
        );
        assert_eq!(
            RootSelector::new(polynomial(&["7"]).unwrap(), 0),
            Err(AlgebraicDataError::RootIndexOutOfRange)
        );

        assert_eq!(polynomial(&[]), Err(AlgebraicDataError::ZeroPolynomial));
        assert_eq!(polynomial(&["0"]), Err(AlgebraicDataError::LeadingZero));
        assert_eq!(
            polynomial(&["0", "0"]),
            Err(AlgebraicDataError::LeadingZero)
        );
        assert_eq!(
            polynomial(&["0", "1", "-2"]),
            Err(AlgebraicDataError::LeadingZero)
        );
    }

    #[test]
    fn claim_data_is_stable_under_cloning() {
        let claim = AlgebraicNumberClaim::new(
            RootSelector::new(polynomial(&["1", "0", "-2"]).unwrap(), 1).unwrap(),
            interval("1", "2").unwrap(),
        );
        let snapshot = claim.clone();
        assert_eq!(claim, snapshot);
        assert_eq!(
            snapshot,
            AlgebraicNumberClaim::new(
                RootSelector::new(polynomial(&["1", "0", "-2"]).unwrap(), 1).unwrap(),
                interval("1", "2").unwrap(),
            )
        );
        assert_eq!(claim.selector().root_index(), 1);
        assert_eq!(claim.interval().low(), &ExactRational::parse("1").unwrap());
        assert_eq!(claim.interval().high(), &ExactRational::parse("2").unwrap());
    }
}
