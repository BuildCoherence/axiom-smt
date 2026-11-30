use std::cmp::Ordering;

use crate::exact::{ExactInteger, ExactRational};

pub(super) fn rational(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

pub(super) fn reciprocal(value: &ExactRational) -> ExactRational {
    rational(1).div(value).expect("nonzero pivot coefficient")
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Delta {
    pub(super) real: ExactRational,
    pub(super) infinitesimal: ExactRational,
}

impl Delta {
    pub(super) fn zero() -> Self {
        Self {
            real: rational(0),
            infinitesimal: rational(0),
        }
    }

    pub(super) fn bound(real: ExactRational, lower: bool, strict: bool) -> Self {
        let infinitesimal = rational(if strict {
            if lower {
                1
            } else {
                -1
            }
        } else {
            0
        });
        Self {
            real,
            infinitesimal,
        }
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        Self {
            real: self.real.add(&other.real),
            infinitesimal: if self.infinitesimal == rational(0) {
                other.infinitesimal.clone()
            } else if other.infinitesimal == rational(0) {
                self.infinitesimal.clone()
            } else {
                self.infinitesimal.add(&other.infinitesimal)
            },
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        Self {
            real: self.real.sub(&other.real),
            infinitesimal: if other.infinitesimal == rational(0) {
                self.infinitesimal.clone()
            } else if self.infinitesimal == rational(0) {
                other.infinitesimal.neg()
            } else {
                self.infinitesimal.sub(&other.infinitesimal)
            },
        }
    }

    pub(super) fn scale(&self, coefficient: &ExactRational) -> Self {
        if *coefficient == rational(0) {
            return Self::zero();
        }
        if *coefficient == rational(1) {
            return self.clone();
        }
        if *coefficient == rational(-1) {
            return Self {
                real: self.real.neg(),
                infinitesimal: self.infinitesimal.neg(),
            };
        }
        Self {
            real: self.real.mul(coefficient),
            infinitesimal: if self.infinitesimal == rational(0) {
                rational(0)
            } else {
                self.infinitesimal.mul(coefficient)
            },
        }
    }

    pub(super) fn concrete(&self, epsilon: &ExactRational) -> ExactRational {
        if self.infinitesimal == rational(0) {
            self.real.clone()
        } else {
            self.real.add(&self.infinitesimal.mul(epsilon))
        }
    }
}

impl Ord for Delta {
    fn cmp(&self, other: &Self) -> Ordering {
        self.real
            .cmp(&other.real)
            .then_with(|| self.infinitesimal.cmp(&other.infinitesimal))
    }
}

impl PartialOrd for Delta {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::tests::{independent, q};

    #[test]
    fn delta_arithmetic_matches_independent_rationals_across_small_and_wide_values() {
        let values: Vec<_> = [
            "0",
            "1",
            "-1",
            "2/3",
            "-7/11",
            "-9223372036854775808",
            "184467440737095516170000000000000000000/3",
            "-13/184467440737095516170000000000000000001",
        ]
        .into_iter()
        .map(q)
        .collect();
        for real in &values {
            for infinitesimal in &values {
                let value = Delta {
                    real: real.clone(),
                    infinitesimal: infinitesimal.clone(),
                };
                for factor in &values {
                    let scaled = value.scale(factor);
                    assert_eq!(
                        independent(&scaled.real),
                        independent(real) * independent(factor)
                    );
                    assert_eq!(
                        independent(&scaled.infinitesimal),
                        independent(infinitesimal) * independent(factor)
                    );
                    assert_eq!(
                        independent(&value.concrete(factor)),
                        independent(real) + independent(infinitesimal) * independent(factor)
                    );
                    let other = Delta {
                        real: factor.clone(),
                        infinitesimal: factor.clone(),
                    };
                    let sum = value.add(&other);
                    let difference = value.sub(&other);
                    assert_eq!(
                        independent(&sum.real),
                        independent(real) + independent(factor)
                    );
                    assert_eq!(
                        independent(&sum.infinitesimal),
                        independent(infinitesimal) + independent(factor)
                    );
                    assert_eq!(
                        independent(&difference.real),
                        independent(real) - independent(factor)
                    );
                    assert_eq!(
                        independent(&difference.infinitesimal),
                        independent(infinitesimal) - independent(factor)
                    );
                }
            }
        }
    }
}
