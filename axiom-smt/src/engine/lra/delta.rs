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
            infinitesimal: self.infinitesimal.add(&other.infinitesimal),
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        Self {
            real: self.real.sub(&other.real),
            infinitesimal: self.infinitesimal.sub(&other.infinitesimal),
        }
    }

    pub(super) fn scale(&self, coefficient: &ExactRational) -> Self {
        Self {
            real: self.real.mul(coefficient),
            infinitesimal: self.infinitesimal.mul(coefficient),
        }
    }

    pub(super) fn concrete(&self, epsilon: &ExactRational) -> ExactRational {
        self.real.add(&self.infinitesimal.mul(epsilon))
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
