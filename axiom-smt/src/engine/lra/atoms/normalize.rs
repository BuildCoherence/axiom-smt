use std::collections::BTreeMap;

use crate::exact::ExactRational;

use super::super::delta::rational;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Relation {
    LessEqual,
    Less,
    GreaterEqual,
    Greater,
    Equal,
    Distinct,
}

impl Relation {
    pub(crate) fn complement(self) -> Self {
        match self {
            Self::LessEqual => Self::Greater,
            Self::Less => Self::GreaterEqual,
            Self::GreaterEqual => Self::Less,
            Self::Greater => Self::LessEqual,
            Self::Equal => Self::Distinct,
            Self::Distinct => Self::Equal,
        }
    }

    fn flipped(self) -> Self {
        match self {
            Self::LessEqual => Self::GreaterEqual,
            Self::Less => Self::Greater,
            Self::GreaterEqual => Self::LessEqual,
            Self::Greater => Self::Less,
            Self::Equal | Self::Distinct => self,
        }
    }

    pub(crate) fn holds(self, left: &ExactRational, right: &ExactRational) -> bool {
        match self {
            Self::LessEqual => left <= right,
            Self::Less => left < right,
            Self::GreaterEqual => left >= right,
            Self::Greater => left > right,
            Self::Equal => left == right,
            Self::Distinct => left != right,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Expression {
    pub(crate) terms: Vec<(u32, ExactRational)>,
    pub(crate) constant: ExactRational,
}

impl Expression {
    pub(crate) fn zero() -> Self {
        Self {
            terms: Vec::new(),
            constant: rational(0),
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Normalized {
    pub(crate) terms: Vec<(u32, ExactRational)>,
    pub(crate) value: ExactRational,
    pub(crate) relation: Relation,
}

impl Normalized {
    pub(crate) fn complement(&self) -> Self {
        Self {
            relation: self.relation.complement(),
            ..self.clone()
        }
    }

    pub(crate) fn constant_truth(&self) -> Option<bool> {
        self.terms
            .is_empty()
            .then(|| self.relation.holds(&rational(0), &self.value))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NormalizeError {
    UnknownProblemVariable(u32),
}

/// Division by the first nonzero coefficient gives equivalent atoms one row key.
pub(crate) fn normalize(
    left: &Expression,
    relation: Relation,
    right: &Expression,
    problem_variables: u32,
) -> Result<Normalized, NormalizeError> {
    let mut terms = BTreeMap::<u32, ExactRational>::new();
    for (expression, negate) in [(left, false), (right, true)] {
        for (variable, coefficient) in &expression.terms {
            if *variable >= problem_variables {
                return Err(NormalizeError::UnknownProblemVariable(*variable));
            }
            let coefficient = if negate {
                coefficient.neg()
            } else {
                coefficient.clone()
            };
            let sum = terms
                .get(variable)
                .unwrap_or(&rational(0))
                .add(&coefficient);
            if sum == rational(0) {
                terms.remove(variable);
            } else {
                terms.insert(*variable, sum);
            }
        }
    }
    let mut value = right.constant.sub(&left.constant);
    let mut relation = relation;
    if let Some(divisor) = terms.values().next().cloned() {
        if divisor < rational(0) {
            relation = relation.flipped();
        }
        value = value
            .div(&divisor)
            .expect("the first retained coefficient is nonzero");
        for coefficient in terms.values_mut() {
            *coefficient = coefficient
                .div(&divisor)
                .expect("the first retained coefficient is nonzero");
        }
    }
    Ok(Normalized {
        terms: terms.into_iter().collect(),
        value,
        relation,
    })
}
