use std::collections::BTreeMap;

use crate::exact::ExactRational;

use super::super::delta::rational;
use super::super::tableau::{self, Side, Simplex};
use super::normalize::NormalizeError;
use super::{normalize, Expression, Normalized, Relation};

type NormalizedParts<'a> = (&'a [(u32, ExactRational)], Relation, &'a ExactRational);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Literal(pub(crate) u32);

impl Literal {
    pub(crate) fn atom(self) -> u32 {
        self.0 / 2
    }
    pub(crate) fn positive(self) -> bool {
        self.0.is_multiple_of(2)
    }
    pub(crate) fn complement(self) -> Self {
        Self(self.0 ^ 1)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TableError {
    Normalize(NormalizeError),
    Kernel(tableau::Error),
    Capacity,
    UnknownAtom(u32),
    NonCanonicalForm,
    ConstantHasNoRow,
    RowsSealed,
}

impl From<tableau::Error> for TableError {
    fn from(error: tableau::Error) -> Self {
        Self::Kernel(error)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Bound {
    pub(crate) tag: u32,
    pub(crate) literal: Literal,
    pub(crate) variable: Option<u32>,
    pub(crate) terms: Vec<(u32, ExactRational)>,
    pub(crate) side: Side,
    pub(crate) value: ExactRational,
    pub(crate) strict: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum Recipe {
    Bounds(Vec<u32>),
    Disequality(Normalized),
    Constant {
        truth: bool,
        contradiction: Option<u32>,
    },
}

#[derive(Clone, Debug)]
struct Atom {
    normalized: Normalized,
    positive: Recipe,
    negative: Recipe,
}

#[derive(Clone, Debug)]
pub(crate) struct AtomTable {
    pub(super) kernel: Simplex,
    problem_variables: u32,
    rows: BTreeMap<Vec<(u32, ExactRational)>, u32>,
    atoms: Vec<Atom>,
    interned: BTreeMap<Normalized, Literal>,
    bounds: Vec<Bound>,
    sealed: bool,
    /// Every problem variable is an integer: inequality bounds are stored as their integer rounding.
    integer_rows: bool,
}

fn index(number: u32) -> usize {
    usize::try_from(number).expect("local identifiers fit the platform index")
}

impl AtomTable {
    pub(crate) fn new(problem_variables: u32) -> Result<Self, TableError> {
        let mut kernel = Simplex::new();
        for expected in 0..problem_variables {
            let allocated = kernel.new_variable()?;
            debug_assert_eq!(allocated, expected);
        }
        Ok(Self {
            kernel,
            problem_variables,
            rows: BTreeMap::new(),
            atoms: Vec::new(),
            interned: BTreeMap::new(),
            bounds: Vec::new(),
            integer_rows: false,
            sealed: false,
        })
    }

    pub(crate) fn problem_variables(&self) -> u32 {
        self.problem_variables
    }
    pub(crate) fn atom_count(&self) -> usize {
        self.atoms.len()
    }
    pub(crate) fn row_count(&self) -> usize {
        self.rows.len()
    }
    /// Whether some atom states or denies an equality.
    pub(crate) fn has_equality_atoms(&self) -> bool {
        self.atoms.iter().any(|atom| {
            [&atom.positive, &atom.negative].into_iter().any(|recipe| {
                matches!(recipe, Recipe::Disequality(_))
                    || matches!(recipe, Recipe::Bounds(tags) if tags.len() > 1)
            })
        })
    }

    pub(crate) fn bound_count(&self) -> usize {
        self.bounds.len()
    }
    pub(crate) fn unseal_rows(&mut self) {
        self.sealed = false;
    }
    pub(crate) fn seal_rows(&mut self) {
        self.sealed = true;
    }

    #[cfg_attr(feature = "certify", allow(dead_code))]
    pub(super) fn is_difference(
        &self,
        control: &crate::check_control::CheckControl,
    ) -> Result<bool, crate::check_control::StopReason> {
        for terms in self.rows.keys() {
            control.poll()?;
            if terms.len() != 2
                || terms
                    .get(1)
                    .is_some_and(|(_, coefficient)| *coefficient != rational(-1))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn intern(
        &mut self,
        left: &Expression,
        relation: Relation,
        right: &Expression,
    ) -> Result<Literal, TableError> {
        let normalized = normalize(left, relation, right, self.problem_variables)
            .map_err(TableError::Normalize)?;
        self.intern_normalized(normalized)
    }

    fn validate(&self, normalized: &Normalized) -> Result<(), TableError> {
        let mut previous = None;
        for (variable, coefficient) in &normalized.terms {
            if *variable >= self.problem_variables
                || *coefficient == rational(0)
                || previous.is_some_and(|old| old >= *variable)
            {
                return Err(TableError::NonCanonicalForm);
            }
            previous = Some(*variable);
        }
        if normalized
            .terms
            .first()
            .is_some_and(|(_, coefficient)| *coefficient != rational(1))
        {
            return Err(TableError::NonCanonicalForm);
        }
        Ok(())
    }

    pub(crate) fn row_for(&mut self, normalized: &Normalized) -> Result<u32, TableError> {
        self.validate(normalized)?;
        if normalized.terms.is_empty() {
            return Err(TableError::ConstantHasNoRow);
        }
        if normalized.terms.len() == 1 {
            return Ok(normalized.terms[0].0);
        }
        if let Some(variable) = self.rows.get(&normalized.terms) {
            return Ok(*variable);
        }
        if self.sealed {
            return Err(TableError::RowsSealed);
        }
        let variable = self.kernel.new_row(normalized.terms.clone())?;
        self.rows.insert(normalized.terms.clone(), variable);
        Ok(variable)
    }

    fn add_bound(
        &mut self,
        literal: Literal,
        normalized: &Normalized,
        variable: Option<u32>,
        side: Side,
        strict: bool,
    ) -> Result<u32, TableError> {
        let (value, strict) = match self.integer_rounding(normalized, side, strict) {
            Some(value) => (value, false),
            None => (normalized.value.clone(), strict),
        };
        let tag = u32::try_from(self.bounds.len()).map_err(|_| TableError::Capacity)?;
        self.bounds.push(Bound {
            tag,
            literal,
            variable,
            terms: normalized.terms.clone(),
            side,
            value,
            strict,
        });
        Ok(tag)
    }

    /// Stores every later inequality bound as its integer rounding; the caller states that every problem
    /// variable is an integer.
    pub(crate) fn round_integer_bounds(&mut self) {
        self.integer_rows = true;
    }

    /// Whether inequality bounds are stored as their integer rounding.
    #[cfg(test)]
    pub(crate) fn rounds_integer_bounds(&self) -> bool {
        self.integer_rows
    }

    /// The integer rounding of an inequality bound on a row over integer variables. The row scaled by `scale`
    /// is its primitive integer form, which takes integer values, so `row < v` is `row <= (ceil(v * scale) - 1) /
    /// scale`, `row <= v` is `row <= floor(v * scale) / scale`, and the lower sides mirror them.
    fn integer_rounding(
        &self,
        normalized: &Normalized,
        side: Side,
        strict: bool,
    ) -> Option<ExactRational> {
        if !self.integer_rows
            || normalized.terms.is_empty()
            || !matches!(
                normalized.relation,
                Relation::Less | Relation::LessEqual | Relation::Greater | Relation::GreaterEqual
            )
        {
            return None;
        }
        let mut denominators = rug::Integer::from(1);
        for (_, coefficient) in &normalized.terms {
            denominators.lcm_mut(coefficient.to_rug().denom());
        }
        let mut divisor = rug::Integer::new();
        for (_, coefficient) in &normalized.terms {
            let scaled = coefficient.to_rug() * &denominators;
            divisor.gcd_mut(scaled.numer());
        }
        let scale = denominators / divisor;
        let value = normalized.value.to_rug() * &scale;
        let floor = value.clone().floor().numer().clone();
        let ceil = value.ceil().numer().clone();
        let rounded = match (side, strict) {
            (Side::Upper, true) => ceil - 1,
            (Side::Upper, false) => floor,
            (Side::Lower, true) => floor + 1,
            (Side::Lower, false) => ceil,
        };
        Some(ExactRational::from_rug(rug::Rational::from((
            rounded, scale,
        ))))
    }

    fn constant_recipe(
        &mut self,
        literal: Literal,
        normalized: &Normalized,
    ) -> Result<Recipe, TableError> {
        let truth = normalized.constant_truth().expect("constant form");
        if truth {
            return Ok(Recipe::Constant {
                truth,
                contradiction: None,
            });
        }
        let (side, strict) = match normalized.relation {
            Relation::LessEqual => (Side::Upper, false),
            Relation::Less => (Side::Upper, true),
            Relation::GreaterEqual => (Side::Lower, false),
            Relation::Greater => (Side::Lower, true),
            Relation::Equal => (
                if normalized.value < rational(0) {
                    Side::Upper
                } else {
                    Side::Lower
                },
                false,
            ),
            Relation::Distinct => {
                // A false constant disequality has the contradictory strict bound 0 < 0.
                (Side::Upper, true)
            }
        };
        let tag = self.add_bound(literal, normalized, None, side, strict)?;
        Ok(Recipe::Constant {
            truth,
            contradiction: Some(tag),
        })
    }

    fn recipe(
        &mut self,
        literal: Literal,
        normalized: &Normalized,
        variable: u32,
    ) -> Result<Recipe, TableError> {
        let bound = |table: &mut Self, side, strict| {
            table.add_bound(literal, normalized, Some(variable), side, strict)
        };
        Ok(match normalized.relation {
            Relation::LessEqual => Recipe::Bounds(vec![bound(self, Side::Upper, false)?]),
            Relation::Less => Recipe::Bounds(vec![bound(self, Side::Upper, true)?]),
            Relation::GreaterEqual => Recipe::Bounds(vec![bound(self, Side::Lower, false)?]),
            Relation::Greater => Recipe::Bounds(vec![bound(self, Side::Lower, true)?]),
            Relation::Equal => Recipe::Bounds(vec![
                bound(self, Side::Lower, false)?,
                bound(self, Side::Upper, false)?,
            ]),
            Relation::Distinct => Recipe::Disequality(normalized.clone()),
        })
    }

    pub(crate) fn intern_normalized(
        &mut self,
        mut normalized: Normalized,
    ) -> Result<Literal, TableError> {
        self.validate(&normalized)?;
        let negative = matches!(
            normalized.relation,
            Relation::Greater | Relation::GreaterEqual | Relation::Distinct
        );
        if negative {
            normalized = normalized.complement();
        }
        if let Some(literal) = self.interned.get(&normalized) {
            return Ok(if negative {
                literal.complement()
            } else {
                *literal
            });
        }
        let atom = u32::try_from(self.atoms.len()).map_err(|_| TableError::Capacity)?;
        let literal = Literal(atom.checked_mul(2).ok_or(TableError::Capacity)?);
        let complement = normalized.complement();
        let (positive, negative_recipe) = if normalized.terms.is_empty() {
            (
                self.constant_recipe(literal, &normalized)?,
                self.constant_recipe(literal.complement(), &complement)?,
            )
        } else {
            let variable = self.row_for(&normalized)?;
            (
                self.recipe(literal, &normalized, variable)?,
                self.recipe(literal.complement(), &complement, variable)?,
            )
        };
        self.atoms.push(Atom {
            normalized: normalized.clone(),
            positive,
            negative: negative_recipe,
        });
        self.interned.insert(normalized, literal);
        Ok(if negative {
            literal.complement()
        } else {
            literal
        })
    }

    /// The atom form of `literal`: its terms and value, which both polarities share; the relation is the positive
    /// literal's.
    pub(super) fn atom_normalized(&self, literal: Literal) -> Result<&Normalized, TableError> {
        Ok(&self
            .atoms
            .get(index(literal.atom()))
            .ok_or(TableError::UnknownAtom(literal.atom()))?
            .normalized)
    }

    /// Borrows a literal's terms and value with its polarity-adjusted relation.
    pub(crate) fn normalized_parts(
        &self,
        literal: Literal,
    ) -> Result<NormalizedParts<'_>, TableError> {
        let atom = self.atom_normalized(literal)?;
        let relation = if literal.positive() {
            atom.relation
        } else {
            atom.relation.complement()
        };
        Ok((&atom.terms, relation, &atom.value))
    }

    pub(crate) fn normalized(&self, literal: Literal) -> Result<Normalized, TableError> {
        let atom = self
            .atoms
            .get(index(literal.atom()))
            .ok_or(TableError::UnknownAtom(literal.atom()))?;
        Ok(if literal.positive() {
            atom.normalized.clone()
        } else {
            atom.normalized.complement()
        })
    }

    /// The bound tags `literal` asserts, when its recipe is a list of bounds.
    pub(crate) fn literal_bounds(&self, literal: Literal) -> Option<&[u32]> {
        match self.recipe_for(literal).ok()? {
            Recipe::Bounds(tags) => Some(tags),
            _ => None,
        }
    }

    pub(super) fn recipe_for(&self, literal: Literal) -> Result<&Recipe, TableError> {
        let atom = self
            .atoms
            .get(index(literal.atom()))
            .ok_or(TableError::UnknownAtom(literal.atom()))?;
        Ok(if literal.positive() {
            &atom.positive
        } else {
            &atom.negative
        })
    }

    pub(crate) fn bound(&self, tag: u32) -> Option<&Bound> {
        self.bounds.get(index(tag))
    }

    /// The simplex tableau over the table's rows, for reading cuts off it.
    pub(crate) fn tableau(&self) -> &Simplex {
        &self.kernel
    }

    pub(super) fn split(&mut self, normalized: &Normalized) -> Result<Vec<Literal>, TableError> {
        let mut strict = normalized.clone();
        strict.relation = Relation::Less;
        let below = self.intern_normalized(strict.clone())?;
        strict.relation = Relation::Greater;
        let above = self.intern_normalized(strict)?;
        let mut equality = normalized.clone();
        equality.relation = Relation::Equal;
        let equal = self.intern_normalized(equality)?;
        Ok(vec![below, above, equal])
    }
}
