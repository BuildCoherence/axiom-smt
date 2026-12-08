use std::collections::BTreeSet;

use super::{Canonical, RealArithmeticContext, RealArithmeticRefusal, RealBoundRecipe};
use crate::certify::lra_farkas::LraSide;
use crate::certify::real_eval::RealRational;

impl RealArithmeticContext {
    fn expected_sides(shape: &Canonical) -> Vec<(LraSide, bool)> {
        if shape.terms.is_empty() {
            // The exact value is canonical, so its parts move straight back
            // across without a decimal round trip.
            let value = RealRational::from_parts(
                shape.value.numerator().to_rug(),
                shape.value.denominator().to_rug(),
            );
            if shape.relation.holds(&super::zero(), &value) {
                return Vec::new();
            }
            return vec![match shape.relation {
                super::RealRelation::LessEqual => (LraSide::Upper, false),
                super::RealRelation::Less => (LraSide::Upper, true),
                super::RealRelation::GreaterEqual => (LraSide::Lower, false),
                super::RealRelation::Greater => (LraSide::Lower, true),
                super::RealRelation::Equal => (
                    if value < super::zero() {
                        LraSide::Upper
                    } else {
                        LraSide::Lower
                    },
                    false,
                ),
                super::RealRelation::Distinct => (LraSide::Upper, true),
            }];
        }
        match shape.relation {
            super::RealRelation::LessEqual => vec![(LraSide::Upper, false)],
            super::RealRelation::Less => vec![(LraSide::Upper, true)],
            super::RealRelation::GreaterEqual => vec![(LraSide::Lower, false)],
            super::RealRelation::Greater => vec![(LraSide::Lower, true)],
            super::RealRelation::Equal => vec![(LraSide::Lower, false), (LraSide::Upper, false)],
            super::RealRelation::Distinct => Vec::new(),
        }
    }

    pub(crate) fn check_bound_recipe(
        &mut self,
        recipe: &RealBoundRecipe,
    ) -> Result<(), RealArithmeticRefusal> {
        self.control
            .poll()
            .map_err(RealArithmeticRefusal::Stopped)?;
        let shape = self.bound_canonical(recipe.source, recipe.literal)?;
        let shape = match self.matching_recipe(recipe, &shape) {
            Ok(()) => shape,
            Err(error) => {
                // A literal bound as an integer atom may instead state the integer rounding of its shape, which only
                // its checked integer form supplies: over the form's integer variables and integer coefficients, the
                // complement of `a.x <= k` is `a.x >= k + 1`.
                if !self
                    .integer_entries(recipe.source)
                    .iter()
                    .any(|(bound, _)| bound.variable == recipe.literal.variable)
                {
                    return Err(error);
                }
                let rounded = super::integer::table_canonical(
                    &self.integer_shape(recipe.source, recipe.literal)?,
                );
                if rounded == shape {
                    return Err(error);
                }
                self.matching_recipe(recipe, &rounded).map_err(|_| error)?;
                rounded
            }
        };
        if let Some(row) = recipe.row {
            self.rows.insert(row, shape.terms);
        }
        for bound in &recipe.bounds {
            self.checked_bounds.insert(bound.tag, bound.clone());
        }
        Ok(())
    }

    /// Whether `recipe` states exactly the bounds of `shape`, consistent with the rows and bounds already checked.
    fn matching_recipe(
        &self,
        recipe: &RealBoundRecipe,
        shape: &super::Canonical,
    ) -> Result<(), RealArithmeticRefusal> {
        let expected = Self::expected_sides(shape);
        if expected.len() != recipe.bounds.len() {
            return Err(RealArithmeticRefusal::BoundRecipeMismatch);
        }
        if shape.terms.is_empty() != recipe.row.is_none() {
            return Err(RealArithmeticRefusal::RowMismatch);
        }
        if let Some(row) = recipe.row {
            if shape.terms.len() == 1 {
                if row != shape.terms[0].0 {
                    return Err(RealArithmeticRefusal::RowMismatch);
                }
            } else if row < self.problem_variables {
                return Err(RealArithmeticRefusal::RowMismatch);
            }
            if self
                .rows
                .get(&row)
                .is_some_and(|terms| *terms != shape.terms)
            {
                return Err(RealArithmeticRefusal::RowMismatch);
            }
        }
        let mut tags = BTreeSet::new();
        for (bound, &(side, strict)) in recipe.bounds.iter().zip(&expected) {
            if bound.source != recipe.source
                || bound.literal != recipe.literal
                || bound.variable != recipe.row
                || bound.terms != shape.terms
                || bound.value != shape.value
                || bound.side != side
                || bound.strict != strict
                || !tags.insert(bound.tag)
            {
                return Err(RealArithmeticRefusal::BoundRecipeMismatch);
            }
            if self
                .checked_bounds
                .get(&bound.tag)
                .is_some_and(|held| held != bound)
            {
                return Err(RealArithmeticRefusal::BoundChanged(bound.tag));
            }
        }
        Ok(())
    }
}
