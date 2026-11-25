//! The planted breakages' scale construction: test side, never on the
//! faithful path.

use super::{Builder, Failure, Refusal};
use crate::engine::ir::{IrId, RealError};
use crate::exact::ExactRational;

impl Builder<'_> {
    /// The exact value of a constant engine node; `Err` means the node is not a
    /// real constant.
    pub(super) fn constant_of(&self, node: IrId) -> Result<ExactRational, ()> {
        self.arena.real_constant(node).map_err(|_| ())
    }

    /// The inverted scale factor: p/q stored as q/p (the planted breakage);
    /// the zero factor keeps its factor, still broken elsewhere.
    pub(super) fn inverted_factor(factor: &ExactRational) -> ExactRational {
        ExactRational::new(factor.denominator(), factor.numerator())
            .unwrap_or_else(|_| factor.clone())
    }

    pub(super) fn broken_pair_product(&mut self, left: IrId, right: IrId) -> Result<IrId, Failure> {
        // The inverted-scale breakage: the lowering scales itself, with the
        // factor inverted.
        match (self.constant_of(left), self.constant_of(right)) {
            (Ok(l), Ok(r)) => {
                self.take()?;
                Ok(self.arena.intern_real_constant(self.real_sort, l.mul(&r))?)
            }
            (Ok(factor), Err(())) => {
                self.take()?;
                Ok(self
                    .arena
                    .intern_real_scale(right, Self::inverted_factor(&factor))?)
            }
            (Err(()), Ok(factor)) => {
                self.take()?;
                Ok(self
                    .arena
                    .intern_real_scale(left, Self::inverted_factor(&factor))?)
            }
            (Err(()), Err(())) => Err(Failure::Refused(Refusal::Engine(RealError::NonLinear))),
        }
    }
}
