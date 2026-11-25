//! Canonical affine atoms and a dormant literal-to-bound adapter.

#[cfg_attr(feature = "certify", allow(dead_code))]
mod difference;
pub(crate) mod normalize;
pub(crate) mod solver;
pub(crate) mod table;

pub(crate) use normalize::{normalize, Expression, Normalized, Relation};
pub(crate) use table::{AtomTable, Literal};

#[cfg(test)]
mod difference_tests;
#[cfg(test)]
pub(crate) mod loop_tests;
#[cfg(test)]
pub(crate) mod tests;
