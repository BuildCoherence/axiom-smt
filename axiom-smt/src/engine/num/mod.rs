//! Exact univariate real arithmetic: square-free parts and decompositions,
//! signed Sturm sequences, distinct real-root counting under one half-open
//! endpoint convention, rational isolator generation, and refinement; the
//! validated real algebraic number, whose claim's isolation is proven and
//! whose sign and order are exact; and fraction-free elimination over the
//! sparse polynomial normal form by resultants and the discriminant. Every
//! decision is exact; no floating point
//! appears in this module. Not a stable interface.

mod resultants;
pub(crate) use resultants::resultant;
pub(crate) mod univariate;
pub(crate) mod value;

#[cfg(test)]
mod tests;
