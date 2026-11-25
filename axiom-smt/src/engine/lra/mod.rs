//! Exact bounded simplex over lexicographically ordered delta-rationals.

pub(crate) mod atoms;
mod delta;
pub(crate) mod tableau;

#[cfg(test)]
mod evidence_tests;
#[cfg(test)]
mod tests;
