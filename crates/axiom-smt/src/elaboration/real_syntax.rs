//! Exact arithmetic syntax, typed preparation, and checked script solving.
//!
//! Preparation builds typed graphs from reader nodes and a symbol environment.
//! Script solving binds original forms to checked ground arithmetic before publication.

mod applications;
mod atoms;
mod definitions;
mod difference;
mod heads;
mod literals;
mod model;
mod nonlinear_abstraction;
mod nonlinear_bounded;
mod prepare;
pub(crate) mod quantified;
mod summaries;

pub(crate) mod lowering;

#[cfg(test)]
mod tests_driver;
#[cfg(test)]
mod tests_values;

pub(crate) use model::*;
pub(crate) use prepare::*;

pub(crate) mod file_driver;
#[cfg(test)]
mod printing;
#[cfg(test)]
mod tests_integer;

#[cfg(test)]
mod tests_generated;

#[cfg(test)]
mod tests_integer_controls;

pub(crate) mod int_lowering;
pub(crate) mod script;
#[cfg(test)]
mod tests_real_regressions;
