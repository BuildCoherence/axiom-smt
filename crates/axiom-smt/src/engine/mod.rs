//! CDCL(T) engine for the default (non-proof) check path.
//!
//! Dense literals, a CDCL core that owns one [`Theory`], and theory solvers that
//! explain their propagations lazily. Not a stable interface.

#[allow(
    dead_code,
    reason = "Internal construction and comparison entry points support production-path fixtures."
)]
pub(crate) mod aig;
#[allow(
    dead_code,
    reason = "Dormant array admission ahead of the eager reduction consumer."
)]
pub(crate) mod array;
pub(crate) mod artifact;
#[allow(
    dead_code,
    reason = "Internal construction and comparison entry points support production-path fixtures."
)]
pub(crate) mod bitblast;
pub(crate) mod bv_binding;
#[allow(
    dead_code,
    reason = "Internal construction and comparison entry points support production-path fixtures."
)]
pub(crate) mod bv_compose;
pub(crate) mod bv_local_search;
#[allow(
    dead_code,
    reason = "Internal construction and comparison entry points support production-path fixtures."
)]
pub(crate) mod bv_preprocess;
pub(crate) mod bv_query;
pub(crate) mod dag;
pub(crate) mod encode;
pub(crate) mod uf_bv;
#[allow(
    unused_imports,
    reason = "The private extraction consumer is built later."
)]
pub(crate) use encode::unsat_core;
pub(crate) mod eq_learn;
pub mod euf;
pub(crate) mod fp;
pub mod hash;
pub(crate) mod ir;
pub(crate) mod list_colouring;
pub mod lit;
#[allow(
    dead_code,
    reason = "Dormant exact simplex ahead of the arithmetic atom layer."
)]
#[deny(
    clippy::as_conversions,
    clippy::disallowed_types,
    clippy::float_arithmetic,
    reason = "The simplex kernel is exact: no casts and no floating point."
)]
pub(crate) mod lra;
#[allow(
    dead_code,
    reason = "Dormant checked NFA builder and source constructors ahead of the regular-language operations."
)]
pub(crate) mod nfa;
pub(crate) mod normal;
#[allow(
    dead_code,
    reason = "The univariate real-root kernel's first consumer is built in a later unit."
)]
pub(crate) mod num;
pub(crate) mod owned;
pub(crate) mod quantified;
pub(crate) mod reconstruct;
pub mod sat;
pub mod search_trace;
#[allow(
    dead_code,
    reason = "The script route calls the strings driver; other parts of the string kernels have no product caller yet."
)]
pub(crate) mod strings;
pub(crate) mod symmetry;
pub mod theory;
#[cfg(feature = "two-worker")]
pub(crate) mod worker;

pub use lit::{LBool, Lit, Var};
pub use theory::{FinalCheck, Theory, TheoryCtx, TheoryRequests};

#[cfg(test)]
pub(crate) mod recompute_switch;

#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
pub(crate) mod datatype;
