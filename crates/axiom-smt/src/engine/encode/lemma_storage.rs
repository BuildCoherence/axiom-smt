//! What a checking sink keeps beside its checker for a peer check of the same query.

use crate::certify::{CertificateRule, SatLiteral};

use super::super::ir::AtomId;
use super::super::lit::Lit;
use super::super::symmetry::MemberOrder;
#[cfg(any(test, feature = "certify", feature = "proofs"))]
use super::{
    super::sat::{certificate::ProofPolicy, SolveResult, Solver},
    super::theory::{TheoryHub, UfOnly},
    CheckingCertificate,
};

/// The unit storage shares nothing, and every hook on it compiles to nothing.
pub(super) trait LemmaStorage: Default + Send + 'static {
    /// True for a storage that shares theory lemmas: its owner reports atom registrations and
    /// searches through `search`.
    const SHARES_LEMMAS: bool = false;
    /// Record the atom the encoder registered on a literal.
    fn registered_atom(&mut self, _atom: AtomId, _literal: Lit) {}
    /// Hold the theory lemma of a rule about to be submitted; `_clause` is its raw clause.
    fn offer_theory_lemma(&mut self, _clause: &[SatLiteral], _rule: &CertificateRule) {}
    /// Release the held theory lemma: the checker accepted its rule.
    fn accept_theory_lemma(&mut self) {}
    /// Search a check whose sink owns this storage, taking the peer's lemmas in between two
    /// slices of the search. Called only for a storage that shares lemmas.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn search<P: ProofPolicy>(
        solver: &mut Solver<TheoryHub<UfOnly>, CheckingCertificate<'_, P, Self>>,
        assumptions: &[Lit],
        stop: &mut dyn FnMut() -> bool,
    ) -> SolveResult {
        solver.solve(assumptions, stop)
    }
    /// The order in which the owner's check takes the members of an orbit.
    fn member_order(&self) -> MemberOrder {
        MemberOrder::Ascending
    }
}

impl LemmaStorage for () {}
