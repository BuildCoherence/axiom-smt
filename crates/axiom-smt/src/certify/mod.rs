#[allow(
    dead_code,
    reason = "The independent array evaluator is dormant until public array solving."
)]
pub(crate) mod array_eval;
#[allow(
    dead_code,
    reason = "The array finalizer seam is dormant until public array solving."
)]
pub(crate) mod array_handoff;
#[allow(dead_code, reason = "dormant: no command reaches the matcher yet")]
pub(crate) mod array_instances;
pub(crate) mod bitblast;
pub(crate) mod bitblast_canonical;
pub(crate) mod bitblast_compare;
pub(crate) mod bitblast_ops;
pub(crate) mod bitblast_reference;
mod bitblast_reference_cache;
pub(crate) mod bitblast_work;
pub(crate) mod bv_algebra;
pub(crate) mod bv_eval;
pub(crate) mod bv_rewrite;
pub(crate) mod bv_roots;
pub(crate) mod candidate;
mod checker;
mod conjunct;
#[allow(
    dead_code,
    unused_imports,
    reason = "The independent datatype evaluator has no production caller; only test builds reach it."
)]
pub(crate) mod dt_eval;
pub(crate) mod finite_domain_bv;
pub(crate) mod fp;
mod handoff;
mod hash;
pub(crate) mod integer_refutation;
#[allow(
    dead_code,
    reason = "The linear-arithmetic Farkas certificate checker is dormant until the exact simplex kernel."
)]
pub(crate) mod lra_farkas;
mod lrat;
pub(crate) mod qf_uf;
pub(crate) mod quantified;
pub(crate) mod quantified_eval;
#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
pub(crate) mod real_arithmetic;
#[allow(
    dead_code,
    reason = "The exact Real evaluator's first consumer is built in a later unit."
)]
pub(crate) mod real_eval;
pub(crate) mod real_relaxation;
pub(crate) mod real_rewrite;
#[allow(
    dead_code,
    reason = "Dormant regex membership kernel ahead of the original-string evaluator."
)]
pub(crate) mod regex_membership;
mod schema;
#[allow(
    dead_code,
    reason = "Dormant original-string evaluator and finalizer seam ahead of the public wiring."
)]
pub(crate) mod string_eval;
#[allow(
    dead_code,
    reason = "Dormant original-string evaluator and finalizer seam ahead of the public wiring."
)]
pub(crate) mod string_handoff;
#[allow(
    dead_code,
    reason = "Dormant string and integer kernels ahead of the original-string evaluator."
)]
pub(crate) mod strings;
mod symmetry;
pub(crate) mod ufla;
#[cfg(test)]
pub(crate) use checker::measured_validated_steps;
pub(crate) use checker::AcceptedFinal;

pub(crate) type CertificateCheckerDeclaration<'a> = checker::CertificateChecker<'a>;
pub(crate) type CertificateBuilderDeclaration = handoff::CertificateBuilder;

#[allow(unused_imports)]
pub(crate) use checker::CertificateChecker;
#[cfg(any(test, feature = "certify"))]
#[allow(unused_imports)]
pub(crate) use handoff::CertificateBuilder;
#[allow(unused_imports)]
pub(crate) use handoff::{
    CertificateSink, DisabledCertificateSink, TransientCertificateFailure,
    TransientCertificateSink, TransientEvidence, TransientPayload, TransientSite,
};
#[allow(unused_imports)]
pub(crate) use schema::{
    AcceptedClauseId, AcceptedStepId, AtomRef, BoundAssumption, CertificateError,
    CertificateIncomplete, CertificateOutcome, CertificateRule, CertificateStep, CheckBinding,
    CheckBindingError, Clause, DefinitionDirection, FreshAtomId, FreshTermId, InputOccurrence,
    Literal, OrbitRuleId, QfUfNode, QfUfOrbitBlockId, QfUfOrbitPermutationV1,
    QfUfOrbitRestrictionV1, QfUfOrderedStep, QfUfTerm, RewriteRuleId, SatClause, SatLiteral,
    ScopeId, StepId, TermRef, TheoryPayload, UnsatEvidenceLevel,
};

#[cfg(test)]
pub(crate) use schema::LratHint;

#[cfg(test)]
pub(crate) mod orbit_spellings;
#[cfg(test)]
pub(crate) use symmetry::tests::captured_canonical_identities;
#[cfg(test)]
mod quantified_table_tests;
#[cfg(test)]
mod quantified_tests;
#[cfg(test)]
pub(crate) mod regex_membership_reference;
#[cfg(test)]
mod regex_membership_selfcheck;
#[cfg(test)]
mod regex_membership_table_tests;
#[cfg(test)]
mod regex_membership_tests;
#[cfg(test)]
mod regex_membership_work_tests;
#[cfg(test)]
mod sat_tests;
#[cfg(test)]
mod string_eval_bound_tests;
#[cfg(test)]
mod string_eval_guard_tests;
#[cfg(test)]
mod string_eval_table_tests;
#[cfg(test)]
mod string_eval_tests;
#[cfg(test)]
mod string_handoff_tests;
#[cfg(test)]
mod strings_table_tests;
#[cfg(test)]
mod strings_tests;
#[cfg(test)]
mod unsat_tests;

pub use handoff::RetainedCertificateIssuer;

#[cfg(test)]
pub(crate) use symmetry::orbit_normal_verify_tests::orbit_canonical_forms;

pub(crate) mod uf_bv;

#[cfg(test)]
pub(crate) mod bitblast_replay;
