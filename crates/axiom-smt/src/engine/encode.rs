//! Translation between a prepared query and the CDCL(T) engine.
//!
//! Boolean structure becomes clauses with polarity-aware (Plaisted–Greenbaum)
//! definitions; uninterpreted-sort terms become e-graph nodes and their
//! equalities theory atoms. A Boolean term whose truth value is observed from
//! both sides (an argument of an uninterpreted function, an `ite` condition, an
//! operand of `xor` or Boolean `=`, an assumption) is defined in both
//! directions, so its literal equals its value in every model.

use std::time::{Duration, Instant};

mod core_support;

#[cfg(test)]
mod provenance_cost_tests;

use crate::certify::{
    AcceptedClauseId, AcceptedStepId, BoundAssumption,
    CertificateBuilderDeclaration as CertificateBuilder,
    CertificateCheckerDeclaration as CertificateChecker, CertificateOutcome, CertificateRule,
    RewriteRuleId, SatClause, SatLiteral, ScopeId, UnsatEvidenceLevel,
};
use crate::certify::{
    DefinitionDirection, DisabledCertificateSink, InputOccurrence, TermRef,
    TransientCertificateSink,
};
use crate::check_control::{CheckControl, StopReason};
use crate::query::{IrInputOrigin, QuerySnapshot};
use crate::term::{Declaration, Operator};

use super::artifact::{
    ArtifactId, ArtifactIdMap, ArtifactMeta, CheckedArtifactLedger, PassDiscipline, ProvenanceSet,
    ScopeToken, ValidityContext,
};
use super::dag::Dag;
use super::eq_learn;
use super::euf::{EufStats, FuncId, NodeId};
use super::hash::FxHashMap;
use super::ir::{AtomId, AtomKind, IrId};
use super::lit::{LBool, Lit, Var};
use super::normal::{self, RewriteIdentity};
use super::owned::{EncodedEquality, OwnedEngine};
use super::reconstruct::{
    AnswerSlotId, BooleanDefinition, EngineCandidate, FreshIteDefinition, ReconstructionLog,
};
use super::sat;
use super::sat::{SolveResult, SolveUnknown, Solver, SolverStats};
use super::symmetry::{self, SymmetryBudget};
use super::theory::{ENodeRole, PluginId, TheoryHub, TheoryValueKind, UfOnly};

/// Result of running the engine on one query.
pub(crate) enum EngineAnswer<F = std::convert::Infallible> {
    Sat(EngineCandidate),
    Unsat(CheckedArtifactLedger),
    Rejected(super::artifact::ArtifactError),
    Stopped(StopReason),
    Incomplete,
    CertificateFailure(F),
}

#[cfg(test)]
impl<F> EngineAnswer<F> {
    #[inline(always)]
    pub(crate) fn without_certificate(self) -> Result<EngineAnswer, F> {
        Ok(match self {
            Self::Sat(candidate) => EngineAnswer::Sat(candidate),
            Self::Unsat(artifacts) => EngineAnswer::Unsat(artifacts),
            Self::Rejected(error) => EngineAnswer::Rejected(error),
            Self::Stopped(reason) => EngineAnswer::Stopped(reason),
            Self::Incomplete => EngineAnswer::Incomplete,
            Self::CertificateFailure(error) => return Err(error),
        })
    }
}

/// Pass times and sizes of one engine run; a pass skipped by a stop stays zero.
#[derive(Clone, Debug, Default)]
pub(crate) struct EngineStats {
    pub(crate) dag_time: Duration,
    pub(crate) encode_time: Duration,
    pub(crate) symmetry_time: Duration,
    pub(crate) eq_learn_time: Duration,
    pub(crate) search_time: Duration,
    /// Reading every DAG term's value out of a SAT model.
    pub(crate) model_time: Duration,
    pub(crate) dag_nodes: u64,
    pub(crate) vars: u64,
    /// Clauses given to the SAT solver before search, before its root-level simplification.
    pub(crate) clauses: u64,
    pub(crate) symmetry_clauses: u64,
    pub(crate) learned_equalities: u64,
    pub(crate) sat: SolverStats,
    pub(crate) euf: EufStats,
}

pub(super) const POS: u8 = 1;
pub(super) const NEG: u8 = 2;
pub(super) const BOTH: u8 = POS | NEG;
const POLL_INTERVAL: usize = 1 << 12;
const NO_LIT: Lit = Lit(u32::MAX);
const NO_NODE: NodeId = NodeId(u32::MAX);

struct FreshBoolean {
    operator: Operator,
    arguments: Box<[TermRef]>,
}

struct DefaultDefinition<'a> {
    term: TermRef,
    lit: Lit,
    auxiliaries: &'a [(Lit, TermRef)],
    direction: DefinitionDirection,
    clauses: &'a mut Vec<Vec<Lit>>,
}

trait CertificateEmission: super::sat::certificate::ConsumptionSink + Sized {
    const ENABLED: bool;
    const RECORD_BASE: bool = false;
    const SEARCH: Search<Self> = Solver::solve;
    fn registered_atom(&mut self, _atom: AtomId, _kind: AtomKind, _lit: Lit) {}
    const GUARDS: bool = false;

    fn insert_emission<T: super::theory::Theory>(
        solver: &mut Solver<T, Self>,
        _snapshot: &QuerySnapshot,
        literals: &[Lit],
        artifact: ArtifactId,
    ) -> Result<bool, Self::Error>
    where
        Self: Sized,
    {
        solver
            .add_clause_with_artifact(literals, artifact)
            .map_err(Into::into)
    }

    fn local_truth(
        &mut self,
        _snapshot: &QuerySnapshot,
        _lit: Lit,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }

    fn original_root(
        &mut self,
        _snapshot: &QuerySnapshot,
        _occurrence: InputOccurrence,
        _term: crate::term::Term,
        _clause: &mut Vec<Lit>,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }

    fn lowered_root(
        &mut self,
        _snapshot: &QuerySnapshot,
        _occurrence: InputOccurrence,
        _clauses: &mut Vec<Vec<Lit>>,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }
    fn rewrite(
        &mut self,
        _snapshot: &QuerySnapshot,
        _dag: &Dag,
        _id: u32,
        _identity: RewriteIdentity,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }

    fn fresh_boolean(
        &mut self,
        _snapshot: &QuerySnapshot,
        _definition: FreshBoolean,
    ) -> Option<TermRef> {
        None
    }
    fn atom(&mut self, _term: TermRef, _lit: Lit) -> bool {
        true
    }
    fn literal_term(&mut self, _snapshot: &QuerySnapshot, _lit: Lit) -> Option<TermRef> {
        None
    }
    fn reflexive_equality(&mut self, _left: TermRef, _right: TermRef, _lit: Lit) -> bool {
        true
    }
    fn default_definition(
        &mut self,
        _snapshot: &QuerySnapshot,
        _definition: DefaultDefinition<'_>,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }
    fn equality_literal(&self, _left: TermRef, _right: TermRef) -> Option<Lit> {
        None
    }
    fn equality_alias(&mut self, _left: TermRef, _right: TermRef, _lit: Lit) -> bool {
        true
    }
    fn remember_equality(&mut self, _left: TermRef, _right: TermRef, _lit: Lit) -> bool {
        true
    }
    fn alias(&mut self, _term: TermRef, _lit: Lit) -> bool {
        true
    }
    fn term_ite(
        &mut self,
        _snapshot: &QuerySnapshot,
        _term: TermRef,
        _clauses: &mut Vec<Vec<Lit>>,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }
    fn proxy_alias(
        &mut self,
        _snapshot: &QuerySnapshot,
        _term: TermRef,
        _lit: Lit,
        _source: Lit,
        _clauses: &mut Vec<Vec<Lit>>,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }
    fn before_clause(
        &mut self,
        _clause: &[Lit],
        _source: ClauseSource,
        _artifact: ArtifactId,
    ) -> bool {
        true
    }
    #[cfg(test)]
    fn insertion_clause(&self, _clause: &[Lit]) -> Option<Vec<Lit>> {
        None
    }
    #[cfg(test)]
    fn emitted_step_count(&self) -> Option<u32> {
        None
    }
    fn ready_for_search(&self) -> bool {
        !Self::ENABLED
    }
    fn failed(&self) -> bool {
        false
    }
    fn reject(&mut self) {}

    fn implied_equality(
        &mut self,
        _snapshot: &QuerySnapshot,
        _dag: &Dag,
        _left: u32,
        _right: u32,
        _lit: Lit,
        _metadata: &ArtifactMeta,
    ) -> bool {
        true
    }
    const MEMBER_ORDER: fn(&Self) -> symmetry::MemberOrder = |_| symmetry::MemberOrder::Ascending;
    fn symmetry_available(
        &self,
        _snapshot: &QuerySnapshot,
        _dag: &Dag,
        _witnesses: &[Option<symmetry::OrbitRestriction>],
    ) -> bool {
        false
    }

    fn symmetry_clause(
        &mut self,
        _snapshot: &QuerySnapshot,
        _dag: &Dag,
        _witness: &symmetry::OrbitRestriction,
        _pairs: &[(u32, u32)],
        _clause: &[Lit],
    ) -> bool {
        false
    }

    fn symmetry_failure(&self) -> Option<Self::Failure> {
        None
    }

    fn final_conflict(&mut self) -> bool {
        true
    }
}

impl CertificateEmission for DisabledCertificateSink {
    const ENABLED: bool = false;
}

impl CertificateEmission for DeferredJoinSink {
    const ENABLED: bool = false;
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(not(feature = "certify"), expect(dead_code))]
pub(crate) struct CertificateCensus {
    pub(crate) sources: u8,
    pub(crate) rewrites: u64,
    pub(crate) operators: u16,
    pub(crate) transient_sites: u16,
    pub(crate) roots: usize,
    pub(crate) lowered_roots: usize,
    pub(crate) aliases: usize,
    pub(crate) final_conflicts: usize,
}

/// The checker's counts at the count guard's marks: emitted steps when the search starts and when
/// it returns, and emitted steps and ordered checks when the answer is finished.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CheckerMarks {
    pub(crate) search_start: Option<u32>,
    pub(crate) search_end: Option<u32>,
    pub(crate) finish: Option<(u32, usize)>,
}

#[cfg(test)]
pub(crate) fn take_checker_marks_for_test() -> CheckerMarks {
    CHECKER_MARKS.take()
}

#[cfg(test)]
thread_local! {
    static CHECKER_MARKS: std::cell::Cell<CheckerMarks> = const {
        std::cell::Cell::new(CheckerMarks { search_start: None, search_end: None, finish: None })
    };
    static CERTIFICATE_CENSUS: std::cell::Cell<CertificateCensus> = const {
        std::cell::Cell::new(CertificateCensus {
            sources: 0, rewrites: 0, operators: 0, transient_sites: 0,
            roots: 0, lowered_roots: 0, aliases: 0, final_conflicts: 0,
        })
    };
    static CERTIFICATE_FAULT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

#[cfg(all(test, feature = "certify"))]
pub(crate) fn certificate_census() -> CertificateCensus {
    CERTIFICATE_CENSUS.get()
}

#[cfg(test)]
pub(crate) fn set_certificate_fault(site: &'static str) {
    CERTIFICATE_FAULT.set(Some(site));
}

#[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
fn certificate_fault(site: &'static str) -> bool {
    #[cfg(test)]
    if CERTIFICATE_FAULT.get() == Some(site) {
        CERTIFICATE_FAULT.set(None);
        return true;
    }
    #[cfg(all(feature = "certify", feature = "test-panic-injection"))]
    return crate::panic_injection::certificate_fault(site);
    #[cfg(not(all(feature = "certify", feature = "test-panic-injection")))]
    false
}

#[cfg(test)]
fn operator_bit(operator: Operator) -> u16 {
    1 << match operator {
        Operator::BitVector(_) => 10,
        Operator::BoolConst(_) => 0,
        Operator::Apply(_) => 1,
        Operator::Equal => 2,
        Operator::Distinct => 3,
        Operator::Not => 4,
        Operator::And => 5,
        Operator::Or => 6,
        Operator::Implies => 7,
        Operator::Xor => 8,
        Operator::Ite => 9,
    }
}

macro_rules! checking_certificate_struct {
    ($($body:tt)*) => {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        struct CheckingCertificate<'a, P: sat::certificate::ProofPolicy = sat::certificate::NoLrat, S: LemmaStorage = ()> { $($body)* }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        struct CheckingCertificate<'a, S: LemmaStorage = ()> { $($body)* }
    };
}

macro_rules! checking_certificate_drop {
    ($($body:tt)*) => {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        impl<P: sat::certificate::ProofPolicy, S: LemmaStorage> Drop for CheckingCertificate<'_, P, S> { $($body)* }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        impl<S: LemmaStorage> Drop for CheckingCertificate<'_, S> { $($body)* }
    };
}

macro_rules! checking_certificate_methods {
    ($($body:tt)*) => {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        impl<'a, P: sat::certificate::ProofPolicy, S: LemmaStorage> CheckingCertificate<'a, P, S> { $($body)* }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        impl<'a, S: LemmaStorage> CheckingCertificate<'a, S> { $($body)* }
    };
}

macro_rules! checking_certificate_sink {
    ($($body:tt)*) => {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        impl<P: sat::certificate::ProofPolicy, S: LemmaStorage> TransientCertificateSink for CheckingCertificate<'_, P, S> { $($body)* }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        impl<S: LemmaStorage> TransientCertificateSink for CheckingCertificate<'_, S> { $($body)* }
    };
}

macro_rules! checking_certificate_emission {
    ($($body:tt)*) => {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        impl<P: sat::certificate::ProofPolicy, S: LemmaStorage> CertificateEmission for CheckingCertificate<'_, P, S> { $($body)* }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        impl<S: LemmaStorage> CertificateEmission for CheckingCertificate<'_, S> { $($body)* }
    };
}

mod lemma_storage;
use super::sat::certificate::DeferredJoinSink;
use lemma_storage::LemmaStorage;
checking_certificate_struct! {
    #[cfg(test)]
    record_history: HistorySwitch,
    #[cfg(test)]
    census: CertificateCensus,
    #[cfg(test)]
    assertion_terms: FxHashMap<crate::session::AssertionId, crate::term::Term>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    proof_policy: std::marker::PhantomData<P>,
    #[cfg(test)]
    snapshot: &'a QuerySnapshot,
    builder: CertificateBuilder,
    checker: CertificateChecker<'a>,

    /// Whether the derived theory lemmas of one conflict may reuse its validated witness. No
    /// shipped check sets it.
    theory_events: bool,
    lemmas: S,
    roots: Vec<AcceptedStepId>,
    evidence_level: UnsatEvidenceLevel,
    accepted_clauses: FxHashMap<Vec<Lit>, Vec<AcceptedClauseId>>,
    accepted_clause_keys: FxHashMap<AcceptedClauseId, Vec<Lit>>,
    terminal: Option<AcceptedStepId>,
    core_support: Option<core_support::CoreSupport>,
    equality_lits: FxHashMap<(TermRef, TermRef), Lit>,
    sat_terms: Vec<Option<(TermRef, bool)>>,
    scopes: FxHashMap<(Vec<crate::session::AssertionId>, bool), ScopeId>,
    pending: std::collections::VecDeque<(AcceptedClauseId, ClauseSource, PendingClause)>,
    #[cfg(test)]
    consumed: Vec<(AcceptedClauseId, Vec<Lit>)>,
    #[cfg(test)]
    sources: Vec<ClauseSource>,
    #[cfg(test)]
    rewrite_ids: Vec<RewriteRuleId>,
    #[cfg(test)]
    aliases: Vec<(TermRef, Lit)>,
    #[cfg(test)]
    producer_fault: Option<PreprocessingFault>,
    failure: Option<CertificateOutcome>,
    stopped: Option<StopReason>,
    failed: std::cell::Cell<bool>,
    #[cfg(test)]
    definition_fault_at: Option<usize>,
    #[cfg(test)]
    definition_trace: Vec<(TermRef, DefinitionDirection, usize)>,
    #[cfg(any(test, not(feature = "certify")))]
    profile_checks: bool,
    control: Option<&'a CheckControl>,
    #[cfg(any(test, not(feature = "certify")))]
    check_time: Duration,
    #[cfg(test)]
    counts: CertificateStepCounts,
    #[cfg(test)]
    fault: CertificateFault,
    last_transient_site: Option<crate::certify::TransientSite>,
    #[cfg(test)]
    transient_mode: TransientMode,
    #[cfg(test)]
    transient_sites: Vec<crate::certify::TransientSite>,
    #[cfg(test)]
    transient_raw: Vec<(crate::certify::TransientSite, Vec<SatLiteral>, bool)>,
    #[cfg(test)]
    transient_theory_payloads: Vec<(crate::certify::TransientSite, crate::certify::TheoryPayload)>,
    symmetry_block: Option<crate::certify::QfUfOrbitBlockId>,
    #[cfg(test)]
    symmetry_fault_binding: Option<crate::certify::CheckBinding>,
}

include!("encode/theory_event.rs");

enum PendingClause {
    Original(Vec<Lit>),
    Encoded(SatClause),
}

impl PendingClause {
    fn matches(&self, clause: &[Lit]) -> bool {
        match self {
            Self::Original(expected) => expected == clause,
            Self::Encoded(expected) => expected
                .iter()
                .copied()
                .eq(clause.iter().copied().map(SatLiteral::from)),
        }
    }

    #[cfg(test)]
    fn into_lits(self) -> Vec<Lit> {
        match self {
            Self::Original(clause) => clause,
            Self::Encoded(clause) => clause
                .iter()
                .map(|literal| Var(literal.variable).lit(!literal.positive))
                .collect(),
        }
    }
}

checking_certificate_drop! {
    fn drop(&mut self) {
        if self.control.is_some_and(|control| control.poll().is_err()) {
            self.defer_owned_disposal();
        }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct CertificateStepCounts {
    roots: usize,
    definitions: usize,
    lowered_roots: usize,
    rewrites: usize,
    implied_equalities: usize,
    final_conflicts: usize,
    symmetry_clauses: usize,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum CertificateFault {
    #[default]
    None,
    DefinitionClause,
    DefinitionIdentity,
    DefinitionOmitted,
    DefinitionAlias,
    DefinitionForwardOnly,
    InsertionClause,
    RootClause,
    ProxyClause,
    TermIteClause,
    FinalConflict,
    EufDroppedEdge,
    EufDroppedEdgeAt(crate::certify::TransientSite),
    EufWrongArgument,
    EufStaleLiteral,
    SymmetryGenerator,
    SymmetryBinding,
    SymmetryRule,
    SymmetryClause,
    SymmetryAssumption,
    SymmetryMissing,
    SymmetryConjunctPath,
    SymmetryOccurrence,
    #[cfg(test)]
    RupMissingHint,
    #[cfg(test)]
    RupStaleHint,
    #[cfg(test)]
    RupWrongClause,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TransientMode {
    Check,
    AcceptAll,
    Missing,
    Reject(crate::certify::TransientSite),
}

impl<'a> CheckingCertificate<'a> {
    fn new(snapshot: &'a QuerySnapshot) -> Self {
        Self::with_level(snapshot, UnsatEvidenceLevel::Lemma)
    }

    #[cfg(test)]
    fn preprocessing_only(snapshot: &'a QuerySnapshot) -> Self {
        let mut certificate = Self::new(snapshot);
        certificate.transient_mode = TransientMode::AcceptAll;
        certificate
    }

    #[cfg(test)]
    fn with_fault(snapshot: &'a QuerySnapshot, fault: CertificateFault) -> Self {
        let mut certificate = Self::new(snapshot);
        certificate.fault = fault;
        certificate
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CertificatePrecedence {
    Typed,
    Stop,
    Failure,
}

checking_certificate_methods! {
    fn defer_owned_disposal(&mut self) {
        self.end_theory_event();
        crate::check_control::defer_drop((
            self.checker.take_disposal(),
            std::mem::take(&mut self.lemmas),
            std::mem::take(&mut self.roots),
            std::mem::take(&mut self.equality_lits),
            std::mem::take(&mut self.sat_terms),
            std::mem::take(&mut self.scopes),
            std::mem::take(&mut self.pending),
            #[cfg(test)]
            std::mem::take(&mut self.consumed),
            #[cfg(test)]
            std::mem::take(&mut self.definition_trace),
            std::mem::take(&mut self.accepted_clauses),
            std::mem::take(&mut self.accepted_clause_keys),
        ));
    }
    fn with_level(snapshot: &'a QuerySnapshot, evidence_level: UnsatEvidenceLevel) -> Self {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        assert_eq!(P::ENABLED, evidence_level == UnsatEvidenceLevel::Full);
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        assert_ne!(evidence_level, UnsatEvidenceLevel::Full);
        let builder =
            CertificateBuilder::new(snapshot).expect("captured query has a certificate binding");
        let checker = match evidence_level {
            UnsatEvidenceLevel::Lemma => {
                CertificateChecker::new_lemma(snapshot, builder.binding().clone())
            }
            UnsatEvidenceLevel::Trusted | UnsatEvidenceLevel::Full => {
                CertificateChecker::new(snapshot, builder.binding().clone(), evidence_level)
            }
        }
        .expect("certificate binding matches its captured query");
        Self {
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            proof_policy: std::marker::PhantomData,
            #[cfg(test)]
            record_history: HistorySwitch::at_construction(),
            #[cfg(test)]
            census: CertificateCensus::default(),
            #[cfg(test)]
            assertion_terms: snapshot
                .assertions()
                .iter()
                .map(|assertion| (assertion.id, assertion.term))
                .collect(),
            #[cfg(test)]
            snapshot,
            builder,
            checker,

            theory_events: false,
            lemmas: S::default(),
            roots: Vec::new(),
            evidence_level,
            accepted_clauses: FxHashMap::default(),
            accepted_clause_keys: FxHashMap::default(),
            terminal: None,
            core_support: None,
            equality_lits: FxHashMap::default(),
            sat_terms: Vec::new(),
            scopes: FxHashMap::default(),
            pending: std::collections::VecDeque::new(),
            #[cfg(test)]
            consumed: Vec::new(),
            #[cfg(test)]
            sources: Vec::new(),
            #[cfg(test)]
            rewrite_ids: Vec::new(),
            #[cfg(test)]
            aliases: Vec::new(),
            #[cfg(test)]
            producer_fault: None,
            failure: None,
            stopped: None,
            failed: std::cell::Cell::new(false),
            #[cfg(test)]
            definition_fault_at: None,
            #[cfg(test)]
            definition_trace: Vec::new(),
            #[cfg(any(test, not(feature = "certify")))]
            profile_checks: false,
            control: None,
            #[cfg(any(test, not(feature = "certify")))]
            check_time: Duration::ZERO,
            #[cfg(test)]
            counts: CertificateStepCounts::default(),
            #[cfg(test)]
            fault: CertificateFault::None,
            last_transient_site: None,
            #[cfg(test)]
            transient_mode: TransientMode::Check,
            #[cfg(test)]
            transient_sites: Vec::new(),
            #[cfg(test)]
            transient_raw: Vec::new(),
            #[cfg(test)]
            transient_theory_payloads: Vec::new(),
            symmetry_block: None,
            #[cfg(test)]
            symmetry_fault_binding: None,
        }
    }
    #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
    fn corrupt_euf_payload(&self, payload: &mut crate::certify::TheoryPayload, fault: EufFault) {
        let crate::certify::TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        match fault {
            EufFault::DroppedEdge => {
                let mut retained = std::mem::take(steps).into_vec();
                if retained.pop().is_none() {
                    *literals = Box::new([]);
                }
                *steps = retained.into_boxed_slice();
            }
            EufFault::StaleLiteral => {
                let node = literals
                    .iter_mut()
                    .find_map(|node| match node {
                        crate::certify::QfUfNode::Equality(arguments)
                            if arguments[0] != arguments[1] =>
                        {
                            Some(arguments)
                        }
                        _ => None,
                    })
                    .expect("the stale binding fixture has a nonreflexive equality literal");
                node[1] = node[0];
            }
            EufFault::WrongArgument => {
                let injected = self
                    .checker
                    .inconsistent_ordered_congruence()
                    .expect("the wrong argument fixture has opposite Boolean arguments");
                let mut altered = Vec::with_capacity(steps.len() + 1);
                altered.push(injected);
                altered.extend(std::mem::take(steps));
                *steps = altered.into_boxed_slice();
            }
        }
    }
    fn certificate_precedence(&self) -> CertificatePrecedence {
        match (self.failure, self.stopped) {
            (
                Some(CertificateOutcome::Rejected(_) | CertificateOutcome::Incomplete(_)),
                _,
            ) => CertificatePrecedence::Typed,
            (_, Some(_)) => CertificatePrecedence::Stop,
            _ => CertificatePrecedence::Failure,
        }
    }
    fn finish_answer(
        &self,
        answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
    ) -> (
        EngineAnswer<crate::certify::TransientCertificateFailure>,
        Option<UnsatEvidenceLevel>,
    ) {
        use crate::certify::TransientCertificateFailure;
        #[cfg(test)]
        CERTIFICATE_CENSUS.set(CertificateCensus {
            roots: self.counts.roots,
            lowered_roots: self.counts.lowered_roots,
            final_conflicts: self.counts.final_conflicts,
            ..self.census
        });
        #[cfg(test)]
        CHECKER_MARKS.set(CheckerMarks {
            finish: Some((self.checker.emitted_step_count(), self.checker.ordered_checks)),
            ..CHECKER_MARKS.get()
        });
        let level = self.checker.certified_level();
        let answer = match self.certificate_precedence() {
            CertificatePrecedence::Typed => match self.failure {
                Some(CertificateOutcome::Rejected(error)) => {
                    EngineAnswer::CertificateFailure(TransientCertificateFailure::rejected(error))
                }
                Some(CertificateOutcome::Incomplete(reason)) => {
                    EngineAnswer::CertificateFailure(TransientCertificateFailure::incomplete(reason))
                }
                _ => unreachable!("a typed precedence records a Rejected or Incomplete outcome"),
            },
            CertificatePrecedence::Stop => {
                EngineAnswer::Stopped(self.stopped.expect("a stop precedence records a reason"))
            }
            CertificatePrecedence::Failure => match answer {
                EngineAnswer::Incomplete if self.failed.get() || !self.pending.is_empty() => {
                    EngineAnswer::CertificateFailure(TransientCertificateFailure::MISSING_PAYLOAD)
                }
                EngineAnswer::Unsat(_)
                    if !level.is_some_and(|level| level.satisfies(UnsatEvidenceLevel::Lemma)) =>
                {
                    EngineAnswer::CertificateFailure(TransientCertificateFailure::MISSING_PAYLOAD)
                }
                _ => answer,
            },
        };
        let evidence = if matches!(answer, EngineAnswer::Unsat(_)) {
            level
        } else {
            None
        };
        (answer, evidence)
    }
    fn submit(&mut self, mut step: crate::certify::CertificateStep) -> Option<AcceptedStepId> {
        self.submit_ref(&mut step)
    }
    fn capture_metadata(
        &mut self,
        handle: AcceptedStepId,
        metadata: &ArtifactMeta,
    ) -> Option<AcceptedStepId> {
        if let Some(support) = &mut self.core_support {
            support.metadata(handle, metadata);
        }
        Some(handle)
    }
    fn submit_metadata(
        &mut self,
        step: crate::certify::CertificateStep,
        metadata: &ArtifactMeta,
    ) -> Option<AcceptedStepId> {
        let handle = self.submit(step)?;
        self.capture_metadata(handle, metadata)
    }
    fn submit_clauses_metadata(
        &mut self,
        step: crate::certify::CertificateStep,
        source: ClauseSource,
        metadata: &ArtifactMeta,
    ) -> Option<AcceptedStepId> {
        let handle = self.submit_clauses(step, source)?;
        self.capture_metadata(handle, metadata)
    }
    fn submit_with_retention(
        &mut self,
        mut step: crate::certify::CertificateStep,
        retain: bool,
    ) -> Option<AcceptedStepId> {
        self.submit_ref_with_retention(&mut step, retain)
    }
    fn submit_ref(&mut self, step: &mut crate::certify::CertificateStep) -> Option<AcceptedStepId> {
        self.submit_ref_with_retention(step, true)
    }
    fn submit_ref_with_retention(
        &mut self,
        step: &mut crate::certify::CertificateStep,
        retain: bool,
    ) -> Option<AcceptedStepId> {
        if !matches!(step.rule, CertificateRule::TheoryLemma { .. }) {
            self.end_theory_event();
        }
        if self.failed.get() {
            return None;
        }
        #[cfg(test)]
        if let CertificateRule::Rewrite { rule, .. } = &mut step.rule {
            #[cfg(test)]
            match self.producer_fault {
                Some(PreprocessingFault::RewriteRejected) => {
                    *rule = RewriteRuleId::from_raw(u16::MAX);
                }
                Some(PreprocessingFault::RewriteIncomplete) => {
                    self.failed.set(true);
                    self.failure = Some(CertificateOutcome::Incomplete(
                        crate::certify::CertificateIncomplete::CertificationDisabled,
                    ));
                    return None;
                }
                _ => {}
            }
        }
        #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
        match &mut step.rule {
            CertificateRule::SatRoot { clause, .. } if certificate_fault("producer") => {
                *clause = Box::new([SatLiteral {
                    variable: u32::MAX,
                    positive: true,
                }]);
            }
            CertificateRule::SatRootLowering { clauses, .. } if certificate_fault("producer") => {
                *clauses = Box::new([Box::new([SatLiteral {
                    variable: u32::MAX,
                    positive: true,
                }])]);
            }
            CertificateRule::FinalConflict { requested, .. }
                if certificate_fault("final-conflict") =>
            {
                *requested = UnsatEvidenceLevel::Full;
            }
            CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. }
                if certificate_fault("symmetry") =>
            {
                restriction.permutation.transposition.swap(0, 1);
            }
            _ => {}
        }
        #[cfg(test)]
        if matches!(step.rule, CertificateRule::SatRootLowering { .. })
            && certificate_fault("stop-producer")
        {
            let _ = self
                .control
                .expect("selected checked entry binds control")
                .exhaust(crate::check_control::ResourceKind::Steps);
        }
        #[allow(clippy::disallowed_methods, reason = "R B134")]
        #[cfg(any(test, not(feature = "certify")))]
        let start = self.profile_checks.then(Instant::now);
        let outcome = match (self.control, retain) {
            (Some(control), true) => self.checker.submit_ref_with_control(step, control),
            (None, true) => Ok(self.checker.submit_ref(step)),
            (Some(control), false) => self.checker.submit_consumed_ref_with_control(step, control),
            (None, false) => Ok(self.checker.submit_consumed_ref(step)),
        };
        #[allow(clippy::disallowed_methods, reason = "R B135")]
        #[cfg(any(test, not(feature = "certify")))]
        if let Some(start) = start {
            self.check_time += start.elapsed();
        }
        match outcome {
            Ok(CertificateOutcome::Accepted(handle)) => {
                if let Some(support) = &mut self.core_support {
                    support.record(handle, &step.rule);
                }
                Some(handle)
            }
            Ok(outcome @ (CertificateOutcome::Incomplete(_) | CertificateOutcome::Rejected(_))) => {
                self.failed.set(true);
                self.failure = Some(outcome);
                None
            }
            Err(reason) => {
                self.failed.set(true);
                self.stopped = Some(reason);
                None
            }
        }
    }
    fn remember_clause(&mut self, clause: &[Lit], handle: AcceptedClauseId) {
        let key = canonical_clause(clause);
        self.accepted_clauses
            .entry(key.clone())
            .or_default()
            .push(handle);
        self.accepted_clause_keys.insert(handle, key);
    }
    fn submit_clauses(
        &mut self,
        mut step: crate::certify::CertificateStep,
        source: ClauseSource,
    ) -> Option<AcceptedStepId> {
        #[cfg(test)]
        match self.producer_fault {
            Some(PreprocessingFault::Rejected(target)) if target == source => {
                let literal = match &mut step.rule {
                    CertificateRule::SatRoot { clause, .. }
                    | CertificateRule::SatImpliedEquality { clause, .. } => clause.first_mut(),
                    CertificateRule::SatRootLowering { clauses, .. }
                    | CertificateRule::SatDefinition { clauses, .. }
                    | CertificateRule::SatDefaultEncoding { clauses, .. }
                    | CertificateRule::SatProxy { clauses, .. }
                    | CertificateRule::SatTermIte { clauses, .. } => {
                        clauses.first_mut().and_then(|clause| clause.first_mut())
                    }
                    _ => unreachable!("clause producer has a clause rule"),
                };
                if let Some(literal) = literal {
                    literal.positive = !literal.positive;
                }
            }
            Some(PreprocessingFault::Incomplete(target)) if target == source => {
                self.failed.set(true);
                self.failure = Some(CertificateOutcome::Incomplete(
                    crate::certify::CertificateIncomplete::CertificationDisabled,
                ));
                return None;
            }
            _ => {}
        }
        let handle = self.submit_ref(&mut step)?;
        match step.rule {
            CertificateRule::SatRoot { clause, .. }
            | CertificateRule::SatImpliedEquality { clause, .. } => {
                self.pending.push_back((
                    AcceptedClauseId::new(handle, 0),
                    source,
                    PendingClause::Encoded(clause),
                ));
            }
            CertificateRule::SatRootLowering { clauses, .. }
            | CertificateRule::SatDefinition { clauses, .. }
            | CertificateRule::SatDefaultEncoding { clauses, .. }
            | CertificateRule::SatProxy { clauses, .. }
            | CertificateRule::SatTermIte { clauses, .. } => {
                self.pending.extend(clauses.into_vec().into_iter().enumerate().map(|(index, clause)| {
                    (
                        AcceptedClauseId::new(handle, index.try_into().expect("clause index fits u32")),
                        source,
                        PendingClause::Encoded(clause),
                    )
                }));
            }
            _ => unreachable!("clause producer has a clause rule"),
        }
        Some(handle)
    }
    fn producer_rejection<T>(&self, rejected: T) -> T {
        self.failed.set(true);
        rejected
    }
    fn scope(&mut self, snapshot: &QuerySnapshot, metadata: &ArtifactMeta) -> Option<ScopeId> {
        if metadata.validate_for(snapshot).is_err() {
            return self.producer_rejection(None);
        }
        let key = (
            metadata.provenance().as_slice().to_vec(),
            metadata.single_query_key().is_some(),
        );
        if let Some(&scope) = self.scopes.get(&key) {
            return Some(scope);
        }
        let assumptions = if metadata.single_query_key().is_some() {
            self.builder
                .binding()
                .assumptions()
                .to_vec()
                .into_boxed_slice()
        } else {
            Box::<[BoundAssumption]>::default()
        };
        let (scope, step) = self.builder.guarded_scope(
            metadata.provenance().as_slice().to_vec().into_boxed_slice(),
            assumptions,
        );
        self.submit_metadata(step, metadata)?;
        self.scopes.insert(key, scope);
        Some(scope)
    }
    fn sat_term_slot(&mut self, variable: u32) -> Option<&mut Option<(TermRef, bool)>> {
        if variable >= self.checker.emitted_step_count() {
            self.failed.set(true);
            self.failure = Some(CertificateOutcome::Rejected(
                crate::certify::CertificateError::InvalidDefinition,
            ));
            return None;
        }
        let index = variable as usize;
        if self.sat_terms.len() <= index {
            self.sat_terms.resize(index + 1, None);
        }
        Some(&mut self.sat_terms[index])
    }
    fn fresh_term(
        &mut self,
        sort: crate::term::Sort,
        operator: Operator,
        arguments: Box<[TermRef]>,
    ) -> Option<TermRef> {
        #[cfg(test)]
        {
            self.census.operators |= operator_bit(operator);
        }
        let (id, step) = self.builder.fresh_term(sort, operator, arguments);
        self.submit(step)?;
        Some(TermRef::Fresh(id))
    }
}
checking_certificate_sink! {
    type Failure = crate::certify::TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    /// The placed search keeps no proof clauses; a Full-evidence check runs beside it.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    const PLACED_PROPAGATION: bool = !P::ENABLED;
    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
    const PLACED_PROPAGATION: bool = true;
    theory_event_hooks!();
    fn check_transient(
        &mut self,
        evidence: crate::certify::TransientEvidence,
    ) -> Result<(), crate::certify::TransientCertificateFailure> {
        let result = (|| {
            #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
            let mut evidence = evidence;
            use crate::certify::{AtomRef, Literal, TransientCertificateFailure, TransientPayload};

            self.last_transient_site = Some(evidence.site);
            #[cfg(test)]
            if self.record_history.is_on() {
                history_recording::event(evidence.site, self.checker.theory_event_is_open());
                self.transient_sites.push(evidence.site);
                self.transient_raw.push((evidence.site, evidence.clause.to_vec(), matches!(evidence.payload, TransientPayload::Theory(_))));
            }
            #[cfg(test)]
            if self.record_history.is_on() {
                if let TransientPayload::Theory(Some(payload)) = &evidence.payload {
                    self.transient_theory_payloads
                        .push((evidence.site, payload.clone()));
                }
            }
            #[cfg(test)]
            match self.transient_mode {
                TransientMode::AcceptAll => return Ok(()),
                TransientMode::Reject(site) if evidence.site == site => {
                    let error = crate::certify::CertificateError::InvalidTheoryLemma;
                    self.failed.set(true);
                    self.failure = Some(CertificateOutcome::Rejected(error));
                    return Err(TransientCertificateFailure::rejected(error));
                }
                TransientMode::Reject(_) => return Ok(()),
                TransientMode::Missing if matches!(evidence.payload, TransientPayload::Theory(_)) => {
                    return Err(TransientCertificateFailure::MISSING_PAYLOAD);
                }
                TransientMode::Missing | TransientMode::Check => {}
            }
            #[cfg(test)]
            if let TransientPayload::Theory(Some(payload)) = &mut evidence.payload {
                let fault = match self.fault {
                    CertificateFault::EufDroppedEdgeAt(site) if site != evidence.site => None,
                    CertificateFault::EufDroppedEdge | CertificateFault::EufDroppedEdgeAt(_) => {
                        Some(EufFault::DroppedEdge)
                    }
                    CertificateFault::EufStaleLiteral => Some(EufFault::StaleLiteral),
                    CertificateFault::EufWrongArgument => Some(EufFault::WrongArgument),
                    _ => None,
                };
                if let Some(fault) = fault {
                    self.corrupt_euf_payload(payload, fault);
                }
            }
            #[cfg(test)]
            {
                self.census.transient_sites |= 1 << evidence.site as u16;
            }
            #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
            if let TransientPayload::Theory(Some(payload)) = &mut evidence.payload {
                if certificate_fault("missing-transient") {
                    return Err(TransientCertificateFailure::MISSING_PAYLOAD);
                }
                let fault = if certificate_fault("euf") || certificate_fault("unsat-dropped-edge") {
                    Some(EufFault::DroppedEdge)
                } else if certificate_fault("unsat-wrong-argument") {
                    Some(EufFault::WrongArgument)
                } else if certificate_fault("unsat-stale-literal") {
                    Some(EufFault::StaleLiteral)
                } else {
                    None
                };
                if let Some(fault) = fault {
                    self.corrupt_euf_payload(payload, fault);
                }
            }
            if let TransientPayload::Delete { clauses } = evidence.payload {
                let step = self.builder.delete_clauses(clauses.clone());
                if self.submit(step).is_none() {
                    return Err(match self.failure {
                        Some(CertificateOutcome::Rejected(error)) => {
                            TransientCertificateFailure::rejected(error)
                        }
                        _ => TransientCertificateFailure::MISSING_PAYLOAD,
                    });
                }
                for &handle in &clauses {
                    if let Some(key) = self.accepted_clause_keys.remove(&handle) {
                        let handles = self.accepted_clauses.get_mut(&key).unwrap();
                        handles.retain(|&other| other != handle);
                        if handles.is_empty() {
                            self.accepted_clauses.remove(&key);
                        }
                    }
                }
                return Ok(());
            }
            match &evidence.payload {
                TransientPayload::Theory(None) | TransientPayload::ExactChoice(None) => {
                    return Err(TransientCertificateFailure::MISSING_PAYLOAD);
                }
                TransientPayload::ExactChoice(Some(_)) => {
                    return Err(TransientCertificateFailure::MISSING_PAYLOAD);
                }
                TransientPayload::Theory(Some(_))
                | TransientPayload::TrustedLearnedClause
                | TransientPayload::Rup { .. } => {}
                TransientPayload::Delete { .. } => unreachable!("deletion returns above"),
            }
            let clause = evidence
                .clause
                .iter()
                .map(|lit| {
                    let &(_term, _positive) = self
                        .sat_terms
                        .get(lit.variable as usize)
                        .and_then(Option::as_ref)
                        .ok_or(TransientCertificateFailure::MISSING_PAYLOAD)?;
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    let literal = if self.wants_rup() {
                        Literal {
                            atom: AtomRef::SatVariable(lit.variable),
                            positive: lit.positive,
                        }
                    } else {
                        Literal {
                            atom: AtomRef::Term(_term),
                            positive: lit.positive == _positive,
                        }
                    };
                    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                    let literal = Literal {
                        atom: AtomRef::SatVariable(lit.variable),
                        positive: lit.positive,
                    };
                    Ok(literal)
                })
                .collect::<Result<Box<[_]>, TransientCertificateFailure>>()?;
            let step = match evidence.payload {
                TransientPayload::Theory(Some(payload)) => {
                    self.builder.theory_lemma(clause, payload, ScopeId::FULL)
                }
                TransientPayload::TrustedLearnedClause => {
                    self.builder.trusted_learned_clause(clause, ScopeId::FULL)
                }
                TransientPayload::Rup { hints } => {
                    let mut clause = clause.into_vec();
                    let mut seen = super::hash::FxHashSet::default();
                    clause.retain(|lit| seen.insert(*lit));
                    #[cfg(test)]
                    let mut hints = hints;
                    #[cfg(test)]
                    match self.fault {
                        CertificateFault::RupMissingHint => {
                            let mut altered = hints.into_vec();
                            altered.pop();
                            hints = altered.into_boxed_slice();
                        }
                        CertificateFault::RupStaleHint => {
                            let mut alien = CertificateChecker::new(
                                self.snapshot,
                                self.builder.binding().clone(),
                                UnsatEvidenceLevel::Full,
                            )
                            .unwrap();
                            let mut builder = CertificateBuilder::new(self.snapshot).unwrap();
                            let (_, step) = builder.fresh_term(
                                self.snapshot.bool_sort(),
                                Operator::BoolConst(true),
                                Box::new([]),
                            );
                            let CertificateOutcome::Accepted(handle) = alien.submit_ref(&step) else {
                                panic!("alien fixture term");
                            };
                            hints[0].premise = handle;
                        }
                        CertificateFault::RupWrongClause => {
                            if let Some(lit) = clause.first_mut() {
                                lit.positive = !lit.positive;
                            } else {
                                let &(term, sign) = self.sat_terms.iter().flatten().next().unwrap();
                                clause.push(crate::certify::Literal {
                                    atom: crate::certify::AtomRef::Term(term),
                                    positive: sign,
                                });
                            }
                        }
                        _ => {}
                    }
                    self.builder
                        .rup(clause.into_boxed_slice(), hints, ScopeId::FULL)
                }
                _ => unreachable!("missing evidence returns before submission"),
            };
            #[cfg(test)]
            if certificate_fault("stop-transient") {
                let _ = self
                    .control
                    .expect("selected checked entry binds control")
                    .exhaust(crate::check_control::ResourceKind::Steps);
            }
            if S::SHARES_LEMMAS { self.lemmas.offer_theory_lemma(&evidence.clause[..], &step.rule); } // A borrow of the box itself changes this function's code for every storage.
            let Some(handle) = self.submit_with_retention(step, self.wants_rup()) else {
                return Err(match self.failure {
                    Some(CertificateOutcome::Rejected(error)) => {
                        TransientCertificateFailure::rejected(error)
                    }
                    Some(CertificateOutcome::Incomplete(error)) => {
                        TransientCertificateFailure::incomplete(error)
                    }
                    _ => TransientCertificateFailure::MISSING_PAYLOAD,
                });
            };
            if S::SHARES_LEMMAS { self.lemmas.accept_theory_lemma(); }
            if self.wants_rup() {
                let clause: Vec<_> = evidence
                    .clause
                    .iter()
                    .map(|lit| Var(lit.variable).lit(!lit.positive))
                    .collect();
                self.remember_clause(&clause, AcceptedClauseId::new(handle, 0));
                if clause.is_empty() {
                    self.terminal = Some(handle);
                }
            }
            Ok(())
        })();
        if result.is_err() {
            self.end_theory_event();
            self.failed.set(true);
        }
        result
    }

    fn wants_rup(&self) -> bool {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        { P::ENABLED }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        { self.evidence_level == UnsatEvidenceLevel::Full }
    }

    fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        let lits: Vec<_> = clause
            .iter()
            .map(|lit| Var(lit.variable).lit(!lit.positive))
            .collect();
        self.accepted_clauses
            .get(&canonical_clause(&lits))
            .and_then(|handles| handles.last().copied())
    }
}

checking_certificate_emission! {
    const ENABLED: bool = true;
    const RECORD_BASE: bool = S::SHARES_LEMMAS;
    fn registered_atom(&mut self, atom: AtomId, _kind: AtomKind, lit: Lit) { self.lemmas.registered_atom(atom, lit) }
    #[cfg(test)]
    fn emitted_step_count(&self) -> Option<u32> {
        Some(self.checker.emitted_step_count())
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    const SEARCH: Search<Self> = if S::SHARES_LEMMAS { S::search::<P> } else { Solver::solve };
    fn local_truth(&mut self, snapshot: &QuerySnapshot, lit: Lit, metadata: &ArtifactMeta) -> bool {
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        let Some(term) = self.fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(true),
            Box::new([]),
        ) else {
            return false;
        };
        if !self.atom(term, lit) {
            return false;
        }
        let clauses = vec![vec![lit]];
        let step = self.builder.step(CertificateRule::SatDefinition {
            variable: lit.var().0,
            term,
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: sat_clauses(&clauses),
            scope,
        });
        self.submit_clauses_metadata(step, ClauseSource::LocalTruth, metadata)
            .is_some()
    }

    fn original_root(
        &mut self,
        snapshot: &QuerySnapshot,
        occurrence: InputOccurrence,
        _term: crate::term::Term,
        clause: &mut Vec<Lit>,
        metadata: &ArtifactMeta,
    ) -> bool {
        if metadata.validate_for(snapshot).is_err() {
            return self.producer_rejection(false);
        }
        #[cfg(test)]
        if self.fault == CertificateFault::RootClause {
            clause[0] = !clause[0];
        }
        let step = self.builder.step(CertificateRule::SatRoot {
            occurrence,
            clause: sat_clause(clause),
        });
        let Some(handle) = self.submit_clauses_metadata(
            step,
            ClauseSource::OriginalAssertion,
            metadata,
        ) else {
            return false;
        };
        self.roots.push(handle);
        #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
        if certificate_fault("unfinished-root") {
            self.pending.push_back((
                AcceptedClauseId::new(handle, 0),
                ClauseSource::OriginalAssertion,
                PendingClause::Original(Vec::new()),
            ));
        }
        #[cfg(test)]
        {
            self.counts.roots += 1;
        }
        #[cfg(test)]
        if self.producer_fault == Some(PreprocessingFault::Unfinished)
            && self.counts.roots == snapshot.assertions().len() + snapshot.assumptions().len()
        {
            self.pending.push_back((
                AcceptedClauseId::new(handle, 0),
                ClauseSource::OriginalAssertion,
                PendingClause::Original(clause.clone()),
            ));
        }
        true
    }

    fn lowered_root(
        &mut self,
        snapshot: &QuerySnapshot,
        occurrence: InputOccurrence,
        clauses: &mut Vec<Vec<Lit>>,
        metadata: &ArtifactMeta,
    ) -> bool {
        if metadata.validate_for(snapshot).is_err() {
            return self.producer_rejection(false);
        }
        #[cfg(test)]
        if self.fault == CertificateFault::RootClause {
            if let Some(lit) = clauses.first_mut().and_then(|clause| clause.first_mut()) {
                *lit = !*lit;
            } else {
                clauses.push(vec![Var(0).pos()]);
            }
        }
        #[cfg(test)]
        {
            let term = match occurrence {
                InputOccurrence::Assertion(id) => *self.assertion_terms.get(&id).unwrap(),
                InputOccurrence::Assumption(index) => snapshot.assumptions()[index as usize].term,
            };
            self.census.operators |= operator_bit(snapshot.term(term).unwrap().operator);
        }
        let step = self.builder.step(CertificateRule::SatRootLowering {
            occurrence,
            clauses: sat_clauses(clauses),
        });
        let Some(handle) = self.submit_clauses_metadata(step, ClauseSource::OriginalAssertion, metadata)
        else {
            return false;
        };
        if !clauses.is_empty() {
            self.roots.push(handle);
        }
        #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
        if certificate_fault("unfinished-root") {
            self.pending.push_back((
                AcceptedClauseId::new(handle, 0),
                ClauseSource::OriginalAssertion,
                PendingClause::Original(Vec::new()),
            ));
        }
        #[cfg(test)]
        {
            self.counts.roots += 1;
        }
        #[cfg(test)]
        {
            self.counts.lowered_roots += 1;
        }
        #[cfg(test)]
        if self.producer_fault == Some(PreprocessingFault::Unfinished)
            && self.counts.roots == snapshot.assertions().len() + snapshot.assumptions().len()
        {
            self.pending.push_back((
                AcceptedClauseId::new(handle, 0),
                ClauseSource::OriginalAssertion,
                PendingClause::Original(Vec::new()),
            ));
        }
        true
    }

    fn rewrite(
        &mut self,
        snapshot: &QuerySnapshot,
        dag: &Dag,
        id: u32,
        identity: RewriteIdentity,
        metadata: &ArtifactMeta,
    ) -> bool {
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        let from = TermRef::Original(dag.node(id).term);
        let (rule, to) = match identity {
            RewriteIdentity::DoubleNegation { result } => (
                RewriteRuleId::DOUBLE_NEGATION,
                TermRef::Original(dag.node(result).term),
            ),
            RewriteIdentity::ReflexiveEquality => {
                let Some(to) = self.fresh_term(
                    snapshot.bool_sort(),
                    Operator::BoolConst(true),
                    Box::new([]),
                ) else {
                    return false;
                };
                (RewriteRuleId::REFLEXIVE_EQUALITY, to)
            }
            RewriteIdentity::EqualitySymmetry { left, right } => {
                let Some(to) = self.fresh_term(
                    snapshot.bool_sort(),
                    Operator::Equal,
                    vec![
                        TermRef::Original(dag.node(right).term),
                        TermRef::Original(dag.node(left).term),
                    ]
                    .into_boxed_slice(),
                ) else {
                    return false;
                };
                (RewriteRuleId::EQUALITY_SYMMETRY, to)
            }
        };
        let step = self.builder.rewrite(rule, from, to, Box::new([]), scope);
        let accepted = self.submit_metadata(step, metadata).is_some();
        #[cfg(test)]
        if accepted {
            self.counts.rewrites += 1;
            self.census.rewrites |= 1
                << RewriteRuleId::ALL
                    .iter()
                    .position(|id| *id == rule)
                    .unwrap();
            if self.record_history.is_on() {
                self.rewrite_ids.push(rule);
            }
        }
        accepted
    }

    fn fresh_boolean(
        &mut self,
        snapshot: &QuerySnapshot,
        definition: FreshBoolean,
    ) -> Option<TermRef> {
        self.fresh_term(
            snapshot.bool_sort(),
            definition.operator,
            definition.arguments,
        )
    }

    fn atom(&mut self, term: TermRef, lit: Lit) -> bool {
        let step = self.builder.step(CertificateRule::SatAtom {
            variable: lit.var().0,
            term,
        });
        if self.submit(step).is_none() {
            return false;
        }
        let Some(slot) = self.sat_term_slot(lit.var().0) else {
            return false;
        };
        slot.get_or_insert((term, !lit.is_negated()));
        true
    }

    fn literal_term(&mut self, snapshot: &QuerySnapshot, lit: Lit) -> Option<TermRef> {
        let Some((term, positive)) = self.sat_terms.get(lit.var().0 as usize).copied().flatten() else {
            return self.producer_rejection(None);
        };
        if positive != lit.is_negated() {
            return Some(term);
        }
        let negated = self.fresh_boolean(
            snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([term]),
            },
        )?;
        self.alias(negated, lit).then_some(negated)
    }

    fn reflexive_equality(&mut self, left: TermRef, right: TermRef, lit: Lit) -> bool {
        let step = self.builder.step(CertificateRule::SatReflexiveEquality {
            left,
            right,
            literal: SatLiteral::from(lit),
        });
        if self.submit(step).is_none() {
            return false;
        }
        self.equality_lits.insert((left, right), lit);
        true
    }

    fn default_definition(
        &mut self,
        snapshot: &QuerySnapshot,
        definition: DefaultDefinition<'_>,
        metadata: &ArtifactMeta,
    ) -> bool {
        let DefaultDefinition {
            term,
            lit,
            auxiliaries,
            direction,
            clauses,
        } = definition;
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        #[cfg(test)]
        let mut lit = lit;
        #[cfg(test)]
        let mut direction = direction;
        #[cfg(test)]
        match self.producer_fault {
            Some(PreprocessingFault::Rejected(ClauseSource::BooleanDefinition)) => lit = !lit,
            Some(PreprocessingFault::Incomplete(ClauseSource::BooleanDefinition)) => {
                self.failed.set(true);
                self.failure = Some(CertificateOutcome::Incomplete(
                    crate::certify::CertificateIncomplete::CertificationDisabled,
                ));
                return false;
            }
            _ => {}
        }
        #[cfg(test)]
        if self
            .definition_fault_at
            .is_none_or(|index| index == self.counts.definitions)
        {
            match self.fault {
                CertificateFault::DefinitionClause => {
                    if let Some(first) = clauses.first_mut().and_then(|clause| clause.first_mut()) {
                        *first = !*first;
                    } else {
                        lit = !lit;
                    }
                }
                CertificateFault::DefinitionIdentity | CertificateFault::DefinitionAlias => {
                    lit = Var(u32::MAX >> 1).pos();
                }
                CertificateFault::DefinitionOmitted => {
                    clauses.pop();
                }
                CertificateFault::DefinitionForwardOnly
                    if matches!(term, TermRef::Original(t)
                        if snapshot.term(t).unwrap().operator == Operator::And) =>
                {
                    direction = DefinitionDirection::Forward;
                    clauses.retain(|clause| clause.first() == Some(&!lit));
                }
                _ => {}
            }
        }
        #[cfg(test)]
        if matches!(term, TermRef::Original(t) if snapshot.term(t).unwrap().operator == Operator::Or) {
            if certificate_fault("or-negation") {
                lit = !lit;
            }
            if certificate_fault("or-and") {
                for clause in clauses.iter_mut() {
                    for literal in clause {
                        *literal = !*literal;
                    }
                }
            }
            if certificate_fault("dropped-clause") {
                clauses.pop();
            }
        }
        let mut step = self.builder.step(CertificateRule::SatDefaultEncoding {
            term,
            literal: SatLiteral::from(lit),
            direction,
            auxiliaries: auxiliaries
                .iter()
                .map(|&(lit, term)| (lit.var().0, term))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            clauses: sat_clauses(clauses),
            scope,
        });
        let Some(handle) = self.submit_ref(&mut step) else {
            return false;
        };
        if self.capture_metadata(handle, metadata).is_none() {
            return false;
        }
        let CertificateRule::SatDefaultEncoding {
            clauses: evidence, ..
        } = step.rule
        else {
            unreachable!("default encoding has clause evidence");
        };
        self.pending.extend(
            evidence
                .into_vec()
                .into_iter()
                .enumerate()
                .map(|(index, clause)| {
                    (
                        AcceptedClauseId::new(
                            handle,
                            index.try_into().expect("clause index fits u32"),
                        ),
                        ClauseSource::BooleanDefinition,
                        PendingClause::Encoded(clause),
                    )
                }),
        );
        let Some(slot) = self.sat_term_slot(lit.var().0) else {
            return false;
        };
        if auxiliaries
            .iter()
            .any(|&(auxiliary, _)| auxiliary.var() == lit.var())
        {
            *slot = Some((term, !lit.is_negated()));
        } else {
            slot.get_or_insert((term, !lit.is_negated()));
        }
        for &(auxiliary, term) in auxiliaries {
            let Some(slot) = self.sat_term_slot(auxiliary.var().0) else {
                return false;
            };
            slot.get_or_insert((term, !auxiliary.is_negated()));
        }
        #[cfg(test)]
        {
            self.census.aliases += 1;
            self.counts.definitions += 1;
            if self.record_history.is_on() {
                self.aliases.push((term, lit));
                self.definition_trace.push((term, direction, clauses.len()));
            }
        }
        true
    }

    fn equality_literal(&self, left: TermRef, right: TermRef) -> Option<Lit> {
        self.equality_lits
            .get(&(left, right))
            .or_else(|| self.equality_lits.get(&(right, left)))
            .copied()
    }

    fn equality_alias(&mut self, left: TermRef, right: TermRef, lit: Lit) -> bool {
        let step = self.builder.step(CertificateRule::SatEqualityAlias {
            left,
            right,
            literal: SatLiteral::from(lit),
        });
        if self.submit(step).is_none() {
            return false;
        }
        self.equality_lits.insert((left, right), lit);
        true
    }

    fn remember_equality(&mut self, left: TermRef, right: TermRef, lit: Lit) -> bool {
        let step = self.builder.step(CertificateRule::SatEqualityAtom {
            variable: lit.var().0,
            left,
            right,
        });
        if self.submit(step).is_none() {
            return false;
        }
        self.equality_lits.insert((left, right), lit);
        true
    }

    fn alias(&mut self, term: TermRef, lit: Lit) -> bool {
        let step = self.builder.step(CertificateRule::SatLiteralAlias {
            term,
            literal: SatLiteral::from(lit),
        });
        if self.submit(step).is_none() {
            return false;
        }
        let Some(slot) = self.sat_term_slot(lit.var().0) else {
            return false;
        };
        slot.get_or_insert((term, !lit.is_negated()));
        #[cfg(test)]
        {
            self.census.aliases += 1;
            if self.record_history.is_on() {
                self.aliases.push((term, lit));
            }
        }
        true
    }

    fn term_ite(
        &mut self,
        snapshot: &QuerySnapshot,
        term: TermRef,
        clauses: &mut Vec<Vec<Lit>>,
        metadata: &ArtifactMeta,
    ) -> bool {
        #[cfg(test)]
        if let TermRef::Original(term) = term {
            self.census.operators |= operator_bit(snapshot.term(term).unwrap().operator);
        }
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        #[cfg(test)]
        if self.fault == CertificateFault::TermIteClause {
            clauses[0][0] = !clauses[0][0];
        }
        let step = self.builder.step(CertificateRule::SatTermIte {
            term,
            clauses: sat_clauses(clauses),
            scope,
        });
        self.submit_clauses_metadata(step, ClauseSource::TermIteDefinition, metadata)
            .is_some()
    }

    fn proxy_alias(
        &mut self,
        snapshot: &QuerySnapshot,
        term: TermRef,
        lit: Lit,
        source: Lit,
        clauses: &mut Vec<Vec<Lit>>,
        metadata: &ArtifactMeta,
    ) -> bool {
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        #[cfg(test)]
        if self.fault == CertificateFault::ProxyClause {
            clauses[0][0] = !clauses[0][0];
        }
        let step = self.builder.step(CertificateRule::SatProxy {
            variable: lit.var().0,
            term,
            source: SatLiteral::from(source),
            clauses: sat_clauses(clauses),
            scope,
        });
        self.submit_clauses_metadata(step, ClauseSource::ProxyDefinition, metadata)
            .is_some()
    }

    fn before_clause(
        &mut self,
        clause: &[Lit],
        source: ClauseSource,
        _artifact: ArtifactId,
    ) -> bool {
        if self.failed.get() || !source.checked() {
            self.failed.set(true);
            return false;
        }
        let Some((handle, expected_source, expected)) = self.pending.pop_front() else {
            self.failed.set(true);
            return false;
        };
        if expected_source != source || !expected.matches(clause) {
            self.failed.set(true);
            return false;
        }
        if self.wants_rup() {
            self.remember_clause(clause, handle);
        }
        #[cfg(test)]
        {
            self.census.sources |= 1 << source as u8;
            if self.record_history.is_on() {
                self.sources.push(source);
                self.consumed.push((handle, expected.into_lits()));
            }
        }
        true
    }

    #[cfg(test)]
    fn insertion_clause(&self, clause: &[Lit]) -> Option<Vec<Lit>> {
        if self.fault != CertificateFault::InsertionClause {
            return None;
        }
        let mut altered = clause.to_vec();
        if let Some(lit) = altered.first_mut() {
            *lit = !*lit;
        }
        Some(altered)
    }

    fn ready_for_search(&self) -> bool {
        !self.failed.get() && self.pending.is_empty()
    }

    fn failed(&self) -> bool {
        self.failed.get()
    }
    fn reject(&mut self) {
        self.failed.set(true);
    }

    fn implied_equality(
        &mut self,
        snapshot: &QuerySnapshot,
        _dag: &Dag,
        _left: u32,
        _right: u32,
        lit: Lit,
        metadata: &ArtifactMeta,
    ) -> bool {
        let [source] = metadata.provenance().as_slice() else {
            return self.producer_rejection(false);
        };
        let Some(scope) = self.scope(snapshot, metadata) else {
            return false;
        };
        let clause = sat_clause(&[lit]);
        let rule = if clause.as_ref()
            == [SatLiteral {
                variable: 0,
                positive: true,
            }] {
            let Some((term, true)) = self.sat_terms.first().copied().flatten() else {
                return self.producer_rejection(false);
            };
            CertificateRule::SatDefinition {
                variable: 0,
                term,
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: vec![clause].into_boxed_slice(),
                scope,
            }
        } else {
            CertificateRule::SatImpliedEquality {
                source: InputOccurrence::Assertion(*source),
                clause,
                scope,
            }
        };
        let step = self.builder.step(rule);
        let accepted = self
            .submit_clauses_metadata(step, ClauseSource::EqualityLearning, metadata)
            .is_some();
        #[cfg(test)]
        if accepted {
            self.counts.implied_equalities += 1;
        }
        accepted
    }
    const MEMBER_ORDER: fn(&Self) -> symmetry::MemberOrder = |sink| sink.lemmas.member_order();
    fn symmetry_available(
        &self,
        snapshot: &QuerySnapshot,
        dag: &Dag,
        witnesses: &[Option<symmetry::OrbitRestriction>],
    ) -> bool {
        #[cfg(test)]
        if self.fault == CertificateFault::SymmetryMissing {
            return false;
        }
        let supported = (0..dag.len() as u32).all(|id| {
            let node = dag.node(id);
            match node.operator {
                Operator::BoolConst(_) | Operator::Apply(_) | Operator::Not => true,
                Operator::Equal => dag.args(id).len() == 2,
                Operator::Distinct => dag.args(id).len() >= 2,
                Operator::And | Operator::Or => dag.args(id).len() >= 2,
                Operator::Implies | Operator::Xor | Operator::Ite | Operator::BitVector(_) => false,
            }
        });
        supported
            && witnesses.iter().all(|witness| {
                witness.as_ref().is_some_and(|witness| {
                    symmetry_range_occurrence(snapshot, dag.node(witness.range).term).is_some()
                })
            })
    }

    fn symmetry_clause(
        &mut self,
        snapshot: &QuerySnapshot,
        dag: &Dag,
        witness: &symmetry::OrbitRestriction,
        pairs: &[(u32, u32)],
        clause: &[Lit],
    ) -> bool {
        #[cfg(test)]
        use crate::certify::OrbitRuleId;
        use crate::certify::{AtomRef, Literal, QfUfOrbitPermutationV1};
        let range = TermRef::Original(dag.node(witness.range).term);
        let (occurrence, path) = symmetry_range_occurrence(snapshot, dag.node(witness.range).term)
            .expect("symmetry availability checked the range occurrence");
        let root_term = match occurrence {
            InputOccurrence::Assertion(id) => {
                snapshot
                    .assertions()
                    .iter()
                    .find(|assertion| assertion.id == id)
                    .expect("range assertion belongs to the query")
                    .term
            }
            InputOccurrence::Assumption(ordinal) => snapshot.assumptions()[ordinal as usize].term,
        };
        #[cfg(test)]
        let occurrence = if self.fault == CertificateFault::SymmetryOccurrence {
            InputOccurrence::Assumption(u32::MAX)
        } else {
            occurrence
        };
        let root = self.builder.step(CertificateRule::OriginalRoot {
            occurrence,
            term: TermRef::Original(root_term),
        });
        let Some(mut range_premise) = self.submit(root) else {
            return false;
        };
        if !path.is_empty() {
            #[cfg(test)]
            let mut path = path;
            #[cfg(test)]
            if self.fault == CertificateFault::SymmetryConjunctPath {
                path[0] = u32::MAX;
            }
            let step = self.builder.step(CertificateRule::ConjunctElimination {
                premise: range_premise,
                path,
                term: range,
            });
            let Some(conjunct) = self.submit(step) else {
                return false;
            };
            range_premise = conjunct;
        }
        let mut literals = Vec::with_capacity(clause.len());
        let mut ordered_pairs = pairs.iter().zip(clause).collect::<Vec<_>>();
        ordered_pairs.sort_by_key(|(pair, _)| witness.members.iter().position(|&id| id == pair.1));
        for (&(left, right), &lit) in ordered_pairs {
            let Some(term) = self.fresh_boolean(
                snapshot,
                FreshBoolean {
                    operator: Operator::Equal,
                    arguments: vec![
                        TermRef::Original(dag.node(left).term),
                        TermRef::Original(dag.node(right).term),
                    ]
                    .into_boxed_slice(),
                },
            ) else {
                return false;
            };
            if !self.alias(term, lit) {
                return false;
            }
            literals.push(Literal::positive(AtomRef::Term(term)));
        }
        let members = witness
            .members
            .iter()
            .map(|&id| TermRef::Original(dag.node(id).term))
            .collect::<Vec<_>>();
        let mut transposition = members.clone();
        transposition.swap(0, 1);
        let cycle = (0..members.len())
            .map(|index| members[(index + members.len() - 1) % members.len()])
            .collect::<Vec<_>>();
        if witness.position == 0 {
            self.symmetry_block = Some(self.builder.begin_qf_uf_orbit_block_v1());
        }
        let step = self.builder.qf_uf_orbit_restriction_v1(
            self.symmetry_block.expect("ordered orbit has a block"),
            witness.position,
            QfUfOrbitPermutationV1 {
                members: members.into_boxed_slice(),
                transposition: transposition.into_boxed_slice(),
                cycle: cycle.into_boxed_slice(),
            },
            range_premise,
            TermRef::Original(dag.node(pairs[0].0).term),
            TermRef::Original(dag.node(witness.fresh).term),
            literals.into_boxed_slice(),
        );
        #[cfg(test)]
        let mut step = step;
        #[cfg(test)]
        if let CertificateRule::QfUfOrbitRestrictionV1 { rule, restriction } = &mut step.rule {
            match self.fault {
                CertificateFault::SymmetryGenerator => {
                    restriction.permutation.transposition.swap(0, 1)
                }
                CertificateFault::SymmetryBinding => {
                    restriction.binding = CertificateBuilder::new(
                        &tests::prepared_script("(set-logic QF_UF)(assert true)(check-sat)").1,
                    )
                    .unwrap()
                    .binding()
                    .clone()
                }
                CertificateFault::SymmetryRule => *rule = OrbitRuleId::from_raw(u16::MAX),
                CertificateFault::SymmetryClause => restriction.clause[0].positive = false,
                CertificateFault::SymmetryAssumption => {
                    restriction.binding = self
                        .symmetry_fault_binding
                        .clone()
                        .expect("assumption fault has an altered binding");
                }
                _ => {}
            }
        }
        let Some(handle) = self.submit(step) else {
            return false;
        };
        self.pending.push_back((
            AcceptedClauseId::new(handle, 0),
            ClauseSource::Symmetry,
            PendingClause::Original(clause.to_vec()),
        ));
        #[cfg(test)]
        {
            self.counts.symmetry_clauses += 1;
        }
        true
    }

    fn symmetry_failure(&self) -> Option<Self::Failure> {
        match self.failure {
            Some(CertificateOutcome::Rejected(error)) => {
                Some(crate::certify::TransientCertificateFailure::rejected(error))
            }
            Some(CertificateOutcome::Incomplete(error)) => Some(
                crate::certify::TransientCertificateFailure::incomplete(error),
            ),
            _ => None,
        }
    }

    fn final_conflict(&mut self) -> bool {
        let conflict = if self.wants_rup() {
            let Some(conflict) = self.terminal else {
                return self.producer_rejection(false);
            };
            conflict
        } else {
            if self.roots.is_empty() {
                self.failed.set(true);
                return false;
            }
            let learned = self
                .builder
                .trusted_learned_clause(Box::new([]), ScopeId::FULL);
            let Some(conflict) = self.submit(learned) else {
                return false;
            };
            conflict
        };
        let final_step = self.builder.step(CertificateRule::FinalConflict {
            premise: conflict,
            requested: self.evidence_level,
        });
        #[cfg(test)]
        let final_step = if self.fault == CertificateFault::FinalConflict {
            let mut step = final_step;
            if let CertificateRule::FinalConflict { premise, .. } = &mut step.rule {
                *premise = self.roots[0];
            }
            step
        } else {
            final_step
        };
        let accepted = self.submit(final_step).is_some();
        #[cfg(test)]
        if accepted {
            self.counts.final_conflicts += 1;
        }
        accepted
    }
}

fn canonical_clause(clause: &[Lit]) -> Vec<Lit> {
    let mut clause = clause.to_vec();
    clause.sort_unstable();
    clause.dedup();
    clause
}

fn sat_clause(clause: &[Lit]) -> SatClause {
    clause
        .iter()
        .copied()
        .map(SatLiteral::from)
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

fn sat_clauses(clauses: &[Vec<Lit>]) -> Box<[SatClause]> {
    clauses
        .iter()
        .map(|clause| sat_clause(clause))
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseSource {
    Encoding,
    OriginalAssertion,
    Symmetry,
    EqualityLearning,
    LocalTruth,
    BooleanDefinition,
    ProxyDefinition,
    TermIteDefinition,
}

impl ClauseSource {
    fn checked(self) -> bool {
        match self {
            Self::OriginalAssertion
            | Self::EqualityLearning
            | Self::LocalTruth
            | Self::BooleanDefinition
            | Self::ProxyDefinition
            | Self::TermIteDefinition
            | Self::Symmetry => true,
            Self::Encoding => false,
        }
    }
}

fn symmetry_range_occurrence(
    snapshot: &QuerySnapshot,
    term: crate::term::Term,
) -> Option<(InputOccurrence, Box<[u32]>)> {
    #[cfg(test)]
    let reference = crate::engine::recompute_switch::gate_reference_walk()
        .then(|| symmetry_range_occurrence_reference(snapshot, term));
    let table = snapshot.term_table();
    let roots = snapshot
        .assertions()
        .iter()
        .map(|assertion| (InputOccurrence::Assertion(assertion.id), assertion.term))
        .chain(
            snapshot
                .assumptions()
                .iter()
                .enumerate()
                .map(|(ordinal, assumption)| {
                    (InputOccurrence::Assumption(ordinal as u32), assumption.term)
                }),
        );
    let mut seen = vec![0u64; table.len().div_ceil(u64::BITS as usize)];
    let mut stack = Vec::new();
    let mut path = Vec::new();
    for (occurrence, root) in roots {
        let root = table.find(root)?;
        stack.push((root, 0));
        while let Some((current, next)) = stack.last_mut() {
            let node = table.node(*current);
            if node.term == term {
                let result = Some((occurrence, path.into_boxed_slice()));
                #[cfg(test)]
                if let Some(reference) = reference {
                    assert_eq!(result, reference);
                }
                return result;
            }
            if node.operator == Operator::And && (*next as usize) < table.args(*current).len() {
                let index = *next;
                *next += 1;
                let child = table.args(*current)[index as usize];
                let word = child as usize / u64::BITS as usize;
                let bit = 1u64 << (child % u64::BITS);
                if seen[word] & bit == 0 {
                    seen[word] |= bit;
                    stack.push((child, 0));
                    path.push(index);
                }
            } else {
                stack.pop();
                path.pop();
            }
        }
    }
    #[cfg(test)]
    if let Some(reference) = reference {
        assert_eq!(reference, None);
    }
    None
}

#[cfg(test)]
fn symmetry_range_occurrence_reference(
    snapshot: &QuerySnapshot,
    term: crate::term::Term,
) -> Option<(InputOccurrence, Box<[u32]>)> {
    let roots = snapshot
        .assertions()
        .iter()
        .map(|assertion| (InputOccurrence::Assertion(assertion.id), assertion.term))
        .chain(
            snapshot
                .assumptions()
                .iter()
                .enumerate()
                .map(|(ordinal, assumption)| {
                    (InputOccurrence::Assumption(ordinal as u32), assumption.term)
                }),
        );
    let mut seen = super::hash::FxHashSet::default();
    for (occurrence, root) in roots {
        let mut stack = vec![(root, 0)];
        let mut path = Vec::new();
        while let Some((current, next)) = stack.last_mut() {
            if *current == term {
                return Some((occurrence, path.into_boxed_slice()));
            }
            let data = snapshot.term(*current)?;
            if data.operator == Operator::And && (*next as usize) < data.arguments.len() {
                let index = *next;
                *next += 1;
                let child = data.arguments[index as usize];
                if seen.insert(child) {
                    stack.push((child, 0));
                    path.push(index);
                }
            } else {
                stack.pop();
                path.pop();
            }
        }
    }
    None
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PreprocessingFault {
    Rejected(ClauseSource),
    Incomplete(ClauseSource),
    RewriteRejected,
    RewriteIncomplete,
    Unfinished,
}

#[derive(Clone, Copy, Debug)]
struct CandidateClause {
    source: ClauseSource,
    artifact: ArtifactId,
}

#[derive(Debug)]
struct CandidateLedger {
    clauses: Vec<CandidateClause>,
    admitted: Vec<u8>,
}

impl CandidateLedger {
    fn record_clause(&mut self, source: ClauseSource, artifact: ArtifactId) {
        self.clauses.push(CandidateClause { source, artifact });
    }

    fn record_artifact(&mut self, source: ClauseSource, artifact: ArtifactId) {
        let slot = artifact.raw() as usize;
        if self.admitted.len() <= slot {
            self.admitted.resize(slot + 1, 0);
        }
        let mask = 1 << source as u8;
        if self.admitted[slot] & mask == 0 {
            self.admitted[slot] |= mask;
            self.record_clause(source, artifact);
        }
    }

    fn validate_for<C: super::sat::certificate::ConsumptionSink>(
        &self,
        solver: &Solver<TheoryHub<UfOnly>, C>,
    ) -> Result<(), super::artifact::ArtifactError> {
        for clause in &self.clauses {
            let discipline = solver.artifact_discipline(clause.artifact)?;
            let valid = match clause.source {
                ClauseSource::Encoding
                | ClauseSource::LocalTruth
                | ClauseSource::BooleanDefinition
                | ClauseSource::ProxyDefinition
                | ClauseSource::TermIteDefinition => matches!(
                    discipline,
                    PassDiscipline::Local | PassDiscipline::SingleQuery
                ),
                ClauseSource::OriginalAssertion => discipline == PassDiscipline::Scoped,
                ClauseSource::Symmetry | ClauseSource::EqualityLearning => {
                    discipline == PassDiscipline::SingleQuery
                }
            };
            if !valid {
                return Err(super::artifact::ArtifactError::DisciplineContextMismatch);
            }
        }
        Ok(())
    }

    #[cfg(test)]
    fn metadata<C: super::sat::certificate::ConsumptionSink>(
        &self,
        solver: &Solver<TheoryHub<UfOnly>, C>,
        clause: &CandidateClause,
    ) -> Result<ArtifactMeta, super::artifact::ArtifactError> {
        solver.artifact_metadata(clause.artifact)
    }
}

#[inline]
fn flip(polarity: u8) -> u8 {
    ((polarity & POS) << 1) | ((polarity & NEG) >> 1)
}

struct AtomProjection<'s> {
    snapshot: &'s QuerySnapshot,
}

impl<'s> AtomProjection<'s> {
    fn new(snapshot: &'s QuerySnapshot) -> Self {
        Self { snapshot }
    }

    fn input_origins(&self) -> impl Iterator<Item = IrInputOrigin> + '_ {
        self.snapshot
            .ir_input_origins()
            .expect("engine query has captured input origins")
    }

    fn boolean_atom(&self, term: IrId) -> (AtomId, AtomKind) {
        let arena = self
            .snapshot
            .ir_arena()
            .expect("engine query has an IR arena")
            .write()
            .expect("IR arena lock poisoned");
        let mut arena = arena;
        let atom = arena
            .intern_boolean_atom(term)
            .expect("captured Boolean term has a typed atom");
        let kind = arena.atom(atom).expect("interned atom exists");
        (atom, kind)
    }

    #[inline(always)]
    fn equality_atom(&self, left: IrId, right: IrId) -> (AtomId, AtomKind) {
        let arena = self
            .snapshot
            .ir_arena()
            .expect("engine query has an IR arena")
            .write()
            .expect("IR arena lock poisoned");
        let mut arena = arena;
        let atom = arena
            .intern_equality_atom(left, right)
            .expect("captured equality has compatible sorts");
        let kind = arena.atom(atom).expect("interned atom exists");
        (atom, kind)
    }
}

struct Encoder<'d, C: CertificateEmission = DeferredJoinSink> {
    dag: &'d Dag,
    projection: AtomProjection<'d>,
    engine: OwnedEngine<C>,
    polarity: Vec<u8>,
    lits: Vec<Lit>,
    nodes: Vec<u32>,
    proxies: Vec<u32>,
    bool_nodes: Vec<u32>,
    fresh_ites: Vec<bool>,
    root_unsat: bool,
    clauses: u64,
    assumption_dependent: Vec<bool>,
    candidate: CandidateLedger,
    local_artifact: ArtifactId,
    assumption_artifact: ArtifactId,
    assertion_artifacts: Vec<ArtifactId>,
    facts: Vec<(u32, bool)>,
    operands: Vec<Lit>,
    children: Vec<NodeId>,
    clause: Vec<Lit>,
    #[cfg(any(test, feature = "certify"))]
    capture_ground: bool,
    capturing_definition: bool,
    definition_clauses: Vec<Vec<Lit>>,
    definition_auxiliaries: Vec<(Lit, TermRef)>,
    #[cfg(test)]
    submitted_clauses: Vec<Vec<Lit>>,
}

impl<C: CertificateEmission> std::ops::Deref for Encoder<'_, C> {
    type Target = OwnedEngine<C>;
    fn deref(&self) -> &Self::Target {
        &self.engine
    }
}

impl<C: CertificateEmission> std::ops::DerefMut for Encoder<'_, C> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.engine
    }
}

#[derive(Debug)]
enum EncodeAbort {
    Stopped(StopReason),
    Certificate,
    Projection,
}

#[cfg(test)]
impl<'d> Encoder<'d, DeferredJoinSink> {
    fn new(snapshot: &'d QuerySnapshot, dag: &'d Dag) -> Self {
        Self::new_with_certificate(snapshot, dag, DeferredJoinSink)
            .unwrap_or_else(|_| unreachable!("the disabled certificate sink cannot reject"))
    }
}

impl<'d, C: CertificateEmission> Encoder<'d, C> {
    fn new_with_certificate(
        snapshot: &'d QuerySnapshot,
        dag: &'d Dag,
        certificate: C,
    ) -> Result<Self, C> {
        let solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
        Self::new_with_solver(snapshot, dag, solver)
    }

    fn new_with_solver(
        snapshot: &'d QuerySnapshot,
        dag: &'d Dag,
        mut solver: Solver<TheoryHub<UfOnly>, C>,
    ) -> Result<Self, C> {
        solver.reserve_artifacts(dag.assertions.len() + 4);
        let true_lit = solver.new_var().pos();
        let local_metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(snapshot),
            ValidityContext::Local,
        )
        .expect("local encoding metadata has local validity");
        if C::ENABLED
            && !solver
                .certificate
                .local_truth(snapshot, true_lit, &local_metadata)
        {
            return Err(solver.certificate);
        }
        let assumption_metadata = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_local_scaffolding(snapshot),
            ValidityContext::SingleQuery(dag.single_query_key()),
        )
        .expect("assumption-dependent encoding has exact query validity");
        let candidate = CandidateLedger {
            clauses: Vec::with_capacity(dag.assertions.len() + 2),
            admitted: Vec::new(),
        };
        let local_artifact = solver
            .admit_artifact(snapshot, local_metadata)
            .expect("local encoding metadata is valid for this query");
        let assumption_artifact = solver
            .admit_artifact(snapshot, assumption_metadata)
            .expect("assumption metadata is valid for this query");
        let assertion_artifacts = dag
            .assertions
            .iter()
            .enumerate()
            .map(|(index, _)| {
                solver
                    .admit_artifact(
                        snapshot,
                        ArtifactMeta::new(
                            PassDiscipline::Scoped,
                            dag.assertion_provenance(index).clone(),
                            ValidityContext::Scoped(
                                ScopeToken::for_assertion(
                                    snapshot,
                                    snapshot.assertions()[index].id,
                                )
                                .expect("captured assertions have owning scopes"),
                            ),
                        )
                        .expect("assertion encoding has exact scoped validity"),
                    )
                    .expect("assertion metadata is valid for this query")
            })
            .collect();
        solver
            .set_artifact_context(local_artifact, assumption_artifact)
            .expect("solver artifacts belong to its query ledger");
        let mut encoder = Self::scratch(
            snapshot,
            dag,
            OwnedEngine::from_solver(solver, true_lit),
            local_artifact,
            assumption_artifact,
            assertion_artifacts,
            candidate,
        );
        debug_assert_eq!(
            encoder.projection.input_origins().count(),
            dag.assertions.len() + dag.assumptions.len(),
        );
        encoder.add_clause_slice(
            &[true_lit],
            if C::ENABLED {
                ClauseSource::LocalTruth
            } else {
                ClauseSource::Encoding
            },
            local_artifact,
        );
        Ok(encoder)
    }
}

impl<'d, C: CertificateEmission> Encoder<'d, C> {
    fn scratch(
        snapshot: &'d QuerySnapshot,
        dag: &'d Dag,
        engine: OwnedEngine<C>,
        local_artifact: ArtifactId,
        assumption_artifact: ArtifactId,
        assertion_artifacts: Vec<ArtifactId>,
        candidate: CandidateLedger,
    ) -> Self {
        let size = dag.len();
        Encoder {
            dag,
            projection: AtomProjection::new(snapshot),
            engine,
            polarity: vec![0; size],
            lits: vec![NO_LIT; size],
            nodes: vec![0; size],
            proxies: vec![0; size],
            bool_nodes: vec![0; size],
            fresh_ites: vec![false; size],
            root_unsat: false,
            clauses: 0,
            assumption_dependent: vec![false; size],
            candidate,
            local_artifact,
            assumption_artifact,
            assertion_artifacts,
            facts: Vec::new(),
            operands: Vec::new(),
            children: Vec::new(),
            clause: Vec::new(),
            #[cfg(any(test, feature = "certify"))]
            capture_ground: false,
            capturing_definition: false,
            definition_clauses: Vec::new(),
            definition_auxiliaries: Vec::new(),
            #[cfg(test)]
            submitted_clauses: Vec::new(),
        }
    }

    fn new_var(&mut self) -> Var {
        let var = self.engine.solver.new_var();
        if self.engine.theory_atom.len() <= var.index() {
            self.engine.theory_atom.resize(var.index() + 1, false);
        }
        var
    }

    fn add_clause_slice(&mut self, lits: &[Lit], source: ClauseSource, artifact: ArtifactId) {
        if C::ENABLED && self.capturing_definition && source == ClauseSource::Encoding {
            self.definition_clauses.push(lits.to_vec());
            return;
        }
        #[cfg(test)]
        let altered = if C::ENABLED {
            self.engine.solver.certificate.insertion_clause(lits)
        } else {
            None
        };
        #[cfg(test)]
        let lits = altered.as_deref().unwrap_or(lits);
        if (C::ENABLED || (C::RECORD_BASE && !self.root_unsat))
            && !self
                .engine
                .solver
                .certificate
                .before_clause(lits, source, artifact)
        {
            self.engine.solver.certificate.reject();
            return;
        }
        if self.root_unsat {
            return;
        }
        if C::ENABLED {
            self.candidate.record_clause(source, artifact);
        } else {
            self.candidate.record_artifact(source, artifact);
        }
        #[cfg(test)]
        self.submitted_clauses.push(lits.to_vec());
        self.clauses += 1;
        if !C::ENABLED && !C::GUARDS {
            if !self
                .engine
                .solver
                .add_clause_with_artifact(lits, artifact)
                .expect("encoder clauses use admitted artifact identities")
            {
                self.root_unsat = true;
            }
            return;
        }
        match C::insert_emission(
            &mut self.engine.solver,
            self.projection.snapshot,
            lits,
            artifact,
        ) {
            Ok(true) => {}
            Ok(false) => self.root_unsat = true,
            Err(error) => {
                self.engine.solver.latch_encoding_error(error);
                self.engine.solver.certificate.reject();
            }
        }
    }

    fn add_clause(&mut self, source: ClauseSource, artifact: ArtifactId) {
        let clause = std::mem::take(&mut self.clause);
        self.add_clause_slice(&clause, source, artifact);
        self.clause = clause;
    }

    fn func(&mut self, declaration: Declaration) -> FuncId {
        let slot = declaration.index();
        if slot >= self.engine.funcs.len() {
            self.engine.funcs.resize(slot + 1, FuncId(u32::MAX));
        }
        if self.engine.funcs[slot] == FuncId(u32::MAX) {
            self.engine.funcs[slot] = FuncId(self.engine.next_func);
            self.engine.next_func += 1;
        }
        self.engine.funcs[slot]
    }

    fn fresh_constant(&mut self, term: IrId, sort: crate::term::Sort) -> NodeId {
        let func = FuncId(self.engine.next_func);
        self.engine.next_func += 1;
        self.engine
            .solver
            .theory_mut()
            .intern_term(term, sort, ENodeRole::Shared, func, &[])
            .expect("captured shared term has one Hub binding")
    }

    fn equality(&mut self, a: NodeId, b: NodeId, left: u32, right: u32) -> Lit {
        if C::ENABLED {
            return self.certified_equality(a, b, left, right);
        }
        let terms = (left.min(right), left.max(right));
        let key = if a < b { (a, b) } else { (b, a) };
        let cached = self.engine.equalities.get(&key).copied();
        if let Some(binding) = cached {
            if terms == binding.terms {
                return binding.lit;
            }
        }
        let (atom, kind) = self
            .projection
            .equality_atom(self.dag.ir_id(left), self.dag.ir_id(right));
        if a == b {
            let true_lit = self.engine.true_lit;
            self.engine
                .solver
                .theory_mut()
                .claim_atom(atom, kind, true_lit, PluginId::EUF)
                .expect("captured equality has one Hub owner");
            if C::RECORD_BASE {
                self.engine
                    .solver
                    .certificate
                    .registered_atom(atom, kind, true_lit);
            }
            return self.engine.true_lit;
        }
        if let Some(binding) = cached {
            let lit = binding.lit;
            self.engine
                .solver
                .theory_mut()
                .claim_atom(atom, kind, lit, PluginId::EUF)
                .expect("captured equality has one Hub owner");
            if C::RECORD_BASE {
                self.engine
                    .solver
                    .certificate
                    .registered_atom(atom, kind, lit);
            }
            return lit;
        }
        let var = self.new_var();
        self.engine.theory_atom[var.index()] = true;
        let lit = var.pos();
        self.engine
            .solver
            .theory_mut()
            .register_equality_atom(atom, kind, lit, key.0, key.1)
            .expect("captured equality has one Hub binding");
        if C::RECORD_BASE {
            self.engine
                .solver
                .certificate
                .registered_atom(atom, kind, lit);
        }
        self.engine.solver.set_theory_var(var);
        self.engine
            .equalities
            .insert(key, EncodedEquality { lit, terms });
        lit
    }

    fn certificate_rejection(&mut self) {
        self.engine.solver.certificate.reject();
    }

    fn certified_equality(&mut self, a: NodeId, b: NodeId, left: u32, right: u32) -> Lit {
        let left_term = TermRef::Original(self.dag.node(left).term);
        let right_term = TermRef::Original(self.dag.node(right).term);
        if let Some(lit) = self
            .engine
            .solver
            .certificate
            .equality_literal(left_term, right_term)
        {
            return lit;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        let (atom, kind) = self
            .projection
            .equality_atom(self.dag.ir_id(left), self.dag.ir_id(right));
        if a == b {
            let true_lit = self.engine.true_lit;
            if !self
                .engine
                .solver
                .certificate
                .reflexive_equality(left_term, right_term, true_lit)
            {
                self.certificate_rejection();
                return self.engine.true_lit;
            }
            self.engine
                .solver
                .theory_mut()
                .claim_atom(atom, kind, true_lit, PluginId::EUF)
                .expect("captured equality has one Hub owner");
            return self.engine.true_lit;
        }
        if let Some(binding) = self.engine.equalities.get(&key).copied() {
            if !self
                .engine
                .solver
                .certificate
                .equality_alias(left_term, right_term, binding.lit)
            {
                self.certificate_rejection();
                return binding.lit;
            }
            self.engine
                .solver
                .theory_mut()
                .claim_atom(atom, kind, binding.lit, PluginId::EUF)
                .expect("captured equality has one Hub owner");
            return binding.lit;
        }
        let var = self.new_var();
        let lit = var.pos();
        let Some(term) = self.engine.solver.certificate.fresh_boolean(
            self.projection.snapshot,
            FreshBoolean {
                operator: Operator::Equal,
                arguments: vec![left_term, right_term].into_boxed_slice(),
            },
        ) else {
            self.certificate_rejection();
            return lit;
        };
        if !self.engine.solver.certificate.atom(term, lit) {
            self.certificate_rejection();
            return lit;
        }
        if !self
            .engine
            .solver
            .certificate
            .remember_equality(left_term, right_term, lit)
        {
            self.certificate_rejection();
            return lit;
        }
        self.engine.theory_atom[var.index()] = true;
        let (atom, kind) = self
            .projection
            .equality_atom(self.dag.ir_id(left), self.dag.ir_id(right));
        self.engine
            .solver
            .theory_mut()
            .register_equality_atom(atom, kind, lit, a, b)
            .expect("captured equality has one Hub binding");
        if C::RECORD_BASE {
            self.engine
                .solver
                .certificate
                .registered_atom(atom, kind, lit);
        }
        self.engine.solver.set_theory_var(var);
        let terms = (left.min(right), left.max(right));
        self.engine
            .equalities
            .insert(key, EncodedEquality { lit, terms });
        lit
    }

    fn certified_root(
        &mut self,
        root: u32,
        occurrence: InputOccurrence,
        artifact: ArtifactId,
        metadata: &ArtifactMeta,
    ) -> Result<(), EncodeAbort> {
        let mut clause = vec![self.lit(root)];
        if !self.engine.solver.certificate.original_root(
            self.projection.snapshot,
            occurrence,
            self.dag.node(root).term,
            &mut clause,
            metadata,
        ) {
            return Err(EncodeAbort::Certificate);
        }
        if matches!(occurrence, InputOccurrence::Assumption(_)) {
            if !self.engine.solver.certificate.before_clause(
                &clause,
                ClauseSource::OriginalAssertion,
                artifact,
            ) {
                return Err(EncodeAbort::Certificate);
            }
        } else {
            self.add_clause_slice(&clause, ClauseSource::OriginalAssertion, artifact);
        }
        Ok(())
    }

    fn certified_assertion(
        &mut self,
        root: u32,
        occurrence: InputOccurrence,
        artifact: ArtifactId,
        metadata: &ArtifactMeta,
    ) -> Result<(), EncodeAbort> {
        let dag = self.dag;
        let mut clauses = Vec::new();
        let mut facts = vec![(root, true)];
        while let Some((id, positive)) = facts.pop() {
            let node = dag.node(id);
            let args = dag.args(id);
            match node.operator {
                Operator::Not => facts.push((args[0], !positive)),
                Operator::And if positive => facts.extend(args.iter().map(|&c| (c, true))),
                Operator::Or if !positive => facts.extend(args.iter().map(|&c| (c, false))),
                Operator::Implies if !positive => {
                    let (last, antecedents) = args.split_last().expect("implies arity");
                    facts.extend(antecedents.iter().map(|&c| (c, true)));
                    facts.push((*last, false));
                }
                Operator::BoolConst(value) => {
                    if value != positive {
                        clauses.push(Vec::new());
                    }
                }
                Operator::And | Operator::Or => {
                    clauses.push(
                        dag.leaves(id)
                            .iter()
                            .map(|&arg| {
                                let lit = self.lit(arg);
                                if positive {
                                    lit
                                } else {
                                    !lit
                                }
                            })
                            .collect(),
                    );
                }
                Operator::Implies => {
                    let last = args.len() - 1;
                    clauses.push(
                        args.iter()
                            .enumerate()
                            .map(|(i, &arg)| {
                                let lit = self.lit(arg);
                                if i == last {
                                    lit
                                } else {
                                    !lit
                                }
                            })
                            .collect(),
                    );
                }
                Operator::Equal | Operator::Distinct if !dag.boolean(args[0]) => {
                    let mut operands = Vec::new();
                    let mut pair = |left: u32, right: u32| {
                        let eq =
                            self.equality(self.node_cell(left), self.node_cell(right), left, right);
                        let lit = if node.operator == Operator::Equal {
                            eq
                        } else {
                            !eq
                        };
                        if positive {
                            clauses.push(vec![lit]);
                        } else {
                            operands.push(!lit);
                        }
                    };
                    if node.operator == Operator::Equal {
                        for args in args.windows(2) {
                            pair(args[0], args[1]);
                        }
                    } else {
                        for (i, &left) in args.iter().enumerate() {
                            for &right in &args[i + 1..] {
                                pair(left, right);
                            }
                        }
                    }
                    if !positive {
                        clauses.push(operands);
                    }
                }
                _ => {
                    let lit = self.lit(id);
                    clauses.push(vec![if positive { lit } else { !lit }]);
                }
            }
        }
        if self.engine.solver.certificate.failed()
            || !self.engine.solver.certificate.lowered_root(
                self.projection.snapshot,
                occurrence,
                &mut clauses,
                metadata,
            )
        {
            return Err(EncodeAbort::Certificate);
        }
        for clause in clauses {
            self.add_clause_slice(&clause, ClauseSource::OriginalAssertion, artifact);
        }
        if self.engine.solver.certificate.failed() {
            return Err(EncodeAbort::Certificate);
        }
        Ok(())
    }

    /// Marks which directions of each Boolean definition some use observes.
    fn compute_polarity(&mut self) {
        self.compute_polarity_from_roots(true);
    }

    fn compute_polarity_from_roots(&mut self, lower_roots: bool) {
        let dag = self.dag;
        if !lower_roots {
            for &id in &dag.assertions {
                self.polarity[id as usize] |= POS;
            }
        } else {
            let mut facts: Vec<(u32, bool)> = dag.assertions.iter().map(|&id| (id, true)).collect();
            while let Some((id, positive)) = facts.pop() {
                let node = dag.node(id);
                let args = dag.args(id);
                match node.operator {
                    Operator::Not => facts.push((args[0], !positive)),
                    Operator::And if positive => facts.extend(args.iter().map(|&c| (c, true))),
                    Operator::Or if !positive => facts.extend(args.iter().map(|&c| (c, false))),
                    Operator::Implies if !positive => {
                        let (last, antecedents) = args.split_last().expect("implies arity");
                        facts.extend(antecedents.iter().map(|&c| (c, true)));
                        facts.push((*last, false));
                    }
                    Operator::BoolConst(_) => {}
                    Operator::Or => args.iter().for_each(|&c| self.polarity[c as usize] |= POS),
                    Operator::And => args.iter().for_each(|&c| self.polarity[c as usize] |= NEG),
                    Operator::Implies => {
                        let (last, antecedents) = args.split_last().expect("implies arity");
                        antecedents
                            .iter()
                            .for_each(|&c| self.polarity[c as usize] |= NEG);
                        self.polarity[*last as usize] |= POS;
                    }
                    Operator::Equal | Operator::Distinct if !dag.boolean(args[0]) => {}
                    _ => self.polarity[id as usize] |= if positive { POS } else { NEG },
                }
            }
        }
        for &(term, atom) in &dag.assumption_terms {
            self.polarity[term as usize] |= BOTH;
            self.polarity[atom as usize] |= BOTH;
        }
        for id in (0..dag.len() as u32).rev() {
            let node = dag.node(id);
            let args = dag.args(id);
            if !dag.boolean(id) {
                // Uninterpreted-sort terms observe their Boolean arguments and conditions exactly.
                for &child in args {
                    if dag.boolean(child) {
                        self.polarity[child as usize] |= BOTH;
                    }
                }
                continue;
            }
            let polarity = self.polarity[id as usize];
            if polarity == 0 {
                continue;
            }
            match node.operator {
                Operator::BitVector(_) => {
                    unreachable!("bit-vector checks do not enter QF_UF encoding")
                }
                Operator::Not => self.polarity[args[0] as usize] |= flip(polarity),
                Operator::And | Operator::Or => args
                    .iter()
                    .for_each(|&c| self.polarity[c as usize] |= polarity),
                Operator::Implies => {
                    let (last, antecedents) = args.split_last().expect("implies arity");
                    antecedents
                        .iter()
                        .for_each(|&c| self.polarity[c as usize] |= flip(polarity));
                    self.polarity[*last as usize] |= polarity;
                }
                Operator::Ite => {
                    self.polarity[args[0] as usize] |= BOTH;
                    self.polarity[args[1] as usize] |= polarity;
                    self.polarity[args[2] as usize] |= polarity;
                }
                Operator::Xor | Operator::Equal | Operator::Distinct | Operator::Apply(_) => {
                    for &child in args {
                        if dag.boolean(child) {
                            self.polarity[child as usize] |= BOTH;
                        }
                    }
                }
                Operator::BoolConst(_) => {}
            }
        }
    }

    fn compute_assumption_dependencies(&mut self) {
        if self.dag.assumption_terms.is_empty() {
            return;
        }
        for &(term, atom) in &self.dag.assumption_terms {
            self.assumption_dependent[term as usize] = true;
            self.assumption_dependent[atom as usize] = true;
        }
        for id in (0..self.dag.len() as u32).rev() {
            if self.assumption_dependent[id as usize] {
                for &arg in self.dag.args(id) {
                    self.assumption_dependent[arg as usize] = true;
                }
            }
        }
    }

    fn definition_artifact(&self, id: u32) -> ArtifactId {
        if self.assumption_dependent[id as usize] {
            self.assumption_artifact
        } else {
            self.local_artifact
        }
    }

    fn emit_certificate_inputs(&mut self) -> bool {
        let snapshot = self.projection.snapshot;
        for id in 0..self.dag.len() as u32 {
            let Some(identity) = normal::certified_rewrite(self.dag, id) else {
                continue;
            };
            let artifact = self.definition_artifact(id);
            let metadata = self
                .engine
                .solver
                .artifact_metadata(artifact)
                .expect("definition artifact exists");
            if !self
                .engine
                .solver
                .certificate
                .rewrite(snapshot, self.dag, id, identity, &metadata)
            {
                return false;
            }
        }
        true
    }

    fn encode_projection(&mut self, control: &CheckControl) -> Result<(), EncodeAbort> {
        let dag = self.dag;
        for id in 0..dag.len() as u32 {
            if (id as usize).is_multiple_of(POLL_INTERVAL) {
                control.poll().map_err(EncodeAbort::Stopped)?;
            }
            if !dag.boolean(id) {
                let enode = self.encode_term(id);
                if C::ENABLED && self.engine.solver.certificate.failed() {
                    return Err(EncodeAbort::Certificate);
                }
                self.set_node(id, enode);
            } else if self.polarity[id as usize] != 0 && !dag.flattened(id) {
                let lit = self.encode_formula(id)?;
                self.lits[id as usize] = lit;
                if C::ENABLED && self.engine.solver.certificate.failed() {
                    return Err(EncodeAbort::Certificate);
                }
            }
        }
        Ok(())
    }

    /// Adds clauses that order interchangeable constants ([`symmetry`]). They preserve the
    /// satisfiability of this check's assertions and assumptions together, not equivalence: they
    /// die with the check and must be kept out of unsat cores once those exist. Returns the
    /// number of clauses.
    fn assert_symmetry_breaking(&mut self) -> usize {
        #[cfg(test)]
        if tests::SKIP_SYMMETRY_BREAKING.with(std::cell::Cell::get) {
            return 0;
        }
        if C::ENABLED {
            return self.assert_checked_symmetry_breaking();
        }
        0
    }

    fn assert_checked_symmetry_breaking(&mut self) -> usize {
        let order = (C::MEMBER_ORDER)(&self.engine.solver.certificate);
        let (breaking, witnesses) = order.orbit_restrictions(self.dag, &SymmetryBudget::default());
        if !self.engine.solver.certificate.symmetry_available(
            self.projection.snapshot,
            self.dag,
            &witnesses,
        ) {
            return 0;
        }
        let count = breaking.clauses.len();
        for (index, clause) in breaking.clauses.into_iter().enumerate() {
            let (clause, metadata) = clause.into_parts();
            self.clause.clear();
            for &(term, constant) in &clause {
                let (a, b) = (self.node_cell(term), self.node_cell(constant));
                let lit = self.equality(a, b, term, constant);
                self.clause.push(lit);
            }
            if C::ENABLED
                && (self.engine.solver.certificate.failed()
                    || !self.engine.solver.certificate.symmetry_clause(
                        self.projection.snapshot,
                        self.dag,
                        witnesses[index].as_ref().unwrap(),
                        &clause,
                        &self.clause,
                    ))
            {
                self.certificate_rejection();
                return index;
            }
            let Ok(artifact) = self
                .engine
                .solver
                .admit_artifact(self.projection.snapshot, metadata)
            else {
                self.certificate_rejection();
                return index;
            };
            self.add_clause(ClauseSource::Symmetry, artifact);
            if C::ENABLED && self.engine.solver.certificate.failed() {
                return index;
            }
        }
        count
    }

    /// Adds the equalities the assertions imply by case analysis ([`eq_learn`]) as facts.
    /// Returns the number of equalities.
    fn assert_implied_equalities(&mut self) -> Result<usize, EncodeAbort> {
        #[cfg(test)]
        if tests::SKIP_EQUALITY_LEARNING.with(std::cell::Cell::get) {
            return Ok(0);
        }
        let learned = eq_learn::implied_equalities(self.dag);
        let count = learned.len();
        for equality in learned {
            let ((a, b), metadata) = equality.into_parts();
            let certified_lit = if C::ENABLED {
                self.equality(self.node_cell(a), self.node_cell(b), a, b)
            } else {
                NO_LIT
            };
            if C::ENABLED
                && (self.engine.solver.certificate.failed()
                    || !self.engine.solver.certificate.implied_equality(
                        self.projection.snapshot,
                        self.dag,
                        a,
                        b,
                        certified_lit,
                        &metadata,
                    ))
            {
                return Err(EncodeAbort::Certificate);
            }
            let artifact = self
                .engine
                .solver
                .admit_artifact(self.projection.snapshot, metadata)
                .map_err(|_| EncodeAbort::Projection)?;
            let lit = if C::ENABLED {
                certified_lit
            } else {
                self.equality(self.node_cell(a), self.node_cell(b), a, b)
            };
            self.add_clause_slice(&[lit], ClauseSource::EqualityLearning, artifact);
            if C::ENABLED && self.engine.solver.certificate.failed() {
                return Err(EncodeAbort::Certificate);
            }
        }
        Ok(count)
    }

    /// Copies the problem size and the search counters into `stats`.
    fn record_sizes(&self, stats: &mut EngineStats) {
        stats.vars = u64::from(self.engine.solver.num_vars());
        stats.clauses = self.clauses;
        stats.sat = self.engine.solver.stats().clone();
        stats.euf = self.engine.solver.theory().stats().clone();
    }

    fn node_cell(&self, id: u32) -> NodeId {
        NodeId(self.nodes[id as usize].wrapping_sub(1))
    }

    fn set_node(&mut self, id: u32, node: NodeId) {
        self.nodes[id as usize] = node.0.wrapping_add(1);
    }

    fn proxy_cell(&self, id: u32) -> NodeId {
        NodeId(self.proxies[id as usize].wrapping_sub(1))
    }

    fn set_proxy(&mut self, id: u32, node: NodeId) {
        self.proxies[id as usize] = node.0.wrapping_add(1);
    }

    fn bool_node_cell(&self, id: u32) -> NodeId {
        NodeId(self.bool_nodes[id as usize].wrapping_sub(1))
    }

    fn set_bool_node(&mut self, id: u32, node: NodeId) {
        self.bool_nodes[id as usize] = node.0.wrapping_add(1);
    }

    fn lit(&self, id: u32) -> Lit {
        let lit = self.lits[id as usize];
        debug_assert_ne!(lit, NO_LIT, "Boolean operand without a literal");
        lit
    }

    fn arg_node(&mut self, id: u32) -> NodeId {
        if self.dag.boolean(id) {
            self.proxy(id)
        } else {
            self.node_cell(id)
        }
    }

    /// An e-graph node equal to `true` exactly when the Boolean term `id` holds.
    fn proxy(&mut self, id: u32) -> NodeId {
        let cached = self.proxy_cell(id);
        if cached != NO_NODE {
            return cached;
        }
        let term = self.dag.ir_id(id);
        let sort = self.dag.node(id).sort;
        let node = if self.bool_node_cell(id) != NO_NODE {
            self.bool_node_cell(id)
        } else {
            let lit = self.lit(id);
            if lit == self.engine.true_lit {
                let node = self.engine.solver.theory().true_node();
                self.engine
                    .solver
                    .theory_mut()
                    .bind_existing_term(term, sort, ENodeRole::Shared, node)
                    .expect("captured Boolean constant has one Hub binding")
            } else if lit == !self.engine.true_lit {
                let node = self.engine.solver.theory().false_node();
                self.engine
                    .solver
                    .theory_mut()
                    .bind_existing_term(term, sort, ENodeRole::Shared, node)
                    .expect("captured Boolean constant has one Hub binding")
            } else if let Some(node) = self.engine.solver.theory().boolean_node(lit) {
                let (atom, kind) = self.projection.boolean_atom(term);
                self.engine
                    .solver
                    .theory_mut()
                    .claim_atom(atom, kind, lit, PluginId::EUF)
                    .expect("captured Boolean atom has one Hub owner");
                if C::RECORD_BASE {
                    self.engine
                        .solver
                        .certificate
                        .registered_atom(atom, kind, lit);
                }
                let binding = self.engine.solver.theory_mut().bind_existing_term(
                    term,
                    sort,
                    ENodeRole::Shared,
                    node,
                );
                binding.expect("captured Boolean proxy has one Hub binding")
            } else {
                let proxy = self.fresh_constant(term, sort);
                let var = if !lit.is_negated() && !self.engine.theory_atom[lit.var().index()] {
                    lit.var()
                } else {
                    let var = self.new_var();
                    let artifact = self.definition_artifact(id);
                    if C::ENABLED {
                        if !self
                            .engine
                            .solver
                            .certificate
                            .atom(TermRef::Original(self.dag.node(id).term), var.pos())
                        {
                            self.certificate_rejection();
                            return proxy;
                        }
                        let mut clauses = vec![vec![var.neg(), lit], vec![var.pos(), !lit]];
                        let metadata = self
                            .engine
                            .solver
                            .artifact_metadata(artifact)
                            .expect("definition artifact exists");
                        if !self.engine.solver.certificate.proxy_alias(
                            self.projection.snapshot,
                            TermRef::Original(self.dag.node(id).term),
                            var.pos(),
                            lit,
                            &mut clauses,
                            &metadata,
                        ) {
                            self.certificate_rejection();
                            return proxy;
                        }
                        for clause in clauses {
                            self.add_clause_slice(&clause, ClauseSource::ProxyDefinition, artifact);
                        }
                    } else {
                        self.add_clause_slice(&[var.neg(), lit], ClauseSource::Encoding, artifact);
                        self.add_clause_slice(&[var.pos(), !lit], ClauseSource::Encoding, artifact);
                    }
                    var
                };
                self.engine.theory_atom[var.index()] = true;
                let (atom, kind) = self.projection.boolean_atom(term);
                let registration = self.engine.solver.theory_mut().register_boolean_atom(
                    atom,
                    kind,
                    var.pos(),
                    proxy,
                );
                registration.expect("captured Boolean atom has one Hub binding");
                if C::RECORD_BASE {
                    self.engine
                        .solver
                        .certificate
                        .registered_atom(atom, kind, var.pos());
                }
                self.engine.solver.set_theory_var(var);
                proxy
            }
        };
        self.set_proxy(id, node);
        node
    }

    fn encode_term(&mut self, id: u32) -> NodeId {
        let dag = self.dag;
        let node = dag.node(id);
        let args = dag.args(id);
        match node.operator {
            Operator::Apply(declaration) => self.app(id, declaration, args),
            Operator::Ite => {
                let artifact = self.definition_artifact(id);
                let condition = self.lit(args[0]);
                let then = self.node_cell(args[1]);
                let otherwise = self.node_cell(args[2]);
                if condition == self.engine.true_lit || then == otherwise {
                    return self.bind_shared(id, then);
                }
                if condition == !self.engine.true_lit {
                    return self.bind_shared(id, otherwise);
                }
                let fresh = self.fresh_constant(dag.ir_id(id), node.sort);
                self.fresh_ites[id as usize] = true;
                let then_eq = self.equality(fresh, then, id, args[1]);
                let else_eq = self.equality(fresh, otherwise, id, args[2]);
                if C::ENABLED {
                    let mut clauses = vec![vec![!condition, then_eq], vec![condition, else_eq]];
                    let metadata = self
                        .engine
                        .solver
                        .artifact_metadata(artifact)
                        .expect("definition artifact exists");
                    if !self.engine.solver.certificate.term_ite(
                        self.projection.snapshot,
                        TermRef::Original(node.term),
                        &mut clauses,
                        &metadata,
                    ) {
                        self.certificate_rejection();
                        return fresh;
                    }
                    for clause in clauses {
                        self.add_clause_slice(&clause, ClauseSource::TermIteDefinition, artifact);
                    }
                } else {
                    self.add_clause_slice(&[!condition, then_eq], ClauseSource::Encoding, artifact);
                    self.add_clause_slice(&[condition, else_eq], ClauseSource::Encoding, artifact);
                }
                fresh
            }
            operator => unreachable!("{operator:?} has Boolean sort"),
        }
    }

    fn bind_certificate_nodes(&mut self) {
        if !C::CHECK_TRANSIENT {
            return;
        }
        for id in 0..self.dag.len() as u32 {
            let data = self.dag.node(id);
            let term = match data.operator {
                Operator::BoolConst(value) => crate::certify::QfUfNode::Bool(value),
                _ => crate::certify::QfUfNode::Term(TermRef::Original(data.term)),
            };
            for node in [
                self.node_cell(id),
                self.proxy_cell(id),
                self.bool_node_cell(id),
            ] {
                if node != NO_NODE {
                    self.engine
                        .solver
                        .theory_mut()
                        .bind_certificate_node(node, term);
                }
            }
        }
    }

    fn bind_shared(&mut self, id: u32, node: NodeId) -> NodeId {
        self.engine
            .solver
            .theory_mut()
            .bind_existing_term(
                self.dag.ir_id(id),
                self.dag.node(id).sort,
                ENodeRole::Shared,
                node,
            )
            .expect("captured shared term has one Hub binding")
    }

    fn encode_formula(&mut self, id: u32) -> Result<Lit, EncodeAbort> {
        let dag = self.dag;
        let node = dag.node(id);
        let args = dag.args(id);
        let polarity = self.polarity[id as usize];
        let artifact = self.definition_artifact(id);
        let term = TermRef::Original(node.term);
        if C::ENABLED {
            self.capturing_definition = true;
            self.definition_clauses.clear();
            self.definition_auxiliaries.clear();
        }
        let result = match node.operator {
            Operator::BitVector(_) => return Err(EncodeAbort::Certificate),
            Operator::BoolConst(value) => {
                if value {
                    self.engine.true_lit
                } else {
                    !self.engine.true_lit
                }
            }
            Operator::Not => !self.lit(args[0]),
            Operator::And => self.define_and_with(polarity, artifact, |this, operands| {
                this.push_leaves(id, false, operands);
            }),
            Operator::Or => !self.define_and_with(flip(polarity), artifact, |this, operands| {
                this.push_leaves(id, true, operands);
            }),
            Operator::Implies => {
                let (last, antecedents) = args.split_last().expect("implies arity");
                !self.define_and_with(flip(polarity), artifact, |this, operands| {
                    operands.extend(antecedents.iter().map(|&c| this.lit(c)));
                    operands.push(!this.lit(*last));
                })
            }
            Operator::Xor => {
                let mut acc = self.lit(args[0]);
                for &child in &args[1..] {
                    let operand = self.lit(child);
                    acc = self.define_xor(acc, operand, artifact);
                }
                acc
            }
            Operator::Equal if dag.boolean(args[0]) => {
                self.define_and_with(polarity, artifact, |this, operands| {
                    for pair in args.windows(2) {
                        let (a, b) = (this.lit(pair[0]), this.lit(pair[1]));
                        operands.push(!this.define_xor(a, b, artifact));
                    }
                })
            }
            Operator::Distinct if dag.boolean(args[0]) => {
                if args.len() > 2 {
                    !self.engine.true_lit
                } else {
                    let (a, b) = (self.lit(args[0]), self.lit(args[1]));
                    self.define_xor(a, b, artifact)
                }
            }
            Operator::Equal => self.define_and_with(polarity, artifact, |this, operands| {
                for pair in args.windows(2) {
                    let (a, b) = (this.node_cell(pair[0]), this.node_cell(pair[1]));
                    operands.push(this.equality(a, b, pair[0], pair[1]));
                }
            }),
            Operator::Distinct => self.define_and_with(polarity, artifact, |this, operands| {
                for (i, &a) in args.iter().enumerate() {
                    for &b in &args[i + 1..] {
                        let lit = this.equality(this.node_cell(a), this.node_cell(b), a, b);
                        operands.push(!lit);
                    }
                }
            }),
            Operator::Ite => {
                let condition = self.lit(args[0]);
                let then = self.lit(args[1]);
                let otherwise = self.lit(args[2]);
                self.define_ite(condition, then, otherwise, polarity, artifact)
            }
            Operator::Apply(declaration) => {
                if args.is_empty() {
                    let var = self.new_var();
                    self.engine.solver.freeze_var(var);
                    let lit = var.pos();
                    if C::ENABLED
                        && !self
                            .engine
                            .solver
                            .certificate
                            .atom(TermRef::Original(node.term), lit)
                    {
                        return Err(EncodeAbort::Certificate);
                    }
                    let (atom, kind) = self.projection.boolean_atom(dag.ir_id(id));
                    self.engine
                        .solver
                        .theory_mut()
                        .claim_atom(atom, kind, lit, PluginId::EUF)
                        .expect("captured Boolean atom has one Hub owner");
                    if C::RECORD_BASE {
                        self.engine
                            .solver
                            .certificate
                            .registered_atom(atom, kind, lit);
                    }
                    if C::ENABLED {
                        self.capturing_definition = false;
                    }
                    return Ok(lit);
                }
                let app = self.app(id, declaration, args);
                self.set_bool_node(id, app);
                let slot = app.0 as usize;
                if slot >= self.engine.bool_atoms.len() {
                    self.engine.bool_atoms.resize(slot + 1, NO_LIT);
                }
                if self.engine.bool_atoms[slot] != NO_LIT {
                    let lit = self.engine.bool_atoms[slot];
                    if C::ENABLED && !self.engine.solver.certificate.alias(term, lit) {
                        return Err(EncodeAbort::Certificate);
                    }
                    let (atom, kind) = self.projection.boolean_atom(dag.ir_id(id));
                    self.engine
                        .solver
                        .theory_mut()
                        .claim_atom(atom, kind, lit, PluginId::EUF)
                        .expect("captured Boolean atom has one Hub owner");
                    if C::RECORD_BASE {
                        self.engine
                            .solver
                            .certificate
                            .registered_atom(atom, kind, lit);
                    }
                    if C::ENABLED {
                        self.capturing_definition = false;
                    }
                    return Ok(lit);
                }
                let var = self.new_var();
                self.engine.theory_atom[var.index()] = true;
                if C::ENABLED
                    && !self
                        .engine
                        .solver
                        .certificate
                        .atom(TermRef::Original(node.term), var.pos())
                {
                    return Err(EncodeAbort::Certificate);
                }
                let (atom, kind) = self.projection.boolean_atom(dag.ir_id(id));
                self.engine
                    .solver
                    .theory_mut()
                    .register_boolean_atom(atom, kind, var.pos(), app)
                    .expect("captured Boolean atom has one Hub binding");
                if C::RECORD_BASE {
                    self.engine
                        .solver
                        .certificate
                        .registered_atom(atom, kind, var.pos());
                }
                self.engine.solver.set_theory_var(var);
                self.engine.bool_atoms[slot] = var.pos();
                var.pos()
            }
        };
        if C::ENABLED && !matches!(node.operator, Operator::Apply(_)) {
            self.capturing_definition = false;
            let mut clauses = std::mem::take(&mut self.definition_clauses);
            let auxiliaries = std::mem::take(&mut self.definition_auxiliaries);
            let metadata = self
                .engine
                .solver
                .artifact_metadata(artifact)
                .expect("definition artifact exists");
            if self.engine.solver.certificate.failed()
                || !self.engine.solver.certificate.default_definition(
                    self.projection.snapshot,
                    DefaultDefinition {
                        term,
                        lit: result,
                        auxiliaries: &auxiliaries,
                        direction: match polarity {
                            POS => DefinitionDirection::Forward,
                            NEG => DefinitionDirection::Reverse,
                            BOTH => DefinitionDirection::Both,
                            _ => unreachable!("encoded formula has an observed polarity"),
                        },
                        clauses: &mut clauses,
                    },
                    &metadata,
                )
            {
                return Err(EncodeAbort::Certificate);
            }
            for clause in &clauses {
                self.add_clause_slice(clause, ClauseSource::BooleanDefinition, artifact);
            }
            clauses.clear();
            self.definition_clauses = clauses;
            self.definition_auxiliaries = auxiliaries;
            if self.engine.solver.certificate.failed() {
                return Err(EncodeAbort::Certificate);
            }
        }

        if C::ENABLED {
            self.capturing_definition = false;
        }
        Ok(result)
    }

    /// The application of `declaration` to the e-graph nodes of `args`.
    fn app(&mut self, id: u32, declaration: Declaration, args: &[u32]) -> NodeId {
        let func = self.func(declaration);
        let mut children = std::mem::take(&mut self.children);
        children.clear();
        for &child in args {
            let child = self.arg_node(child);
            children.push(child);
        }
        #[cfg(test)]
        if children.len() == 2 && certificate_fault("uf-swapped-arguments") {
            children.swap(0, 1);
        }
        let app = self
            .engine
            .solver
            .theory_mut()
            .intern_term(
                self.dag.ir_id(id),
                self.dag.node(id).sort,
                ENodeRole::Uf,
                func,
                &children,
            )
            .expect("captured UF term has one Hub binding");
        self.children = children;
        app
    }

    /// Adds the literals of `id`'s [`Dag::leaves`] to `operands`, negated when `negate`.
    fn push_leaves(&self, id: u32, negate: bool, operands: &mut Vec<Lit>) {
        operands.extend(self.dag.leaves(id).iter().map(|&leaf| {
            let lit = self.lit(leaf);
            if negate {
                !lit
            } else {
                lit
            }
        }));
    }

    fn record_gate(&mut self, lit: Lit, operator: Operator, operands: &[Lit]) {
        if !C::ENABLED {
            return;
        }
        let arguments = operands
            .iter()
            .map(|&operand| {
                self.engine
                    .solver
                    .certificate
                    .literal_term(self.projection.snapshot, operand)
            })
            .collect::<Option<Vec<_>>>();
        let Some(term) = arguments.and_then(|arguments| {
            self.engine.solver.certificate.fresh_boolean(
                self.projection.snapshot,
                FreshBoolean {
                    operator,
                    arguments: arguments.into_boxed_slice(),
                },
            )
        }) else {
            self.certificate_rejection();
            return;
        };
        if !self.engine.solver.certificate.atom(term, lit) {
            self.certificate_rejection();
            return;
        }
        self.definition_auxiliaries.push((lit, term));
    }

    /// [`Self::define_and`] of the operands that `fill` pushes.
    fn define_and_with(
        &mut self,
        polarity: u8,
        artifact: ArtifactId,
        fill: impl FnOnce(&mut Self, &mut Vec<Lit>),
    ) -> Lit {
        let mut operands = std::mem::take(&mut self.operands);
        operands.clear();
        fill(self, &mut operands);
        let lit = self.define_and(&mut operands, polarity, artifact);
        self.operands = operands;
        lit
    }

    /// A literal for the conjunction of `operands`, defined in the directions `polarity`
    /// requests; `operands` is left in an unspecified state.
    fn define_and(&mut self, operands: &mut Vec<Lit>, polarity: u8, artifact: ArtifactId) -> Lit {
        let (true_lit, false_lit) = (self.engine.true_lit, !self.engine.true_lit);
        if operands.contains(&false_lit) {
            return false_lit;
        }
        operands.retain(|&lit| lit != true_lit);
        operands.sort_unstable();
        operands.dedup();
        if operands.windows(2).any(|pair| pair[0] == !pair[1]) {
            return false_lit;
        }
        match operands.len() {
            0 => return true_lit,
            1 => return operands[0],
            _ => {}
        }
        let t = self.new_var().pos();
        if C::ENABLED {
            self.record_gate(t, Operator::And, operands);
        }
        if polarity & POS != 0 {
            for &lit in operands.iter() {
                self.add_clause_slice(&[!t, lit], ClauseSource::Encoding, artifact);
            }
        }
        if polarity & NEG != 0 {
            self.clause.clear();
            self.clause.push(t);
            self.clause.extend(operands.iter().map(|&lit| !lit));
            self.add_clause(ClauseSource::Encoding, artifact);
        }
        t
    }

    fn define_xor(&mut self, a: Lit, b: Lit, artifact: ArtifactId) -> Lit {
        if a == b {
            return !self.engine.true_lit;
        }
        if a == !b {
            return self.engine.true_lit;
        }
        if a == self.engine.true_lit {
            return !b;
        }
        if a == !self.engine.true_lit {
            return b;
        }
        if b == self.engine.true_lit {
            return !a;
        }
        if b == !self.engine.true_lit {
            return a;
        }
        let t = self.new_var().pos();
        if C::ENABLED {
            self.record_gate(t, Operator::Xor, &[a, b]);
        }
        self.add_clause_slice(&[!t, a, b], ClauseSource::Encoding, artifact);
        self.add_clause_slice(&[!t, !a, !b], ClauseSource::Encoding, artifact);
        self.add_clause_slice(&[t, !a, b], ClauseSource::Encoding, artifact);
        self.add_clause_slice(&[t, a, !b], ClauseSource::Encoding, artifact);
        t
    }

    fn define_ite(
        &mut self,
        condition: Lit,
        then: Lit,
        otherwise: Lit,
        polarity: u8,
        artifact: ArtifactId,
    ) -> Lit {
        if condition == self.engine.true_lit || then == otherwise {
            return then;
        }
        if condition == !self.engine.true_lit {
            return otherwise;
        }
        let t = self.new_var().pos();
        if C::ENABLED {
            self.record_gate(t, Operator::Ite, &[condition, then, otherwise]);
        }
        if polarity & POS != 0 {
            self.add_clause_slice(&[!t, !condition, then], ClauseSource::Encoding, artifact);
            self.add_clause_slice(
                &[!t, condition, otherwise],
                ClauseSource::Encoding,
                artifact,
            );
        }
        if polarity & NEG != 0 {
            self.add_clause_slice(&[t, !condition, !then], ClauseSource::Encoding, artifact);
            self.add_clause_slice(
                &[t, condition, !otherwise],
                ClauseSource::Encoding,
                artifact,
            );
        }
        t
    }

    /// Adds an assertion as clauses, splitting top-level conjunctions.
    fn assert_fact(&mut self, root: u32, artifact: ArtifactId) {
        let dag = self.dag;
        let mut facts = std::mem::take(&mut self.facts);
        facts.clear();
        facts.push((root, true));
        while let Some((id, positive)) = facts.pop() {
            let node = dag.node(id);
            let args = dag.args(id);
            match node.operator {
                Operator::Not => facts.push((args[0], !positive)),
                Operator::And if positive => facts.extend(args.iter().map(|&c| (c, true))),
                Operator::Or if !positive => facts.extend(args.iter().map(|&c| (c, false))),
                Operator::Implies if !positive => {
                    let (last, antecedents) = args.split_last().expect("implies arity");
                    facts.extend(antecedents.iter().map(|&c| (c, true)));
                    facts.push((*last, false));
                }
                Operator::BoolConst(value) => {
                    if value != positive {
                        self.add_clause_slice(&[], ClauseSource::OriginalAssertion, artifact);
                    }
                }
                Operator::Or | Operator::And => {
                    self.clause.clear();
                    for &leaf in dag.leaves(id) {
                        let lit = self.lit(leaf);
                        self.clause.push(if positive { lit } else { !lit });
                    }
                    self.add_clause(ClauseSource::OriginalAssertion, artifact);
                }
                Operator::Implies => {
                    let (last, antecedents) = args.split_last().expect("implies arity");
                    self.clause.clear();
                    for &c in antecedents {
                        let lit = self.lit(c);
                        self.clause.push(!lit);
                    }
                    let lit = self.lit(*last);
                    self.clause.push(lit);
                    self.add_clause(ClauseSource::OriginalAssertion, artifact);
                }
                Operator::Equal if !dag.boolean(args[0]) => {
                    self.clause.clear();
                    for pair in args.windows(2) {
                        let (a, b) = (self.node_cell(pair[0]), self.node_cell(pair[1]));
                        let eq = self.equality(a, b, pair[0], pair[1]);
                        if positive {
                            self.add_clause_slice(&[eq], ClauseSource::OriginalAssertion, artifact);
                        } else {
                            self.clause.push(!eq);
                        }
                    }
                    if !positive {
                        self.add_clause(ClauseSource::OriginalAssertion, artifact);
                    }
                }
                Operator::Distinct if !dag.boolean(args[0]) => {
                    self.clause.clear();
                    for (i, &a) in args.iter().enumerate() {
                        for &b in &args[i + 1..] {
                            let eq = self.equality(self.node_cell(a), self.node_cell(b), a, b);
                            if positive {
                                self.add_clause_slice(
                                    &[!eq],
                                    ClauseSource::OriginalAssertion,
                                    artifact,
                                );
                            } else {
                                self.clause.push(eq);
                            }
                        }
                    }
                    if !positive {
                        self.add_clause(ClauseSource::OriginalAssertion, artifact);
                    }
                }
                _ => {
                    let lit = self.lit(id);
                    self.add_clause_slice(
                        &[if positive { lit } else { !lit }],
                        ClauseSource::OriginalAssertion,
                        artifact,
                    );
                }
            }
        }
        self.facts = facts;
    }

    fn assumption_lits(&self) -> Vec<Lit> {
        if C::ENABLED {
            return self
                .dag
                .assumption_terms
                .iter()
                .map(|&(term, _)| self.lit(term))
                .collect();
        }
        self.dag
            .assumptions
            .iter()
            .map(|&(atom, negated)| {
                let lit = self.lit(atom);
                if negated {
                    !lit
                } else {
                    lit
                }
            })
            .collect()
    }

    fn model_true(&self, lit: Lit) -> bool {
        self.engine.solver.model_value(lit) == LBool::True
    }

    /// Values of every DAG term in the solver's model, evaluated bottom-up from atoms and classes.
    #[cfg(any(test, feature = "certify"))]
    fn ground_export(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<Option<Box<[super::reconstruct::GroundExport; 1]>>, StopReason> {
        let hub = self.engine.solver.theory();
        let mut seen = FxHashMap::default();
        let mut roots = Vec::new();
        let mut undefined = Vec::new();
        for id in 0..self.dag.len() as u32 {
            control.poll()?;
            if self.dag.boolean(id) {
                let lit = self.lits[id as usize];
                if !matches!(self.dag.node(id).operator, Operator::BoolConst(_))
                    && (lit == NO_LIT || self.engine.solver.model_value(lit) == LBool::Undef)
                {
                    if let Some(index) = snapshot.ir_query_index(self.dag.ir_id(id)) {
                        undefined.try_reserve(1).map_err(|_| {
                            control
                                .exhaust(crate::check_control::ResourceKind::Memory)
                                .unwrap_err()
                        })?;
                        undefined.push(index);
                    }
                }
            } else {
                let Ok(value) = hub.value(self.dag.ir_id(id)) else {
                    return Ok(None);
                };
                let TheoryValueKind::EClass(root) = value.kind else {
                    return Ok(None);
                };
                seen.try_reserve(1).map_err(|_| {
                    control
                        .exhaust(crate::check_control::ResourceKind::Memory)
                        .unwrap_err()
                })?;
                if seen.insert(root, ()).is_none() {
                    roots.try_reserve(1).map_err(|_| {
                        control
                            .exhaust(crate::check_control::ResourceKind::Memory)
                            .unwrap_err()
                    })?;
                    roots.push(root.0);
                }
            }
        }
        undefined.sort_unstable();
        let export = super::reconstruct::GroundExport {
            roots,
            disequalities: hub.saved_disequalities(control)?,
            undefined,
        };
        Ok(Some(export.boxed(control)?))
    }

    fn ground_values(&self) -> Vec<u32> {
        let mut values = Vec::with_capacity(self.dag.len());
        let dag = self.dag;
        let hub = self.engine.solver.theory();
        let mut truth = vec![false; dag.len()];
        let mut roots = vec![NO_NODE; dag.len()];
        let mut ordinals: FxHashMap<NodeId, u32> = FxHashMap::default();
        let mut classes = Vec::new();
        for id in 0..dag.len() as u32 {
            let node = dag.node(id);
            let args = dag.args(id);
            if !dag.boolean(id) {
                let value = hub
                    .value(dag.ir_id(id))
                    .expect("modeled term has one typed Hub value");
                debug_assert_eq!(value.sort, node.sort);
                let TheoryValueKind::EClass(root) = value.kind else {
                    unreachable!("QF_UF non-Boolean terms have equality-class values")
                };
                roots[id as usize] = root;
                let next = ordinals.len() as u32;
                values.push(*ordinals.entry(root).or_insert(next));
                continue;
            }
            let value = |child: &u32| truth[*child as usize];
            let holds = match node.operator {
                Operator::BitVector(_) => {
                    unreachable!("bit-vector checks do not enter QF_UF evaluation")
                }
                Operator::BoolConst(value) => value,
                Operator::Not => !truth[args[0] as usize],
                Operator::And => args.iter().all(value),
                Operator::Or => args.iter().any(value),
                Operator::Implies => {
                    let (last, antecedents) = args.split_last().expect("implies arity");
                    !antecedents.iter().all(value) || truth[*last as usize]
                }
                Operator::Xor => args.iter().filter(|c| value(c)).count() % 2 == 1,
                Operator::Equal if dag.boolean(args[0]) => args
                    .windows(2)
                    .all(|pair| value(&pair[0]) == value(&pair[1])),
                Operator::Distinct if dag.boolean(args[0]) => {
                    args.len() == 2 && value(&args[0]) != value(&args[1])
                }
                Operator::Equal => args
                    .windows(2)
                    .all(|pair| roots[pair[0] as usize] == roots[pair[1] as usize]),
                Operator::Distinct => {
                    classes.clear();
                    classes.extend(args.iter().map(|&c| roots[c as usize]));
                    classes.sort_unstable();
                    classes.windows(2).all(|pair| pair[0] != pair[1])
                }
                Operator::Ite => {
                    if truth[args[0] as usize] {
                        truth[args[1] as usize]
                    } else {
                        truth[args[2] as usize]
                    }
                }
                Operator::Apply(_) => self.model_true(self.lit(id)),
            };
            truth[id as usize] = holds;
            values.push(u32::from(holds));
        }
        values
    }

    fn reconstruction_log(
        &self,
        ids: &ArtifactIdMap,
    ) -> Result<ReconstructionLog, super::artifact::ArtifactError> {
        let mut log = ReconstructionLog::for_artifacts(self.projection.snapshot, ids.identity());
        let mut boolean_definitions = Vec::new();
        let mut fresh_ites = Vec::new();
        for id in 0..self.dag.len() as u32 {
            let slot = AnswerSlotId::from_index(id as usize);
            let artifact = ids.answer_id(self.definition_artifact(id))?;
            log.project_identity(artifact);
            if self.dag.boolean(id)
                && (self.lits[id as usize] != NO_LIT || self.proxy_cell(id) != NO_NODE)
            {
                boolean_definitions.push(BooleanDefinition::new(&log, slot, artifact));
            }
            if self.fresh_ites[id as usize] {
                let args = self.dag.args(id);
                fresh_ites.push(FreshIteDefinition::new(
                    &log,
                    slot,
                    [args[0], args[1], args[2]],
                    artifact,
                ));
            }
        }
        log.push_definitions(self.projection.snapshot, boolean_definitions, fresh_ites);
        Ok(log)
    }
}

impl<C: CertificateEmission> Encoder<'_, C> {
    fn encode(&mut self, control: &CheckControl) -> Result<(), EncodeAbort> {
        if C::ENABLED && self.engine.solver.certificate.failed() {
            return Err(EncodeAbort::Certificate);
        }
        self.compute_polarity();
        self.compute_assumption_dependencies();
        if C::ENABLED && !self.emit_certificate_inputs() {
            return Err(EncodeAbort::Certificate);
        }
        self.encode_projection(control)?;
        let dag = self.dag;
        for index in 0..dag.assertions.len() {
            if C::ENABLED {
                let artifact = self.assertion_artifacts[index];
                let metadata = self
                    .engine
                    .solver
                    .artifact_metadata(artifact)
                    .expect("assertion artifact exists");
                let [source] = metadata.provenance().as_slice() else {
                    return Err(EncodeAbort::Certificate);
                };
                self.certified_assertion(
                    dag.assertions[index],
                    InputOccurrence::Assertion(*source),
                    artifact,
                    &metadata,
                )?;
            } else {
                self.assert_fact(dag.assertions[index], self.assertion_artifacts[index]);
            }
        }
        if C::ENABLED {
            for (ordinal, &(term, _)) in dag.assumption_terms.iter().enumerate() {
                let metadata = dag.assumption_metadata(ordinal);
                self.certified_root(
                    term,
                    InputOccurrence::Assumption(ordinal as u32),
                    self.assumption_artifact,
                    metadata,
                )?;
            }
            if self.engine.solver.certificate.failed() {
                return Err(EncodeAbort::Certificate);
            }
        }
        Ok(())
    }

    fn into_candidate(
        mut self,
        snapshot: &QuerySnapshot,
        values: Vec<u32>,
    ) -> (Result<EngineCandidate, super::artifact::ArtifactError>, C) {
        if let Err(error) = self.candidate.validate_for(&self.engine.solver) {
            return (Err(error), self.engine.solver.certificate);
        }
        let candidate = self
            .engine
            .solver
            .take_checked_artifacts(snapshot)
            .and_then(|exported| {
                self.reconstruction_log(&exported.ids)
                    .map(|reconstruction| {
                        EngineCandidate::new(values, reconstruction, exported.ledger)
                    })
            });
        self.engine.solver.park_check_remains(snapshot);
        (candidate, self.engine.solver.certificate)
    }

    fn into_artifacts(
        self,
        snapshot: &QuerySnapshot,
    ) -> (
        Result<CheckedArtifactLedger, super::artifact::ArtifactError>,
        C,
    ) {
        if let Err(error) = self.candidate.validate_for(&self.engine.solver) {
            return (Err(error), self.engine.solver.certificate);
        }
        self.engine.solver.into_checked_artifacts(snapshot)
    }

    #[inline(always)]
    fn abort_answer(
        self,
        answer: EngineAnswer<C::Failure>,
        control: &CheckControl,
    ) -> (EngineAnswer<C::Failure>, C) {
        let answer = if C::CHECK_TRANSIENT {
            match self.engine.solver.unknown_reason() {
                Some(SolveUnknown::Certificate(error)) => EngineAnswer::CertificateFailure(error),
                Some(SolveUnknown::Artifact(error)) => EngineAnswer::Rejected(error),
                _ => answer,
            }
        } else {
            answer
        };
        if C::ENABLED && control.poll().is_err() {
            let (certificate, solver) = self
                .engine
                .solver
                .into_certificate_and_disposal(TheoryHub::new_uf_only());
            let certificate = certificate.into_consumer();
            let disposal = (solver, self.engine.equalities, self.candidate);
            #[cfg(test)]
            let disposal = (disposal, self.submitted_clauses);
            crate::check_control::defer_drop(disposal);
            (answer, certificate)
        } else {
            (answer, self.engine.solver.certificate)
        }
    }
}

#[cfg(feature = "two-worker")]
mod worker_base;
#[cfg(feature = "two-worker")]
#[cfg_attr(
    not(test),
    allow(unused_imports, reason = "Only tests start the second worker.")
)]
pub(crate) use worker_base::build_worker_base;

/// The time since `mark`, which moves to now.
fn lap(mark: &mut Instant) -> Duration {
    #[allow(clippy::disallowed_methods, reason = "R B136")]
    let now = Instant::now();
    #[allow(clippy::disallowed_methods, reason = "R B137")]
    let elapsed = now.duration_since(*mark);
    *mark = now;
    elapsed
}

#[cfg(test)]
std::thread_local! {
    static ENGINE_SEARCH_SLOT_EMPTY: std::cell::RefCell<Vec<bool>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Decides the query with the CDCL(T) engine, recording pass times and sizes in `stats`.
#[allow(
    dead_code,
    reason = "The disabled entry remains available to independent engine tests."
)]
pub(crate) fn solve(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> EngineAnswer {
    solve_with_certificate(snapshot, control, stats, DeferredJoinSink).0
}

/// Search the private quantified ground view with optional model guidance.
#[cfg(any(test, feature = "certify"))]
pub(crate) fn solve_for_quantified_ground(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> EngineAnswer {
    solve_with_capture(snapshot, control, stats, DeferredJoinSink, true).0
}

/// Decides a query with Lemma checking and returns its accepted terminal evidence.
pub(crate) fn solve_checked(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    Option<UnsatEvidenceLevel>,
) {
    if let Err(reason) = control.poll() {
        return (EngineAnswer::Stopped(reason), None);
    }
    let mut certificate = CheckingCertificate::new(snapshot);
    #[cfg(test)]
    {
        certificate.record_history.set(false);
    }
    certificate.control = Some(control);
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    let (answer, evidence) = certificate.finish_answer(answer);
    #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
    let mut answer = answer;
    #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
    if let EngineAnswer::Sat(candidate) = &mut answer {
        let table = snapshot.term_table();
        if let Some(&root) = table.assertion_nodes().iter().find(|&&root| {
            table.node(root).sort == snapshot.bool_sort()
                && matches!(table.node(root).operator, Operator::Apply(_))
                && table.args(root).is_empty()
        }) {
            if certificate_fault("sat-model") {
                candidate.set_value_for_test(root as usize, 0);
            }
        }
    }
    (answer, evidence)
}

/// Checks captured emissions with the full checking certificate, which also checks every learned
/// clause by reverse unit propagation; an UNSAT reports `Full` acceptance.
#[cfg(feature = "certify")]
pub(crate) fn solve_checked_full(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    Option<UnsatEvidenceLevel>,
) {
    if let Err(reason) = control.poll() {
        return (EngineAnswer::Stopped(reason), None);
    }
    let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        snapshot,
        UnsatEvidenceLevel::Full,
    );
    certificate.control = Some(control);
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    certificate.finish_answer(answer)
}

#[cfg(any(test, feature = "certify"))]
#[allow(
    dead_code,
    reason = "internal entry for selecting the requested evidence level"
)]
pub(crate) fn solve_with_evidence(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    level: UnsatEvidenceLevel,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    Option<crate::certify::TransientSite>,
) {
    match level {
        UnsatEvidenceLevel::Full => {
            let certificate =
                CheckingCertificate::<sat::certificate::ProofIds>::with_level(snapshot, level);
            let (answer, certificate) =
                solve_with_certificate(snapshot, control, stats, certificate);
            (answer, certificate.last_transient_site)
        }
        UnsatEvidenceLevel::Trusted | UnsatEvidenceLevel::Lemma => {
            let certificate =
                CheckingCertificate::<sat::certificate::NoLrat>::with_level(snapshot, level);
            let (answer, certificate) =
                solve_with_certificate(snapshot, control, stats, certificate);
            (answer, certificate.last_transient_site)
        }
    }
}

fn solve_with_certificate<C: CertificateEmission>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    certificate: C,
) -> (EngineAnswer<C::Failure>, C) {
    solve_with_capture(
        snapshot,
        control,
        stats,
        certificate,
        #[cfg(any(test, feature = "certify"))]
        false,
    )
}

fn solve_with_capture<C: CertificateEmission>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    certificate: C,
    #[cfg(any(test, feature = "certify"))] capture_ground: bool,
) -> (EngineAnswer<C::Failure>, C) {
    #[allow(clippy::disallowed_methods, reason = "R B145")]
    let mut mark = Instant::now();
    let dag = match Dag::build(snapshot, control) {
        Ok(dag) => dag,
        Err(reason) => return (EngineAnswer::Stopped(reason), certificate),
    };
    stats.dag_time = lap(&mut mark);
    stats.dag_nodes = dag.len() as u64;
    let result = solve_with_dag_capture(
        snapshot,
        control,
        stats,
        certificate,
        &dag,
        &mut mark,
        #[cfg(any(test, feature = "certify"))]
        capture_ground,
    );
    if C::ENABLED && control.poll().is_err() {
        crate::check_control::defer_drop(dag);
    }
    result
}

#[cfg(all(test, feature = "two-worker"))]
fn solve_with_dag<C: CertificateEmission>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    certificate: C,
    dag: &Dag,
    mark: &mut Instant,
) -> (EngineAnswer<C::Failure>, C) {
    solve_with_dag_capture(
        snapshot,
        control,
        stats,
        certificate,
        dag,
        mark,
        #[cfg(any(test, feature = "certify"))]
        false,
    )
}

fn solve_with_dag_capture<C: CertificateEmission>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    certificate: C,
    dag: &Dag,
    mark: &mut Instant,
    #[cfg(any(test, feature = "certify"))] capture_ground: bool,
) -> (EngineAnswer<C::Failure>, C) {
    #[cfg_attr(not(any(test, feature = "certify")), allow(unused_mut))]
    let mut encoder = match Encoder::new_with_certificate(snapshot, dag, certificate) {
        Ok(encoder) => encoder,
        Err(certificate) => return (EngineAnswer::Incomplete, certificate),
    };
    #[cfg(any(test, feature = "certify"))]
    {
        encoder.capture_ground = capture_ground;
    }
    solve_with_encoder(snapshot, control, stats, encoder, mark)
}

#[cfg(test)]
pub(crate) fn take_engine_search_slot_empty_observations_for_test() -> Vec<bool> {
    ENGINE_SEARCH_SLOT_EMPTY.with(|cell| std::mem::take(&mut *cell.borrow_mut()))
}

fn solve_with_encoder<C: CertificateEmission>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    mut encoder: Encoder<'_, C>,
    mark: &mut Instant,
) -> (EngineAnswer<C::Failure>, C) {
    #[cfg(test)]
    ENGINE_SEARCH_SLOT_EMPTY.with(|cell| {
        let arena = snapshot.ir_arena().expect("engine query has an IR arena");
        cell.borrow_mut().push(
            !arena
                .read()
                .expect("IR arena lock poisoned")
                .check_remains_parked(),
        );
    });
    if let Err(reason) = encoder.encode(control) {
        let answer = match reason {
            EncodeAbort::Stopped(reason) => EngineAnswer::Stopped(reason),
            EncodeAbort::Certificate | EncodeAbort::Projection => {
                stats.encode_time = lap(mark);
                encoder.record_sizes(stats);
                EngineAnswer::Incomplete
            }
        };
        return encoder.abort_answer(answer, control);
    }
    stats.encode_time = lap(mark);
    stats.symmetry_clauses = encoder.assert_symmetry_breaking() as u64;
    stats.symmetry_time = lap(mark);
    if C::ENABLED && encoder.solver.certificate.failed() {
        encoder.record_sizes(stats);
        let answer = encoder
            .solver
            .certificate
            .symmetry_failure()
            .map(EngineAnswer::CertificateFailure)
            .unwrap_or(EngineAnswer::Incomplete);
        return encoder.abort_answer(answer, control);
    }
    let learned_equalities = encoder.assert_implied_equalities();
    stats.eq_learn_time = lap(mark);
    let Ok(learned_equalities) = learned_equalities else {
        encoder.record_sizes(stats);
        return encoder.abort_answer(EngineAnswer::Incomplete, control);
    };
    stats.learned_equalities = learned_equalities as u64;
    if (C::ENABLED && !encoder.solver.certificate.ready_for_search())
        || encoder
            .solver
            .validate_artifact_admission(snapshot)
            .is_err()
        || encoder.candidate.validate_for(&encoder.solver).is_err()
    {
        encoder.record_sizes(stats);
        return encoder.abort_answer(EngineAnswer::Incomplete, control);
    }
    if encoder.root_unsat {
        encoder.record_sizes(stats);
        if C::ENABLED && !encoder.solver.certificate.final_conflict() {
            return encoder.abort_answer(EngineAnswer::Incomplete, control);
        }
        let (artifacts, certificate) = encoder.into_artifacts(snapshot);
        return (
            match artifacts {
                Ok(artifacts) => EngineAnswer::Unsat(artifacts),
                Err(error) => EngineAnswer::Rejected(error),
            },
            certificate,
        );
    }
    encoder.bind_certificate_nodes();
    let assumptions = encoder.assumption_lits();
    let mut stopped = None;
    #[cfg(test)]
    let search_start = encoder.solver.certificate.emitted_step_count();
    // A sink that takes lemmas during its search replaces the search.
    let solver = &mut encoder.solver;
    let result = (C::SEARCH)(solver, &assumptions, &mut || match control.poll() {
        Ok(()) => false,
        Err(reason) => {
            stopped = Some(reason);
            true
        }
    });
    #[cfg(test)]
    CHECKER_MARKS.set(CheckerMarks {
        search_start,
        search_end: encoder.solver.certificate.emitted_step_count(),
        finish: None,
    });
    stats.search_time = lap(mark);
    encoder.record_sizes(stats);
    if encoder
        .solver
        .validate_artifact_admission(snapshot)
        .is_err()
    {
        return encoder.abort_answer(EngineAnswer::Incomplete, control);
    }
    match result {
        SolveResult::Sat => {
            #[cfg(any(test, feature = "certify"))]
            let export = if encoder.capture_ground {
                match encoder.ground_export(snapshot, control) {
                    Ok(Some(export)) => Some(export),
                    Ok(None) => return encoder.abort_answer(EngineAnswer::Incomplete, control),
                    Err(reason) => {
                        return encoder.abort_answer(EngineAnswer::Stopped(reason), control)
                    }
                }
            } else {
                None
            };
            let values = encoder.ground_values();
            stats.model_time = lap(mark);
            let (candidate, certificate) = encoder.into_candidate(snapshot, values);
            #[cfg(any(test, feature = "certify"))]
            let candidate = candidate.map(|mut candidate| {
                candidate.ground_export = export;
                candidate
            });
            (
                match candidate {
                    Ok(candidate) => EngineAnswer::Sat(candidate),
                    Err(error) => EngineAnswer::Rejected(error),
                },
                certificate,
            )
        }
        SolveResult::Unsat => {
            if C::ENABLED && !encoder.solver.certificate.final_conflict() {
                return encoder.abort_answer(EngineAnswer::Incomplete, control);
            }
            let (artifacts, certificate) = encoder.into_artifacts(snapshot);
            (
                match artifacts {
                    Ok(artifacts) => EngineAnswer::Unsat(artifacts),
                    Err(error) => EngineAnswer::Rejected(error),
                },
                certificate,
            )
        }
        SolveResult::Unknown => {
            let answer = match encoder.solver.unknown_reason() {
                Some(SolveUnknown::Stopped) => EngineAnswer::Stopped(
                    stopped.expect("the engine stops only through the control"),
                ),
                Some(SolveUnknown::Certificate(error)) => EngineAnswer::CertificateFailure(error),
                Some(
                    SolveUnknown::Incomplete(_)
                    | SolveUnknown::NoProgress
                    | SolveUnknown::Artifact(_),
                ) => EngineAnswer::Incomplete,
                None => unreachable!("an unknown solve carries its cause"),
            };
            encoder.abort_answer(answer, control)
        }
    }
}

#[cfg(test)]
pub(crate) fn solve_with_preprocessing_fault(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    fault: PreprocessingFault,
) -> EngineAnswer {
    let mut certificate = CheckingCertificate::new(snapshot);
    certificate.producer_fault = Some(fault);
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    assert!(matches!(answer, EngineAnswer::Incomplete));
    assert_eq!(certificate.counts.final_conflicts, 0);
    assert_eq!(stats.search_time, Duration::ZERO);
    assert_eq!(stats.sat.decisions, 0);
    match fault {
        PreprocessingFault::Rejected(_) | PreprocessingFault::RewriteRejected => {
            assert!(matches!(
                certificate.failure,
                Some(CertificateOutcome::Rejected(_))
            ));
        }
        PreprocessingFault::Incomplete(_) | PreprocessingFault::RewriteIncomplete => {
            assert!(matches!(
                certificate.failure,
                Some(CertificateOutcome::Incomplete(_))
            ));
        }
        PreprocessingFault::Unfinished => {}
    }
    EngineAnswer::Incomplete
}

#[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
#[derive(Clone, Copy, Debug)]
pub(crate) enum EufFault {
    DroppedEdge,
    WrongArgument,
    StaleLiteral,
}

#[cfg(test)]
pub(crate) fn solve_with_euf_fault(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    fault: EufFault,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    let fault = match fault {
        EufFault::DroppedEdge => CertificateFault::EufDroppedEdge,
        EufFault::WrongArgument => CertificateFault::EufWrongArgument,
        EufFault::StaleLiteral => CertificateFault::EufStaleLiteral,
    };
    let mut certificate = CheckingCertificate::with_fault(snapshot, fault);
    certificate.control = Some(control);
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    certificate.finish_answer(answer).0
}

#[cfg(all(test, feature = "certify"))]
pub(crate) use tests::cases::CASES;

#[cfg(test)]
pub(crate) use tests::cases::SYMMETRY_CASES;

#[cfg(test)]
pub(crate) fn solve_with_checked_symmetry(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    solve_with_certificate(snapshot, control, stats, CheckingCertificate::new(snapshot)).0
}

#[cfg(test)]
#[derive(Clone, Debug)]
pub(crate) enum SymmetryFault {
    Generator,
    Binding,
    Rule,
    Clause,
    Assumption(crate::certify::CheckBinding),
    Missing,
    ConjunctPath,
    Occurrence,
}

#[cfg(test)]
pub(crate) fn solve_with_symmetry_fault(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    fault: SymmetryFault,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    let mut certificate = CheckingCertificate::new(snapshot);
    let missing = matches!(fault, SymmetryFault::Missing);
    certificate.fault = match fault {
        SymmetryFault::Generator => CertificateFault::SymmetryGenerator,
        SymmetryFault::Binding => CertificateFault::SymmetryBinding,
        SymmetryFault::Rule => CertificateFault::SymmetryRule,
        SymmetryFault::Clause => CertificateFault::SymmetryClause,
        SymmetryFault::Assumption(binding) => {
            certificate.symmetry_fault_binding = Some(binding);
            CertificateFault::SymmetryAssumption
        }
        SymmetryFault::Missing => CertificateFault::SymmetryMissing,
        SymmetryFault::ConjunctPath => CertificateFault::SymmetryConjunctPath,
        SymmetryFault::Occurrence => CertificateFault::SymmetryOccurrence,
    };
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    if !missing {
        assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if error.is_rejected()));
        assert_eq!(certificate.counts.final_conflicts, 0);
        assert_eq!(stats.search_time, Duration::ZERO);
        assert_eq!(stats.sat.decisions, 0);
        assert_eq!(certificate.counts.symmetry_clauses, 0);
        assert!(!certificate.sources().contains(&ClauseSource::Symmetry));
    }
    answer
}

#[cfg(test)]
pub(crate) fn solve_with_transient_fault(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    site: crate::certify::TransientSite,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    let mut certificate = CheckingCertificate::new(snapshot);
    certificate.transient_mode = TransientMode::Reject(site);
    let (answer, _) = solve_with_certificate(snapshot, control, stats, certificate);
    assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if error.is_rejected()));
    answer
}

#[cfg(test)]
pub(crate) fn solve_with_missing_transient_payload(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    let mut certificate = CheckingCertificate::new(snapshot);
    certificate.transient_mode = TransientMode::Missing;
    let (answer, _) = solve_with_certificate(snapshot, control, stats, certificate);
    assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if !error.is_rejected()));
    answer
}

#[cfg(test)]
mod constant_assertion_tests;
#[cfg(test)]
mod pop_scope_tests;
#[cfg(test)]
mod symmetry_occurrence_tests;

#[cfg(test)]
mod count_guard_tests;

#[cfg(test)]
mod witness_tests;

#[cfg(test)]
mod tests {
    include!("encode/theory_event_tests.rs");
    std::thread_local! {
        pub(super) static SKIP_EQUALITY_LEARNING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        pub(super) static SKIP_SYMMETRY_BREAKING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    use super::*;
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::engine::reconstruct::ReconstructionPass;
    use crate::query::{CheckLimits, IrInputOrigin};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    pub(super) fn prepared_script(script: &str) -> (Session, QuerySnapshot, CheckControl) {
        let mut session = Session::new();
        let mut reader = SExprReader::new("encode.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                let (snapshot, control) = prepared.into_ready().unwrap();
                return (session, snapshot, control);
            }
        }
        panic!("script has no check command");
    }

    pub(super) fn append_prepared(
        session: &mut Session,
        script: &str,
    ) -> (QuerySnapshot, CheckControl) {
        let mut reader = SExprReader::new("append.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                return prepared.into_ready().unwrap();
            }
        }
        panic!("script has no check command");
    }

    #[test]
    fn disabled_sink_compacts_clause_records_and_keeps_artifact_rejection() {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)
             (declare-const p Bool)(declare-const q Bool)
             (assert (xor p q))(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = Encoder::new(&snapshot, &dag);
        encoder.encode(&control).unwrap();
        assert!(encoder.clauses as usize > encoder.candidate.clauses.len());
        let count = encoder.candidate.clauses.len();
        for _ in 0..10 {
            encoder.add_clause_slice(
                &[encoder.true_lit],
                ClauseSource::Encoding,
                encoder.local_artifact,
            );
        }
        assert_eq!(encoder.candidate.clauses.len(), count);
        encoder.candidate.validate_for(&encoder.solver).unwrap();
        encoder.add_clause_slice(
            &[encoder.true_lit],
            ClauseSource::Symmetry,
            encoder.local_artifact,
        );
        assert!(matches!(
            encoder.into_artifacts(&snapshot).0,
            Err(super::super::artifact::ArtifactError::DisciplineContextMismatch)
        ));
    }

    #[test]
    #[ignore]
    fn disabled_clause_stream_sample() {
        let list = std::env::var("ENCODING_SAMPLE").unwrap();
        let directory = std::env::var("ENCODING_STREAM_DIR").unwrap();
        std::fs::create_dir_all(&directory).unwrap();
        for (index, path) in std::fs::read_to_string(list).unwrap().lines().enumerate() {
            let script = std::fs::read_to_string(path).unwrap();
            let (_session, snapshot, control) = prepared_script(&script);
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder = Encoder::new(&snapshot, &dag);
            encoder.encode(&control).unwrap();
            encoder.assert_symmetry_breaking();
            encoder.assert_implied_equalities().unwrap();
            let output = encoder
                .submitted_clauses
                .iter()
                .map(|clause| {
                    clause
                        .iter()
                        .map(|lit| lit.0.to_string())
                        .collect::<Vec<_>>()
                        .join(" ")
                })
                .collect::<Vec<_>>()
                .join("\n");
            std::fs::write(format!("{directory}/{index}.txt"), output).unwrap();
        }
    }

    pub(super) mod cases;
    mod deferred_joins;

    pub(super) fn answer_status<F>(answer: EngineAnswer<F>) -> &'static str {
        match answer {
            EngineAnswer::Sat(_) => "sat",
            EngineAnswer::Unsat(_) => "unsat",
            EngineAnswer::Incomplete => "incomplete",
            EngineAnswer::CertificateFailure(_) => "certificate-failure",
            EngineAnswer::Rejected(_) => "rejected",
            EngineAnswer::Stopped(_) => "stopped",
        }
    }

    #[test]
    fn certified_folded_false_uf_argument_preserves_default_encoding() {
        let script = include_str!(
            "../../tests/fixtures/checked-boolean-equality/folded-false-uf-argument.smt2"
        );
        let (_session, snapshot, control) = prepared_script(script);
        encoding_snapshot_parity(&snapshot, &control, "folded false UF argument");
        assert_eq!(
            answer_status(solve(&snapshot, &control, &mut EngineStats::default())),
            "unsat"
        );
        let (answer, _) = solve_with_certificate(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            CheckingCertificate::preprocessing_only(&snapshot),
        );
        assert_eq!(answer_status(answer), "unsat");
    }

    fn encoding_parity(script: &str, name: &str) {
        let (_session, snapshot, control) = prepared_script(script);
        encoding_snapshot_parity(&snapshot, &control, name);
    }

    #[test]
    fn certified_folded_equalities_preserve_default_clause_stream() {
        for (name, script) in [
            (
                "case-01",
                include_str!("../../tests/fixtures/checked-folded-ite/case-01.smt2"),
            ),
            (
                "case-02",
                include_str!("../../tests/fixtures/checked-folded-ite/case-02.smt2"),
            ),
            (
                "case-03",
                include_str!("../../tests/fixtures/checked-folded-ite/case-03.smt2"),
            ),
            (
                "case-04",
                include_str!("../../tests/fixtures/checked-folded-ite/case-04.smt2"),
            ),
            (
                "case-05",
                include_str!("../../tests/fixtures/checked-folded-ite/case-05.smt2"),
            ),
            (
                "case-06",
                include_str!("../../tests/fixtures/checked-folded-ite/case-06.smt2"),
            ),
            (
                "case-07",
                include_str!("../../tests/fixtures/checked-folded-ite/case-07.smt2"),
            ),
            (
                "case-08",
                include_str!("../../tests/fixtures/checked-folded-ite/case-08.smt2"),
            ),
            (
                "case-09",
                include_str!("../../tests/fixtures/checked-folded-ite/case-09.smt2"),
            ),
            (
                "case-10",
                include_str!("../../tests/fixtures/checked-folded-ite/case-10.smt2"),
            ),
            (
                "case-11",
                include_str!("../../tests/fixtures/checked-folded-ite/case-11.smt2"),
            ),
            (
                "case-12",
                include_str!("../../tests/fixtures/checked-folded-ite/case-12.smt2"),
            ),
            (
                "case-13",
                include_str!("../../tests/fixtures/checked-folded-ite/case-13.smt2"),
            ),
            (
                "case-14",
                include_str!("../../tests/fixtures/checked-folded-ite/case-14.smt2"),
            ),
            (
                "case-15",
                include_str!("../../tests/fixtures/checked-folded-ite/case-15.smt2"),
            ),
            (
                "case-16",
                include_str!("../../tests/fixtures/checked-folded-ite/case-16.smt2"),
            ),
            (
                "case-17",
                include_str!("../../tests/fixtures/checked-folded-ite/case-17.smt2"),
            ),
            (
                "case-18",
                include_str!("../../tests/fixtures/checked-folded-ite/case-18.smt2"),
            ),
            (
                "case-19",
                include_str!("../../tests/fixtures/checked-folded-ite/case-19.smt2"),
            ),
            (
                "case-20",
                include_str!("../../tests/fixtures/checked-folded-ite/case-20.smt2"),
            ),
        ] {
            encoding_parity(script, name);
        }
    }

    fn encoding_snapshot_parity(snapshot: &QuerySnapshot, control: &CheckControl, name: &str) {
        let dag = Dag::build(snapshot, control).unwrap();
        let mut default = Encoder::new(snapshot, &dag);
        let mut checked = Encoder::new_with_certificate(
            snapshot,
            &dag,
            CheckingCertificate::preprocessing_only(snapshot),
        )
        .ok()
        .unwrap();
        default.encode(control).unwrap();
        checked
            .encode(control)
            .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        default.assert_implied_equalities().unwrap();
        checked.assert_implied_equalities().unwrap();
        assert!(!checked.solver.certificate.failed(), "{name}");
        assert!(checked.solver.certificate.ready_for_search(), "{name}");
        assert_eq!(
            default.submitted_clauses, checked.submitted_clauses,
            "{name}"
        );
        assert_eq!(default.lits, checked.lits, "{name}");
        assert_eq!(
            default.solver.num_vars(),
            checked.solver.num_vars(),
            "{name}"
        );
        assert_eq!(
            default.assumption_lits(),
            checked.assumption_lits(),
            "{name}"
        );
    }

    #[test]
    fn certified_default_encoding_preserves_clause_stream_and_bindings() {
        for &(name, body, _) in cases::CASES {
            encoding_parity(&format!("(set-logic QF_UF){body}(check-sat)"), name);
        }
        for expression in [
            "(or p q)",
            "(=> p q r)",
            "(xor p q r)",
            "(= p q r)",
            "(and p true p)",
            "(and p (not p))",
            "(or p false p)",
            "(xor p true false p)",
            "(ite true p q)",
            "(ite p q q)",
        ] {
            encoding_parity(&format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const a U)(assert (= (f {expression}) a))(check-sat)"), expression);
        }
    }

    #[test]
    fn certified_deep_congruence_preserves_default_encoding() {
        let mut session = Session::new();
        let sort = session.declare_sort("deep-U").unwrap();
        let bool_sort = session.bool_sort();
        let pd = session.declare("deep-p", &[], bool_sort).unwrap();
        let fd = session.declare("deep-f", &[bool_sort], sort).unwrap();
        let gd = session.declare("deep-g", &[sort], sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let alias = session.construct(Operator::Equal, &[truth, p]).unwrap();
        let mut left = session.apply(fd, &[p]).unwrap();
        let mut right = session.apply(fd, &[alias]).unwrap();
        for _ in 0..10_000 {
            left = session.apply(gd, &[left]).unwrap();
            right = session.apply(gd, &[right]).unwrap();
        }
        let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
        let negative = session.construct(Operator::Not, &[equality]).unwrap();
        session.assert(negative, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        encoding_snapshot_parity(&snapshot, &control, "deep congruence");
        assert_eq!(
            answer_status(solve(&snapshot, &control, &mut EngineStats::default())),
            "unsat"
        );
        let (answer, _) = solve_with_certificate(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            CheckingCertificate::preprocessing_only(&snapshot),
        );
        assert_eq!(answer_status(answer), "unsat");
    }

    #[test]
    #[ignore]
    fn certified_default_encoding_sample_parity() {
        let list = std::env::var("ENCODING_SAMPLE").unwrap();
        let search = std::env::var_os("ENCODING_SEARCH").is_some();
        let timeout_ms = std::env::var("ENCODING_ARM_TIMEOUT_MS")
            .unwrap_or_else(|_| "60000".to_owned())
            .parse::<u64>()
            .unwrap();
        let limits = CheckLimits {
            timeout: Some(Duration::from_millis(timeout_ms)),
            ..CheckLimits::default()
        };
        let cpu_ticks = || {
            let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
            let fields = stat
                .rsplit_once(')')
                .unwrap()
                .1
                .split_whitespace()
                .collect::<Vec<_>>();
            fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
        };
        let mut total_ticks = [0; 2];
        let mut total_encode = [Duration::ZERO; 2];
        let mut failures = 0;
        let mut count = 0;
        for (index, path) in std::fs::read_to_string(list).unwrap().lines().enumerate() {
            let script = std::fs::read_to_string(path).unwrap();
            let (_session, snapshot, control) = prepared_script(&script);
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut default = Encoder::new(&snapshot, &dag);
            let mut checked = Encoder::new_with_certificate(
                &snapshot,
                &dag,
                CheckingCertificate::preprocessing_only(&snapshot),
            )
            .ok()
            .unwrap();
            let mut encode = [Duration::ZERO; 2];
            let mut ticks = [0; 2];
            let mut results = ["skipped"; 2];
            let mut statuses = ["skipped"; 2];
            for arm in if index % 2 == 0 { [0, 1] } else { [1, 0] } {
                let arm_control = CheckControl::new(&limits);
                let before = cpu_ticks();
                let start = Instant::now();
                let result = if arm == 0 {
                    default.encode(&arm_control)
                } else {
                    checked.encode(&arm_control)
                };
                encode[arm] = start.elapsed();
                if result.is_ok() {
                    let equalities = if arm == 0 {
                        default.assert_implied_equalities()
                    } else {
                        checked.assert_implied_equalities()
                    };
                    results[arm] = if equalities.is_ok() {
                        "ok"
                    } else {
                        "equality-failure"
                    };
                    if search && equalities.is_ok() {
                        let mut stopped = || arm_control.poll().is_err();
                        let assumptions = if arm == 0 {
                            default.assumption_lits()
                        } else {
                            checked.assumption_lits()
                        };
                        let result = if arm == 0 {
                            default.solver.solve(&assumptions, &mut stopped)
                        } else {
                            checked.solver.solve(&assumptions, &mut stopped)
                        };
                        statuses[arm] = match result {
                            SolveResult::Sat => "sat",
                            SolveResult::Unsat => "unsat",
                            SolveResult::Unknown => "unknown",
                        };
                    }
                } else {
                    results[arm] = "encode-failure";
                }
                ticks[arm] = cpu_ticks() - before;
                total_ticks[arm] += ticks[arm];
                total_encode[arm] += encode[arm];
            }
            if search {
                println!(
                    "TRAJECTORY\t{path}\t{}\t{}\t{}\t{}\t{}\t{}",
                    default.solver.stats().decisions,
                    checked.solver.stats().decisions,
                    default.solver.stats().conflicts,
                    checked.solver.stats().conflicts,
                    default.solver.stats().propagations,
                    checked.solver.stats().propagations
                );
                if statuses.iter().all(|status| *status != "unknown") {
                    assert_eq!(statuses[0], statuses[1], "{path}");
                    assert_eq!(
                        default.solver.stats().decisions,
                        checked.solver.stats().decisions,
                        "{path}"
                    );
                    assert_eq!(
                        default.solver.stats().conflicts,
                        checked.solver.stats().conflicts,
                        "{path}"
                    );
                    assert_eq!(
                        default.solver.stats().propagations,
                        checked.solver.stats().propagations,
                        "{path}"
                    );
                }
            }
            let parity = results == ["ok", "ok"]
                && !checked.solver.certificate.failed()
                && checked.solver.certificate.ready_for_search()
                && default.submitted_clauses == checked.submitted_clauses
                && default.lits == checked.lits
                && default.solver.num_vars() == checked.solver.num_vars()
                && default.assumption_lits() == checked.assumption_lits();
            failures += usize::from(!parity);
            count += 1;
            println!(
                "PARITY\t{path}\t{parity}\t{}\t{}\t{}\t{}\t{:.9}\t{:.9}\t{}\t{}\t{:?}\t{:?}",
                default.submitted_clauses.len(),
                checked.submitted_clauses.len(),
                default.solver.num_vars(),
                checked.solver.num_vars(),
                encode[0].as_secs_f64(),
                encode[1].as_secs_f64(),
                ticks[0],
                ticks[1],
                results,
                statuses
            );
        }
        println!("PARITY_SUMMARY count={count} failures={failures} default_encode={:.9} checked_encode={:.9} default_cpu_ticks={} checked_cpu_ticks={}", total_encode[0].as_secs_f64(), total_encode[1].as_secs_f64(), total_ticks[0], total_ticks[1]);
        assert_eq!(failures, 0);
    }

    #[test]
    fn checking_sink_missing_transient_payload_aborts_before_final_conflict() {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)",
        );
        let mut stats = EngineStats::default();
        let mut certificate = CheckingCertificate::new(&snapshot);
        certificate.transient_mode = TransientMode::Missing;
        let (answer, certificate) =
            solve_with_certificate(&snapshot, &control, &mut stats, certificate);
        assert!(matches!(answer, EngineAnswer::CertificateFailure(error) if !error.is_rejected()));
        assert!(stats.sat.decisions > 0);
        assert_eq!(certificate.counts.final_conflicts, 0);
        assert_eq!(certificate.checker.certified_level(), None);
        assert_eq!(
            answer_status(solve(&snapshot, &control, &mut EngineStats::default())),
            "unsat"
        );
    }

    #[test]
    fn certified_encoding_agrees_on_regressions_and_fuzz() {
        for &(name, body, expected) in cases::CASES {
            let (_session, snapshot, control) =
                prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
            let disabled = answer_status(solve(&snapshot, &control, &mut EngineStats::default()));
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::new(&snapshot),
            );
            assert_eq!(
                answer_status(answer),
                expected,
                "certified {name}: {:?} at {:?}",
                certificate.failure,
                certificate.last_transient_site
            );
            assert_eq!(disabled, expected, "disabled {name}");
        }
        let mut seed = 22731074u64;
        let mut next = |limit: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % limit
        };
        for case in 0..128 {
            let mut expressions = vec![
                "p".to_owned(),
                "q".to_owned(),
                "r".to_owned(),
                "true".to_owned(),
                "false".to_owned(),
            ];
            if case >= 64 {
                expressions.extend(
                    [
                        "(= a b)",
                        "(= (f a) (ite p b a))",
                        "(h a)",
                        "(= (g (not p)) (g q))",
                    ]
                    .map(str::to_owned),
                );
            }
            for _ in 0..12 {
                let a = expressions[next(expressions.len())].clone();
                let b = expressions[next(expressions.len())].clone();
                let c = expressions[next(expressions.len())].clone();
                let expression = match next(8) {
                    0 => format!("(not {a})"),
                    1 => format!("(and {a} {b} {c})"),
                    2 => format!("(or {a} {b} {c})"),
                    3 => format!("(=> {a} {b} {c})"),
                    4 => format!("(xor {a} {b} {c})"),
                    5 => format!("(= {a} {b} {c})"),
                    6 => format!("(distinct {a} {b})"),
                    _ => format!("(ite {a} {b} {c})"),
                };
                expressions.push(expression);
            }
            let root = expressions.last().unwrap();
            let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun h (U) Bool)(declare-fun g (Bool) U)(assert {root})(check-sat)");
            let (_session, snapshot, control) = prepared_script(&script);
            let disabled = answer_status(solve(&snapshot, &control, &mut EngineStats::default()));
            let (answer, _) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::new(&snapshot),
            );
            assert_eq!(answer_status(answer), disabled, "fuzz {case}: {script}");
        }
    }

    #[test]
    fn lowered_true_root_keeps_occurrence_without_a_clause_hint() {
        let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert true)(assert (and p (not p)))(check-sat)");
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            CheckingCertificate::new(&snapshot),
        );
        assert_eq!(answer_status(answer), "unsat");
        assert_eq!(certificate.counts.roots, 2);
        assert_eq!(certificate.counts.lowered_roots, 2);
        assert_eq!(certificate.roots.len(), 1);
        assert_eq!(certificate.counts.final_conflicts, 1);
    }

    #[test]
    fn certified_pg_emits_checked_occurrence_unions() {
        let _recording = enable_history_recording();
        for (operator, expression, forward, reverse, both) in [
            (Operator::And, "(and p q)", 2, 1, 3),
            (Operator::Or, "(or p q)", 1, 2, 3),
            (Operator::Implies, "(=> p q)", 1, 2, 3),
            (Operator::Xor, "(xor p q)", 4, 4, 4),
            (Operator::Equal, "(= p q)", 4, 4, 4),
            (Operator::Distinct, "(distinct p q)", 4, 4, 4),
            (Operator::Distinct, "(distinct p q r)", 0, 0, 0),
            (Operator::Ite, "(ite p q r)", 2, 2, 4),
            (Operator::BoolConst(true), "true", 0, 0, 0),
            (Operator::BoolConst(false), "false", 0, 0, 0),
        ] {
            for (direction, assertions, expected) in [
                (
                    DefinitionDirection::Forward,
                    format!("(assert (or {expression} s))(assert (or {expression} t))"),
                    forward,
                ),
                (
                    DefinitionDirection::Reverse,
                    format!("(assert (or (not {expression}) s))"),
                    reverse,
                ),
                (
                    DefinitionDirection::Both,
                    format!("(assert (or {expression} s))(assert (or (not {expression}) t))"),
                    both,
                ),
            ] {
                let (_session, snapshot, control) = prepared_script(&format!(
                    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool){assertions}(check-sat)"
                ));
                let dag = Dag::build(&snapshot, &control).unwrap();
                let id = (0..dag.len() as u32)
                    .find(|&id| dag.node(id).operator == operator)
                    .unwrap();
                let term = TermRef::Original(dag.node(id).term);
                let mut encoder = Encoder::new_with_certificate(
                    &snapshot,
                    &dag,
                    CheckingCertificate::new(&snapshot),
                )
                .ok()
                .unwrap();
                encoder.encode(&control).unwrap();
                assert!(
                    encoder
                        .solver
                        .certificate
                        .definition_trace()
                        .contains(&(term, direction, expected)),
                    "{expression}, {direction:?}: {:?}",
                    encoder.solver.certificate.definition_trace()
                );
                assert!(!encoder.solver.certificate.failed());
            }
        }
    }

    #[test]
    fn certified_pg_propagates_signed_branch_demands() {
        for (assertion, expected) in [
            ("(or (and p q) r)", POS),
            ("(not (or (and p q) r))", 0),
            ("(ite r (and p q) s)", POS),
            ("(not (ite r (and p q) s))", NEG),
            ("(=> (and p q) r)", NEG),
            ("(not (=> (and p q) r))", 0),
            ("(=> r (and p q))", POS),
            ("(not (not (and p q)))", 0),
        ] {
            let (_session, snapshot, control) = prepared_script(&format!(
                "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert {assertion})(check-sat)"
            ));
            let dag = Dag::build(&snapshot, &control).unwrap();
            let id = (0..dag.len() as u32)
                .find(|&id| dag.node(id).operator == Operator::And)
                .unwrap();
            let mut encoder =
                Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                    .ok()
                    .unwrap();
            encoder.encode(&control).unwrap();
            assert_eq!(encoder.polarity[id as usize], expected, "{assertion}");
        }
    }

    #[test]
    fn certified_pg_preserves_observed_boolean_values() {
        let _recording = enable_history_recording();
        for assertion in [
            "(= (f (and p q)) a)",
            "(h (and p q))",
            "(= (ite (and p q) a b) a)",
            "(ite (and p q) r s)",
            "(xor (and p q) r)",
            "(= (and p q) r)",
            "(distinct (and p q) r)",
            "(or (and p q) (not (and p q)))",
        ] {
            let (_session, snapshot, control) = prepared_script(&format!(
                "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (Bool) U)(declare-fun h (Bool) Bool)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert {assertion})(check-sat)"
            ));
            let dag = Dag::build(&snapshot, &control).unwrap();
            let id = (0..dag.len() as u32)
                .find(|&id| dag.node(id).operator == Operator::And)
                .unwrap();
            let mut encoder =
                Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                    .ok()
                    .unwrap();
            encoder.encode(&control).unwrap();
            assert_eq!(encoder.polarity[id as usize], BOTH, "{assertion}");
            assert!(encoder.solver.certificate.definition_trace().contains(&(
                TermRef::Original(dag.node(id).term),
                DefinitionDirection::Both,
                3
            )));
        }
    }

    #[test]
    fn actual_sat_clauses_are_checked_before_normalization() {
        let _recording = enable_history_recording();
        let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (not (not p)) (or p q)))(assert (or p (not (not p)) q))(assert (or (xor p p) q))(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        encoder.encode(&control).unwrap();
        let submitted = &encoder.submitted_clauses;
        let checked = encoder
            .solver
            .certificate
            .consumed()
            .iter()
            .map(|(_, clause)| clause.clone())
            .collect::<Vec<_>>();
        assert_eq!(submitted, &checked);
        assert!(
            submitted
                .iter()
                .any(|clause| clause.windows(2).any(|pair| pair[0] == pair[1])),
            "{submitted:?}"
        );
        assert!(encoder.solver.stats().propagations > 0);
        let before = checked.clone();
        assert_eq!(encoder.solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(
            before,
            encoder
                .solver
                .certificate
                .consumed()
                .iter()
                .map(|(_, clause)| clause.clone())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn actual_sat_clause_and_binding_mutations_stop_before_use() {
        for fault in [
            CertificateFault::DefinitionClause,
            CertificateFault::DefinitionIdentity,
            CertificateFault::DefinitionOmitted,
            CertificateFault::DefinitionAlias,
            CertificateFault::InsertionClause,
            CertificateFault::RootClause,
        ] {
            let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and p q) r))(check-sat)");
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder =
                Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                    .ok()
                    .unwrap();
            encoder.solver.certificate.fault = fault;
            let before = encoder.submitted_clauses.len();
            assert!(
                matches!(encoder.encode(&control), Err(EncodeAbort::Certificate)),
                "{fault:?}"
            );
            assert_eq!(encoder.solver.certificate.counts.final_conflicts, 0);
            assert_eq!(encoder.solver.stats().decisions, 0);
            if fault != CertificateFault::RootClause {
                assert_eq!(encoder.submitted_clauses.len(), before, "{fault:?}");
            }
        }
    }

    #[test]
    fn pg_missing_reverse_rejects_before_sat() {
        let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-fun h (Bool) Bool)(assert (h (and p q)))(assert (or (and p q) r))(assert (not (and p q)))(assert p)(assert q)(check-sat)";
        let (_session, snapshot, control) = prepared_script(script);
        let (answer, _) = solve_with_certificate(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            CheckingCertificate::new(&snapshot),
        );
        assert_eq!(answer_status(answer), "unsat");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = Encoder::new_with_certificate(
            &snapshot,
            &dag,
            CheckingCertificate::with_fault(&snapshot, CertificateFault::DefinitionForwardOnly),
        )
        .ok()
        .unwrap();
        let before = encoder.submitted_clauses.len();
        let propagations = encoder.solver.stats().propagations;
        assert!(matches!(
            encoder.encode(&control),
            Err(EncodeAbort::Certificate)
        ));
        assert_eq!(encoder.submitted_clauses.len(), before);
        assert_eq!(encoder.solver.certificate.counts.definitions, 0);
        assert_eq!(encoder.solver.certificate.counts.final_conflicts, 0);
        assert_eq!(encoder.solver.stats().decisions, 0);
        assert_eq!(encoder.solver.stats().propagations, propagations);
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut stats,
            CheckingCertificate::with_fault(&snapshot, CertificateFault::DefinitionForwardOnly),
        );
        assert!(matches!(answer, EngineAnswer::Incomplete));
        assert_eq!(certificate.counts.final_conflicts, 0);
        assert_eq!(stats.sat.decisions, 0);
    }

    #[test]
    fn every_regression_definition_rejects_actual_clause_mutations() {
        let _recording = enable_history_recording();
        for &(name, body, _) in cases::CASES {
            let (_session, snapshot, control) =
                prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
            let (_, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::new(&snapshot),
            );
            for index in 0..certificate.counts.definitions {
                for fault in [
                    CertificateFault::DefinitionClause,
                    CertificateFault::DefinitionIdentity,
                    CertificateFault::DefinitionOmitted,
                    CertificateFault::DefinitionAlias,
                ] {
                    if fault == CertificateFault::DefinitionOmitted
                        && certificate.definition_trace()[index].2 == 0
                    {
                        continue;
                    }
                    let mut certificate = CheckingCertificate::with_fault(&snapshot, fault);
                    certificate.definition_fault_at = Some(index);
                    let mut stats = EngineStats::default();
                    let (answer, certificate) =
                        solve_with_certificate(&snapshot, &control, &mut stats, certificate);
                    assert!(
                        matches!(answer, EngineAnswer::Incomplete),
                        "{name}, definition {index}, {fault:?}"
                    );
                    assert_eq!(certificate.counts.definitions, index);
                    assert_eq!(stats.sat.decisions, 0);
                    assert_eq!(certificate.counts.final_conflicts, 0);
                }
            }
        }
        for (script, fault) in [
            ("(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (= (f (not p)) (f q)))", CertificateFault::ProxyClause),
            ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (= (ite p a b) a))", CertificateFault::TermIteClause),
        ] {
            let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){script}(check-sat)"));
            let mut stats = EngineStats::default();
            let (answer, certificate) = solve_with_certificate(&snapshot, &control, &mut stats, CheckingCertificate::with_fault(&snapshot, fault));
            assert!(matches!(answer, EngineAnswer::Incomplete), "{fault:?}");
            assert_eq!(stats.sat.decisions, 0);
            assert_eq!(certificate.counts.final_conflicts, 0);
        }
    }

    struct CostArm {
        status: String,
        elapsed: Duration,
        stats: EngineStats,
        check_time: Duration,
    }

    fn cost_arm(snapshot: &QuerySnapshot, limits: &CheckLimits, certified: bool) -> CostArm {
        let control = CheckControl::new(limits);
        let mut stats = EngineStats::default();
        let start = Instant::now();
        let (answer, check_time) = if certified {
            let mut certificate = CheckingCertificate::preprocessing_only(snapshot);
            certificate.profile_checks = true;
            certificate.control = Some(&control);
            let (answer, certificate) =
                solve_with_certificate(snapshot, &control, &mut stats, certificate);
            (
                answer
                    .without_certificate()
                    .unwrap_or(EngineAnswer::Incomplete),
                certificate.check_time,
            )
        } else {
            (solve(snapshot, &control, &mut stats), Duration::ZERO)
        };
        let elapsed = start.elapsed();
        let answer = match control.poll() {
            Err(reason) => EngineAnswer::Stopped(reason),
            Ok(()) => answer,
        };
        let status = match answer {
            EngineAnswer::Stopped(StopReason::TimedOut) => "timeout".to_owned(),
            EngineAnswer::Stopped(reason) => format!("stopped:{reason:?}"),
            answer => answer_status(answer).to_owned(),
        };
        CostArm {
            status,
            elapsed,
            stats,
            check_time,
        }
    }

    #[test]
    fn certified_stop_after_heavy_state_preserves_reason_and_recovers() {
        use std::cell::Cell;
        use std::rc::Rc;

        let mut script = String::from("(set-logic QF_UF)");
        let mut roots = String::from("(assert (and");
        for index in 0..4096 {
            script.push_str(&format!(
                "(declare-const p{index} Bool)(declare-const q{index} Bool)"
            ));
            roots.push_str(&format!(" (or p{index} q{index})"));
        }
        script.push_str(&roots);
        script.push_str("))(check-sat)");
        let (_session, snapshot, _) = prepared_script(&script);
        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let timeout = Duration::from_secs(1);
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(timeout),
                ..CheckLimits::default()
            },
            {
                let elapsed = elapsed.clone();
                move || elapsed.get()
            },
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut certificate = CheckingCertificate::preprocessing_only(&snapshot);
        certificate.control = Some(&control);
        let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
            .ok()
            .unwrap();
        encoder.encode(&control).unwrap();
        assert!(encoder.solver.certificate.checker.live_step_count() > 4096);
        assert!(encoder.solver.num_vars() > 4096);
        elapsed.set(timeout);
        assert!(matches!(
            encoder.encode(&control),
            Err(EncodeAbort::Stopped(StopReason::TimedOut))
        ));
        let (answer, certificate) =
            encoder.abort_answer(EngineAnswer::Stopped(StopReason::TimedOut), &control);
        assert!(matches!(
            answer,
            EngineAnswer::Stopped(StopReason::TimedOut)
        ));
        drop(certificate);
        let fresh_control = CheckControl::new(&CheckLimits::default());
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &fresh_control,
            &mut EngineStats::default(),
            CheckingCertificate::preprocessing_only(&snapshot),
        );
        assert!(matches!(answer, EngineAnswer::Sat(_)));
        assert!(!certificate.failed.get());
    }

    #[test]
    fn bounded_cost_arms_use_independent_controls() {
        let (_session, snapshot, _) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let expired = CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        };
        for certified in [false, true] {
            assert_eq!(cost_arm(&snapshot, &expired, certified).status, "timeout");
            assert_eq!(
                cost_arm(&snapshot, &CheckLimits::default(), certified).status,
                "sat"
            );
        }
    }

    #[test]
    fn certified_flattening_keeps_shared_and_observed_junctions() {
        for script in [
            "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (or p q) r))(check-sat)",
            "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (not (and (and p q) r)))(check-sat)",
            "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (f (and p q)) (f r)))(assert (or (and (and p q) r) p))(check-sat)",
            "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (or p q) r))(assert (not (or p q)))(check-sat)",
            "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (= (f (and (and p p) p)) (f q)))(assert (xor p q))(check-sat)",
        ] {
            let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){script}"));
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot)).ok().unwrap();
            encoder.encode(&control).unwrap();
            for id in 0..dag.len() as u32 {
                if dag.flattened(id) {
                    assert_eq!(encoder.lits[id as usize], NO_LIT);
                } else if encoder.polarity[id as usize] != 0 && dag.boolean(id) {
                    assert_ne!(encoder.lits[id as usize], NO_LIT);
                }
            }
            let mut stats = EngineStats::default();
            let (answer, _) = solve_with_certificate(&snapshot, &control, &mut stats, CheckingCertificate::preprocessing_only(&snapshot));
            assert_eq!(answer_status(answer), answer_status(solve(&snapshot, &control, &mut EngineStats::default())));
        }
    }

    #[test]
    fn node_cell_zero_is_absent_and_one_is_the_first_node() {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        assert_eq!(encoder.node_cell(0), NO_NODE);
        encoder.set_node(0, NodeId(0));
        assert_eq!(encoder.node_cell(0), NodeId(0));
        assert_eq!(encoder.node_cell(1), NO_NODE);
    }

    #[test]
    fn proxy_cell_zero_is_absent_and_one_is_the_first_node() {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        assert_eq!(encoder.proxy_cell(0), NO_NODE);
        encoder.set_proxy(0, NodeId(0));
        assert_eq!(encoder.proxy_cell(0), NodeId(0));
        assert_eq!(encoder.proxy_cell(1), NO_NODE);
    }

    #[test]
    fn bool_node_cell_zero_is_absent_and_one_is_the_first_node() {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p q))(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        assert_eq!(encoder.bool_node_cell(0), NO_NODE);
        encoder.set_bool_node(0, NodeId(0));
        assert_eq!(encoder.bool_node_cell(0), NodeId(0));
        assert_eq!(encoder.bool_node_cell(1), NO_NODE);
    }

    #[test]
    #[ignore]
    fn certified_boolean_topology_sample() {
        let list = std::env::var("ENCODING_SAMPLE").unwrap();
        for path in std::fs::read_to_string(list).unwrap().lines() {
            let script = std::fs::read_to_string(path).unwrap();
            let (_session, snapshot, control) = prepared_script(&script);
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder =
                Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                    .ok()
                    .unwrap();
            encoder.compute_polarity();
            let mut junctions = 0;
            let mut eliminated = 0;
            let mut clauses = 0;
            for id in 0..dag.len() as u32 {
                let node = dag.node(id);
                let polarity = encoder.polarity[id as usize];
                if polarity == 0 || !matches!(node.operator, Operator::And | Operator::Or) {
                    continue;
                }
                junctions += 1;
                if dag.flattened(id) {
                    eliminated += 1;
                    let and = node.operator == Operator::And;
                    clauses += usize::from(polarity & if and { POS } else { NEG } != 0)
                        * dag.args(id).len();
                    clauses += usize::from(polarity & if and { NEG } else { POS } != 0);
                }
            }
            println!("TOPOLOGY\t{path}\tnodes={}\tjunctions={junctions}\teliminated_vars={eliminated}\teliminated_gate_clauses={clauses}", dag.len());
        }
    }

    #[test]
    #[ignore]
    fn certified_comp2026_sample_cost() {
        let list = std::env::var("ENCODING_SAMPLE").unwrap();
        let timeout_ms = std::env::var("ENCODING_ARM_TIMEOUT_MS")
            .expect("set a positive per-arm ENCODING_ARM_TIMEOUT_MS")
            .parse::<u64>()
            .unwrap();
        assert!(timeout_ms > 0);
        let limits = CheckLimits {
            timeout: Some(Duration::from_millis(timeout_ms)),
            ..CheckLimits::default()
        };
        let start_order = std::env::var("ENCODING_START_ORDER")
            .map(|s| s.parse::<usize>().unwrap())
            .unwrap_or(0);
        assert!(start_order <= 1);
        let mut paired = 0;
        let mut mismatches = 0;
        let mut timeouts = [0; 2];
        let mut solved_time = [Duration::ZERO; 2];
        let mut count = 0;
        println!("COST_HEADER\tpath\tdisabled_status\tcertified_status\tdisabled_seconds\tcertified_seconds\tdisabled_encode\tcertified_encode\tchecker_seconds\tdisabled_search\tcertified_search\tdisabled_clauses\tcertified_clauses\tdisabled_decisions\tcertified_decisions\tdisabled_conflicts\tcertified_conflicts\tfirst_arm");
        for (index, path) in std::fs::read_to_string(list).unwrap().lines().enumerate() {
            let script = std::fs::read_to_string(path).unwrap();
            let (_session, snapshot, _) = prepared_script(&script);
            let certified_first = !(index + start_order).is_multiple_of(2);
            let (disabled, certified) = if certified_first {
                let certified = cost_arm(&snapshot, &limits, true);
                (cost_arm(&snapshot, &limits, false), certified)
            } else {
                let disabled = cost_arm(&snapshot, &limits, false);
                (disabled, cost_arm(&snapshot, &limits, true))
            };
            for (arm, result) in [&disabled, &certified].iter().enumerate() {
                assert!(
                    matches!(result.status.as_str(), "sat" | "unsat" | "timeout"),
                    "{path}, arm {arm}: {}",
                    result.status
                );
                timeouts[arm] += usize::from(result.status == "timeout");
            }
            if disabled.status != "timeout" && certified.status != "timeout" {
                paired += 1;
                mismatches += usize::from(disabled.status != certified.status);
                solved_time[0] += disabled.elapsed;
                solved_time[1] += certified.elapsed;
            }
            count += 1;
            println!(
                "COST\t{path}\t{}\t{}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{:.9}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                disabled.status, certified.status, disabled.elapsed.as_secs_f64(),
                certified.elapsed.as_secs_f64(), disabled.stats.encode_time.as_secs_f64(),
                certified.stats.encode_time.as_secs_f64(), certified.check_time.as_secs_f64(),
                disabled.stats.search_time.as_secs_f64(), certified.stats.search_time.as_secs_f64(),
                disabled.stats.clauses, certified.stats.clauses,
                disabled.stats.sat.decisions, certified.stats.sat.decisions,
                disabled.stats.sat.conflicts, certified.stats.sat.conflicts,
                if certified_first { "certified" } else { "disabled" },
            );
        }
        println!("COST_SUMMARY\tinstances={count}\tpaired={paired}\tmismatches={mismatches}\tdisabled_timeouts={}\tcertified_timeouts={}\tdisabled_solved_seconds={:.9}\tcertified_solved_seconds={:.9}\tarm_timeout_ms={timeout_ms}",
            timeouts[0], timeouts[1], solved_time[0].as_secs_f64(), solved_time[1].as_secs_f64());
        assert_eq!(mismatches, 0);
    }

    fn producer_trace_fixture() -> (Session, QuerySnapshot, CheckControl) {
        prepared_script(
            "(set-logic QF_UF)
             (declare-sort U 0)
             (declare-const a U)
             (declare-const b U)
             (declare-const p Bool)
             (declare-const q Bool)
             (declare-const r Bool)
             (assert (or (= a b) (= b a)))
             (assert (not (= a b)))
             (assert (not (not p)))
             (assert (= a a))
             (assert (= (or p q) r))
             (check-sat-assuming (r))",
        )
    }

    const SYMMETRY_SAT: &str = cases::SYMMETRY_CASES[0].1;
    const SYMMETRY_UNSAT: &str = cases::SYMMETRY_CASES[1].1;

    #[test]
    fn quantified_ground_omits_unchecked_symmetry() {
        for (script, expected) in [(SYMMETRY_SAT, true), (SYMMETRY_UNSAT, false)] {
            let (_session, snapshot, control) = prepared_script(script);
            let mut stats = EngineStats::default();
            let answer = solve_for_quantified_ground(&snapshot, &control, &mut stats);
            assert_eq!(stats.symmetry_clauses, 0);
            assert_eq!(matches!(answer, EngineAnswer::Sat(_)), expected);
            if !expected {
                assert!(matches!(answer, EngineAnswer::Unsat(_)));
            }
        }
    }

    #[test]
    fn unchecked_symmetry_preserves_the_encoded_state() {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)
             (declare-sort U 0)(declare-fun f (U) U)
             (declare-const a U)(declare-const b U)
             (declare-const c U)(declare-const d U)
             (assert (distinct a b c d))
             (assert (or (= (f c) a) (= (f c) b) (= (f c) c) (= (f c) d)))
             (assert (or (= (f a) a) (= (f a) b) (= (f a) c) (= (f a) d)))
             (assert (or (= (f b) a) (= (f b) b) (= (f b) c) (= (f b) d)))
             (assert (or (= (f d) a) (= (f d) b) (= (f d) c) (= (f d) d)))
             (check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut default = Encoder::new(&snapshot, &dag);
        let mut checked = Encoder::new_with_certificate(
            &snapshot,
            &dag,
            CheckingCertificate::preprocessing_only(&snapshot),
        )
        .ok()
        .unwrap();
        default.encode(&control).unwrap();
        checked.encode(&control).unwrap();
        let clauses = default.submitted_clauses.clone();
        let literals = default.lits.clone();
        let variables = default.solver.num_vars();
        assert_eq!(default.assert_symmetry_breaking(), 0);
        assert_eq!(default.submitted_clauses, clauses);
        assert_eq!(default.lits, literals);
        assert_eq!(default.solver.num_vars(), variables);
        assert!(checked.assert_symmetry_breaking() >= 2);
        default.assert_implied_equalities().unwrap();
        checked.assert_implied_equalities().unwrap();
        assert!(!checked.solver.certificate.failed());
        assert!(checked.solver.certificate.ready_for_search());
        assert!(checked.submitted_clauses.len() > default.submitted_clauses.len());
    }

    #[test]
    fn full_boolean_argument_aliases_preserve_signs() {
        for &(name, body, expected) in cases::CASES {
            if !name.starts_with("bool-arg-formula") {
                continue;
            }
            let (_session, snapshot, control) =
                prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                    &snapshot,
                    UnsatEvidenceLevel::Full,
                ),
            );
            assert_eq!(
                answer_status(answer),
                expected,
                "{name}: {:?}",
                certificate.failure
            );
            assert!(!certificate.failed.get(), "{:?}", certificate.failure);
        }
    }

    #[test]
    fn full_symmetry_certifies_pigeonhole_and_nary_distinct() {
        let nary = "(set-logic QF_UF)(declare-sort U 0)
            (declare-const a U)(declare-const b U)(declare-const c U)
            (declare-const x U)(declare-const y U)(declare-const z U)(declare-const w U)
            (assert (distinct a b c))
            (assert (or (= x a) (= x b) (= x c)))
            (assert (or (= y a) (= y b) (= y c)))
            (assert (or (= z a) (= z b) (= z c)))
            (assert (or (= w a) (= w b) (= w c)))
            (assert (distinct x y z w))(check-sat)";
        for script in [SYMMETRY_UNSAT, nary] {
            let (_session, snapshot, control) = prepared_script(script);
            let mut stats = EngineStats::default();
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut stats,
                CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                    &snapshot,
                    UnsatEvidenceLevel::Full,
                ),
            );
            assert!(stats.symmetry_clauses > 0);
            assert!(!certificate.failed.get(), "{:?}", certificate.failure);
            assert!(
                matches!(answer, EngineAnswer::Unsat(_)),
                "{}",
                answer_status(answer)
            );
            assert_eq!(
                certificate.checker.certified_level(),
                Some(UnsatEvidenceLevel::Full)
            );
        }
    }

    #[test]
    fn symmetry_and_disabled_routes_agree_on_original_queries() {
        let _recording = enable_history_recording();
        for (script, expected, minimum_clauses) in
            [(SYMMETRY_SAT, true, 2), (SYMMETRY_UNSAT, false, 1)]
        {
            let (_session, snapshot, control) = prepared_script(script);
            let mut stats = EngineStats::default();
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut stats,
                CheckingCertificate::preprocessing_only(&snapshot),
            );
            assert!(!certificate.failed.get(), "{:?}", certificate.failure);
            assert!(stats.symmetry_clauses >= minimum_clauses);
            assert_eq!(
                certificate.counts.symmetry_clauses as u64,
                stats.symmetry_clauses
            );
            assert_eq!(matches!(answer, EngineAnswer::Sat(_)), expected);
            if let EngineAnswer::Sat(mut candidate) = answer {
                candidate.reconstruct(&snapshot).unwrap();
                let (values, _) = candidate.into_parts();
                let completed =
                    crate::model::complete_term_values(&snapshot, &values, &control).unwrap();
                assert!(matches!(
                    crate::certify::qf_uf::check_qf_uf(&snapshot, completed, &control),
                    Ok(crate::certify::qf_uf::Certification::Certified(_))
                ));
            } else {
                assert_eq!(
                    certificate.checker.certified_level(),
                    Some(UnsatEvidenceLevel::Lemma)
                );
            }
            let mut disabled_stats = EngineStats::default();
            let disabled = solve_with_symmetry_fault(
                &snapshot,
                &control,
                &mut disabled_stats,
                SymmetryFault::Missing,
            );
            assert_eq!(disabled_stats.symmetry_clauses, 0);
            assert_eq!(matches!(disabled, EngineAnswer::Sat(_)), expected);
            assert!(expected || matches!(disabled, EngineAnswer::Unsat(_)));
        }
    }

    #[test]
    fn symmetry_conjunct_faults_precede_artifact_and_clause_insertion() {
        let _recording = enable_history_recording();
        let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)(declare-const p Bool)(assert (and p (or (= x a) (= x b))))(check-sat)";
        let (_session, snapshot, control) = prepared_script(script);
        for fault in [SymmetryFault::ConjunctPath, SymmetryFault::Occurrence] {
            let mut stats = EngineStats::default();
            solve_with_symmetry_fault(&snapshot, &control, &mut stats, fault);
            assert_eq!(stats.symmetry_clauses, 0);
        }
    }

    #[test]
    fn certified_symmetry_accepts_nested_ranges_and_nary_distinct() {
        let _recording = enable_history_recording();
        for script in [
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-const y U)(assert (and (distinct a b c) (and (or (= x a) (= x b) (= x c)) (or (= y a) (= y b) (= y c)))))(check-sat)",
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)(declare-const p Bool)(assert (and p (or (= x a) (= x b))))(check-sat)",
        ] {
            let (_session, snapshot, control) = prepared_script(script);
            let mut ordinary_stats = EngineStats::default();
            assert!(matches!(solve(&snapshot, &control, &mut ordinary_stats), EngineAnswer::Sat(_)));
            assert_eq!(ordinary_stats.symmetry_clauses, 0);
            let mut stats = EngineStats::default();
            let (answer, certificate) = solve_with_certificate(&snapshot, &control, &mut stats,
                CheckingCertificate::preprocessing_only(&snapshot));
            assert!(matches!(answer, EngineAnswer::Sat(_)));
            assert!(!certificate.failed.get(), "{:?}", certificate.failure);
            assert!(stats.symmetry_clauses > 0);
            assert_eq!(certificate.counts.symmetry_clauses as u64, stats.symmetry_clauses);
            assert!(certificate.sources().contains(&ClauseSource::Symmetry));
        }
    }

    #[test]
    fn unavailable_symmetry_witness_skips_all_clauses_before_search() {
        let _recording = enable_history_recording();
        let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)(declare-const p Bool)(assert p)(assert (or (= x a) (= x b)))(assert (=> p p))(check-sat)";
        let (_session, snapshot, control) = prepared_script(script);
        let mut ordinary_stats = EngineStats::default();
        assert!(matches!(
            solve(&snapshot, &control, &mut ordinary_stats),
            EngineAnswer::Sat(_)
        ));
        assert_eq!(ordinary_stats.symmetry_clauses, 0);
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut stats,
            CheckingCertificate::preprocessing_only(&snapshot),
        );
        assert!(matches!(answer, EngineAnswer::Sat(_)));
        assert!(!certificate.failed.get());
        assert_eq!(stats.symmetry_clauses, 0);
        assert_eq!(certificate.counts.symmetry_clauses, 0);
        assert!(!certificate.sources().contains(&ClauseSource::Symmetry));
    }

    #[test]
    #[ignore]
    fn certified_symmetry_fixture_cost() {
        const PAIRS: usize = 200;
        for &(name, script, expected) in cases::SYMMETRY_CASES {
            let (_session, snapshot, _) = prepared_script(script);
            let mut elapsed = [Duration::ZERO; 2];
            let mut symmetry = [Duration::ZERO; 2];
            let mut checker = Duration::ZERO;
            for index in 0..PAIRS {
                for arm in [index % 2, 1 - index % 2] {
                    let result =
                        cost_arm(&snapshot, &crate::query::CheckLimits::default(), arm == 1);
                    assert_eq!(result.status, expected);
                    if arm == 0 {
                        assert_eq!(result.stats.symmetry_clauses, 0);
                    } else {
                        assert!(result.stats.symmetry_clauses > 0);
                    }
                    elapsed[arm] += result.elapsed;
                    symmetry[arm] += result.stats.symmetry_time;
                    checker += result.check_time;
                }
            }
            println!("SYMMETRY_COST {name} pairs={PAIRS} disabled_total={:.6}s certified_total={:.6}s disabled_symmetry={:.6}s certified_symmetry={:.6}s checker_total={:.6}s theory_mode=AcceptAll", elapsed[0].as_secs_f64(), elapsed[1].as_secs_f64(), symmetry[0].as_secs_f64(), symmetry[1].as_secs_f64(), checker.as_secs_f64());
        }
    }

    #[test]
    fn symmetry_witness_mutations_precede_artifact_and_clause_insertion() {
        let _recording = enable_history_recording();
        for fault in [
            SymmetryFault::Generator,
            SymmetryFault::Binding,
            SymmetryFault::Rule,
            SymmetryFault::Clause,
        ] {
            let (_session, snapshot, control) = prepared_script(SYMMETRY_UNSAT);
            let mut stats = EngineStats::default();
            solve_with_symmetry_fault(&snapshot, &control, &mut stats, fault);
            assert_eq!(stats.symmetry_clauses, 0);
        }
    }

    #[test]
    fn symmetry_witness_rejects_changed_original_assumptions() {
        let _recording = enable_history_recording();
        let (mut session, snapshot, control) = prepared_script(SYMMETRY_UNSAT);
        let changed = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let binding = crate::certify::CheckBinding::for_snapshot(&changed).unwrap();
        let mut stats = EngineStats::default();
        solve_with_symmetry_fault(
            &snapshot,
            &control,
            &mut stats,
            SymmetryFault::Assumption(binding),
        );
    }

    #[test]
    fn certifying_producer_matrix_checks_symmetry_or_emits_none() {
        let _recording = enable_history_recording();
        let input = "(set-logic QF_UF)
            (declare-sort U 0)(declare-const a U)(declare-const b U)
            (declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)
            (assert (= (f (not p)) a))
            (assert (= (f (and p q)) b))
            (assert (= (f (and p p)) b))
            (assert (= (f (or p p)) b))
            (assert (= (f (ite q p p)) b))
            (assert (or (distinct a b) (= a b)))
            (assert (= (ite p a b) a))
            (assert (or (= a b) (= b a)))
            (assert (not (not p)))(assert (= a a))
            (assert q)(check-sat)";
        let (_session, snapshot, control) = prepared_script(input);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        encoder.encode(&control).unwrap();
        assert_eq!(
            encoder.solver.certificate.counts.lowered_roots,
            snapshot.assertions().len()
        );
        for id in 0..dag.len() as u32 {
            if dag.node(id).operator == Operator::Equal && encoder.polarity[id as usize] != 0 {
                assert!(encoder
                    .solver
                    .certificate
                    .aliases()
                    .iter()
                    .any(|&(term, _)| term == TermRef::Original(dag.node(id).term)));
            }
        }
        for operator in [
            Operator::And,
            Operator::Or,
            Operator::Ite,
            Operator::Distinct,
        ] {
            assert!(encoder.solver.certificate.aliases().iter().any(|&(term, _)| {
                matches!(term, TermRef::Original(term) if snapshot.term(term).unwrap().operator == operator)
            }), "missing folded producer: {operator:?}");
        }
        assert_eq!(encoder.assert_symmetry_breaking(), 0);
        let (_symmetry_session, symmetry_snapshot, symmetry_control) =
            prepared_script(SYMMETRY_SAT);
        let symmetry_dag = Dag::build(&symmetry_snapshot, &symmetry_control).unwrap();
        let mut symmetry_encoder = Encoder::new_with_certificate(
            &symmetry_snapshot,
            &symmetry_dag,
            CheckingCertificate::new(&symmetry_snapshot),
        )
        .ok()
        .unwrap();
        symmetry_encoder.encode(&symmetry_control).unwrap();
        assert!(symmetry_encoder.assert_symmetry_breaking() > 0);
        assert!(symmetry_encoder
            .solver
            .certificate
            .sources()
            .contains(&ClauseSource::Symmetry));
        assert!(symmetry_encoder.solver.certificate.ready_for_search());
        encoder.assert_implied_equalities().unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        for source in [
            ClauseSource::Encoding,
            ClauseSource::OriginalAssertion,
            ClauseSource::Symmetry,
            ClauseSource::EqualityLearning,
            ClauseSource::LocalTruth,
            ClauseSource::BooleanDefinition,
            ClauseSource::ProxyDefinition,
            ClauseSource::TermIteDefinition,
        ] {
            let checked = match source {
                ClauseSource::Encoding => false,
                ClauseSource::Symmetry
                | ClauseSource::OriginalAssertion
                | ClauseSource::EqualityLearning
                | ClauseSource::LocalTruth
                | ClauseSource::BooleanDefinition
                | ClauseSource::ProxyDefinition
                | ClauseSource::TermIteDefinition => true,
            };
            assert_eq!(source.checked(), checked, "{source:?}");
            assert_eq!(
                encoder.solver.certificate.sources().contains(&source)
                    || symmetry_encoder
                        .solver
                        .certificate
                        .sources()
                        .contains(&source),
                checked,
                "{source:?}"
            );
        }
        assert!(encoder
            .solver
            .certificate
            .rewrite_ids()
            .iter()
            .all(|rule| RewriteRuleId::ALL.contains(rule)));
        for rule in RewriteRuleId::ALL {
            assert!(
                encoder.solver.certificate.rewrite_ids().contains(&rule),
                "{rule:?}"
            );
        }
        assert_eq!(
            encoder.submitted_clauses,
            encoder
                .solver
                .certificate
                .consumed()
                .iter()
                .map(|(_, clause)| clause.clone())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn preprocessing_census_rejects_unchecked_and_misclassified_origins() {
        for source in [
            ClauseSource::Encoding,
            ClauseSource::Symmetry,
            ClauseSource::OriginalAssertion,
            ClauseSource::EqualityLearning,
            ClauseSource::BooleanDefinition,
            ClauseSource::ProxyDefinition,
            ClauseSource::TermIteDefinition,
        ] {
            let (_session, snapshot, control) =
                prepared_script("(set-logic QF_UF)(assert false)(check-sat)");
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder =
                Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                    .ok()
                    .unwrap();
            let metadata = encoder
                .solver
                .artifact_metadata(encoder.local_artifact)
                .unwrap();
            let spare = encoder.new_var().pos();
            assert!(encoder
                .solver
                .certificate
                .local_truth(&snapshot, spare, &metadata));
            let before = encoder.clauses;
            encoder.add_clause_slice(&[spare], source, encoder.local_artifact);
            assert_eq!(encoder.clauses, before, "{source:?}");
            assert!(!encoder.solver.certificate.ready_for_search());
            assert!(matches!(
                encoder.encode(&control),
                Err(EncodeAbort::Certificate)
            ));
            assert_eq!(encoder.solver.certificate.counts.final_conflicts, 0);
        }
    }

    #[test]
    fn unfinished_preprocessing_blocks_an_already_detected_root_conflict() {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(assert false)(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut certificate = CheckingCertificate::new(&snapshot);
        certificate.producer_fault = Some(PreprocessingFault::Unfinished);
        let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
            .ok()
            .unwrap();
        encoder.encode(&control).unwrap();
        assert!(encoder.root_unsat);
        assert!(!encoder.solver.certificate.failed());
        assert_eq!(encoder.solver.certificate.pending.len(), 1);
        assert!(!encoder.solver.certificate.ready_for_search());
        let mut stats = EngineStats::default();
        assert!(matches!(
            solve_with_preprocessing_fault(
                &snapshot,
                &control,
                &mut stats,
                PreprocessingFault::Unfinished
            ),
            EngineAnswer::Incomplete
        ));
    }

    #[test]
    fn real_lemma_path_retains_only_referenceable_admissions() {
        let _recording = enable_history_recording();
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)             (declare-const a U)(declare-const b U)(declare-const c U)             (declare-fun f (U) U)(declare-fun g (U U) U)             (assert (or (= a b) (= a c)))             (assert (distinct (g (f a) a) (g (f b) b)))             (assert (distinct (g (f a) a) (g (f c) c)))(check-sat)",
        );
        let mut stats = EngineStats::default();
        let (default, _) =
            solve_with_certificate(&snapshot, &control, &mut stats, DisabledCertificateSink);
        let mut checked_stats = EngineStats::default();
        let (checked, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut checked_stats,
            CheckingCertificate::new(&snapshot),
        );
        assert!(matches!(default, EngineAnswer::Unsat(_)));
        assert!(matches!(checked, EngineAnswer::Unsat(_)));
        assert!(!certificate.transient_sites().is_empty());
        assert!(certificate
            .transient_theory_payloads()
            .iter()
            .any(|(_, payload)| matches!(
                payload,
                crate::certify::TheoryPayload::QfUfOrderedConflict { .. }
            )));
        assert_eq!(
            certificate.checker.live_step_count() + certificate.transient_sites().len(),
            certificate.checker.emitted_step_count() as usize,
        );
        assert_eq!(
            certificate.checker.peak_live_step_count(),
            certificate.checker.live_step_count()
        );
        assert_eq!(
            certificate.checker.certified_level(),
            Some(UnsatEvidenceLevel::Lemma)
        );
        assert_eq!(certificate.counts.final_conflicts, 1);
        SKIP_SYMMETRY_BREAKING.with(|skip| skip.set(true));
        let mut comparable_stats = EngineStats::default();
        let (comparable, _) = solve_with_certificate(
            &snapshot,
            &control,
            &mut comparable_stats,
            CheckingCertificate::new(&snapshot),
        );
        SKIP_SYMMETRY_BREAKING.with(|skip| skip.set(false));
        assert!(matches!(comparable, EngineAnswer::Unsat(_)));
        assert_eq!(stats.sat.conflicts, comparable_stats.sat.conflicts);
    }

    #[test]
    fn checked_entry_accepts_encoding_symmetry_and_euf() {
        let cases = cases::CASES
            .iter()
            .map(|&(name, body, expected)| {
                (
                    name,
                    format!("(set-logic QF_UF){body}(check-sat)"),
                    expected,
                )
            })
            .chain(
                cases::SYMMETRY_CASES
                    .iter()
                    .map(|&(name, script, expected)| (name, script.to_owned(), expected)),
            );
        for (name, script, expected) in cases {
            let (_session, snapshot, control) = prepared_script(&script);
            let (answer, evidence) =
                solve_checked(&snapshot, &control, &mut EngineStats::default());
            assert_eq!(
                evidence,
                (expected == "unsat").then_some(UnsatEvidenceLevel::Lemma),
                "{name}"
            );
            assert_eq!(answer_status(answer), expected, "{name}");
        }
    }

    #[test]
    fn checked_entry_preserves_ordinary_incomplete_without_evidence() {
        let (_session, snapshot, _) = prepared_script("(assert false)(check-sat)");
        let certificate = CheckingCertificate::new(&snapshot);
        let (answer, evidence) = certificate.finish_answer(EngineAnswer::Incomplete);
        assert!(matches!(answer, EngineAnswer::Incomplete));
        assert_eq!(evidence, None);
    }

    #[test]
    fn checked_entry_rejects_unsat_without_accepted_lemma() {
        let (_session, snapshot, control) = prepared_script("(assert false)(check-sat)");
        let EngineAnswer::Unsat(artifacts) =
            solve(&snapshot, &control, &mut EngineStats::default())
        else {
            panic!("disabled certificate solve did not return UNSAT");
        };
        let certificate = CheckingCertificate::new(&snapshot);
        let (answer, evidence) = certificate.finish_answer(EngineAnswer::Unsat(artifacts));
        assert!(matches!(answer, EngineAnswer::CertificateFailure(error)
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD));
        assert_eq!(evidence, None);
    }

    #[test]
    fn checked_entry_transports_failure_without_terminal_evidence() {
        for fault in [
            PreprocessingFault::Rejected(ClauseSource::BooleanDefinition),
            PreprocessingFault::Incomplete(ClauseSource::BooleanDefinition),
            PreprocessingFault::Unfinished,
        ] {
            let (_session, snapshot, _) = producer_trace_fixture();
            let cancellation = crate::query::CancellationToken::new();
            let control = CheckControl::new(&CheckLimits {
                cancellation: Some(cancellation.clone()),
                ..CheckLimits::default()
            });
            let mut certificate = CheckingCertificate::new(&snapshot);
            certificate.control = Some(&control);
            certificate.producer_fault = Some(fault);
            let mut stats = EngineStats::default();
            let (answer, certificate) =
                solve_with_certificate(&snapshot, &control, &mut stats, certificate);
            cancellation.cancel();
            let (answer, evidence) = certificate.finish_answer(answer);
            let EngineAnswer::CertificateFailure(error) = answer else {
                panic!("{fault:?}")
            };
            assert_eq!(
                error.is_rejected(),
                matches!(fault, PreprocessingFault::Rejected(_))
            );
            assert_eq!(evidence, None);
            assert_eq!(stats.search_time, Duration::ZERO);
        }
    }

    #[test]
    fn a_saturated_registry_keeps_the_checked_search_and_its_evidence() {
        let mut script = String::from("(set-logic QF_UF)");
        for pigeon in 0..8 {
            for hole in 0..7 {
                script += &format!("(declare-const x{pigeon}_{hole} Bool)");
            }
            script += "(assert (or";
            for hole in 0..7 {
                script += &format!(" x{pigeon}_{hole}");
            }
            script += "))";
        }
        for hole in 0..7 {
            for first in 0..8 {
                for second in first + 1..8 {
                    script += &format!("(assert (not (and x{first}_{hole} x{second}_{hole})))");
                }
            }
        }
        script += "(check-sat)";
        let run = |exact: Option<usize>| {
            let (_session, snapshot, control) = prepared_script(&script);
            super::super::artifact::EXACT_ENTRIES_FOR_TEST.with(|entries| entries.set(exact));
            let mut stats = EngineStats::default();
            let (answer, evidence) = solve_checked(&snapshot, &control, &mut stats);
            super::super::artifact::EXACT_ENTRIES_FOR_TEST.with(|entries| entries.set(None));
            assert!(matches!(answer, EngineAnswer::Unsat(_)), "{exact:?}");
            (
                evidence,
                stats.sat.conflicts,
                stats.sat.learned_clauses,
                stats.sat.decisions,
            )
        };
        let exact = run(None);
        assert!(exact.1 > 100, "{exact:?}");
        assert_eq!(run(Some(0)), exact);
        assert_eq!(run(Some(64)), exact);
    }

    #[test]
    fn checked_entry_preserves_expired_control() {
        let (_session, snapshot, _) = producer_trace_fixture();
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        });
        let mut stats = EngineStats::default();
        let (answer, evidence) = solve_checked(&snapshot, &control, &mut stats);
        assert!(matches!(
            answer,
            EngineAnswer::Stopped(StopReason::TimedOut)
        ));
        assert_eq!(evidence, None);
        assert_eq!(stats.dag_nodes, 0);
    }

    #[test]
    fn qf_uf_producers_round_trip_through_answer_certifier() {
        let (_session, snapshot, control) = producer_trace_fixture();
        let certificate = CheckingCertificate::new(&snapshot);
        let mut stats = EngineStats::default();
        let (answer, certificate) =
            solve_with_certificate(&snapshot, &control, &mut stats, certificate);

        assert!(matches!(answer, EngineAnswer::Unsat(_)));
        assert_eq!(
            certificate.checker.certified_level(),
            Some(UnsatEvidenceLevel::Lemma)
        );
        assert_eq!(
            certificate.counts.roots,
            snapshot.assertions().len() + snapshot.assumptions().len()
        );
        assert!(certificate.counts.definitions > 0);
        assert!(certificate.counts.rewrites >= RewriteRuleId::ALL.len());
        assert!(certificate.counts.implied_equalities > 0);
        assert_eq!(certificate.counts.final_conflicts, 1);
        assert_eq!(stats.symmetry_clauses, 0);
    }

    #[test]
    fn rejected_certificate_step_precedes_clause_insertion() {
        let (_session, snapshot, control) = producer_trace_fixture();
        let certificate =
            CheckingCertificate::with_fault(&snapshot, CertificateFault::DefinitionClause);
        let mut stats = EngineStats::default();
        let (answer, certificate) =
            solve_with_certificate(&snapshot, &control, &mut stats, certificate);

        assert!(matches!(answer, EngineAnswer::Incomplete));
        assert_eq!(certificate.checker.certified_level(), None);
        assert_eq!(certificate.counts.definitions, 0);
        assert_eq!(certificate.counts.final_conflicts, 0);
        assert_eq!(stats.clauses, 1);

        let (_session, snapshot, control) = producer_trace_fixture();
        let certificate =
            CheckingCertificate::with_fault(&snapshot, CertificateFault::FinalConflict);
        let mut stats = EngineStats::default();
        let (answer, certificate) =
            solve_with_certificate(&snapshot, &control, &mut stats, certificate);

        assert!(matches!(answer, EngineAnswer::Incomplete));
        assert_eq!(certificate.checker.certified_level(), None);
        assert!(certificate.counts.definitions > 0);
        assert_eq!(certificate.counts.final_conflicts, 0);
    }

    #[test]
    fn qf_uf_pass_artifacts_keep_discipline_provenance_and_reconstruction_to_answer() {
        let script = "(set-logic QF_UF)\
            (declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
            (declare-const x U)(assert (distinct a b c))\
            (assert (or (= x a) (= x b) (= x c)))\
            (declare-sort V 0)(declare-const d V)(declare-const e V)\
            (declare-const y V)(declare-const z V)\
            (assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))\
            (declare-const p Bool)(declare-const q Bool)\
            (define-fun guard () Bool (and p q))\
            (declare-sort W 0)(declare-const u0 W)(declare-const u1 W)\
            (declare-fun h (Bool) W)\
            (assert (= (h guard) (ite guard u0 u1)))\
            (assert (distinct a b c))\
            (check-sat-assuming (guard))";
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut all_assertions = dag.assertion_provenance(0).clone();
        for index in 1..dag.assertions.len() {
            all_assertions = all_assertions
                .union(dag.assertion_provenance(index))
                .unwrap();
        }
        let learned_root = dag.assertion_provenance(2).clone();
        let mut encoder = Encoder::new(&snapshot, &dag);
        encoder.encode(&control).unwrap();
        let symmetry_clauses = encoder.assert_symmetry_breaking();
        let learned_equalities = encoder.assert_implied_equalities().unwrap();
        assert_eq!(symmetry_clauses, 0);
        assert!(learned_equalities > 0);
        encoder.solver.validate_artifacts(&snapshot).unwrap();
        encoder.candidate.validate_for(&encoder.solver).unwrap();

        let mut saw_local = false;
        let mut saw_assumption_definition = false;
        let mut saw_assertion = false;
        let mut saw_symmetry = false;
        let mut saw_equality_learning = false;
        for clause in &encoder.candidate.clauses {
            let metadata = encoder.candidate.metadata(&encoder.solver, clause).unwrap();
            match clause.source {
                ClauseSource::Encoding
                | ClauseSource::LocalTruth
                | ClauseSource::BooleanDefinition
                | ClauseSource::ProxyDefinition
                | ClauseSource::TermIteDefinition
                    if metadata.discipline() == PassDiscipline::Local =>
                {
                    saw_local = true;
                    assert!(metadata.provenance().as_slice().is_empty());
                }
                ClauseSource::Encoding
                | ClauseSource::LocalTruth
                | ClauseSource::BooleanDefinition
                | ClauseSource::ProxyDefinition
                | ClauseSource::TermIteDefinition => {
                    saw_assumption_definition = true;
                    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
                    let assumptions = metadata.single_query_key().unwrap().assumptions();
                    assert_eq!(assumptions.len(), 1);
                    assert_eq!((assumptions[0].ordinal, assumptions[0].negated), (0, false));
                }
                ClauseSource::OriginalAssertion => {
                    saw_assertion = true;
                    assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
                    assert_eq!(metadata.provenance().as_slice().len(), 1);
                }
                ClauseSource::Symmetry => {
                    saw_symmetry = true;
                    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
                    assert_eq!(metadata.provenance(), &all_assertions);
                }
                ClauseSource::EqualityLearning => {
                    saw_equality_learning = true;
                    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
                    assert_eq!(metadata.provenance(), &learned_root);
                }
            }
        }
        assert!(saw_local);
        assert!(saw_assumption_definition);
        assert!(saw_assertion);
        assert!(!saw_symmetry);
        assert!(saw_equality_learning);

        let assumptions = encoder.assumption_lits();
        assert_eq!(
            encoder.solver.solve(&assumptions, &mut || false),
            SolveResult::Sat
        );
        let values = encoder.ground_values();
        let mut candidate = encoder.into_candidate(&snapshot, values).0.unwrap();
        candidate.reconstruct(&snapshot).unwrap();
        assert!(
            candidate
                .reconstruction()
                .pass_record_count(ReconstructionPass::BooleanEncoding)
                > 0
        );
        assert!(
            candidate
                .reconstruction()
                .pass_record_count(ReconstructionPass::FreshIte)
                > 0
        );
        assert!(candidate.reconstruction().record_count() > dag.len());
        let inspected_answer: EngineAnswer = EngineAnswer::Sat(candidate);
        assert!(matches!(inspected_answer, EngineAnswer::Sat(_)));

        let mut stats = EngineStats::default();
        let answer = solve(&snapshot, &control, &mut stats);
        assert_eq!(stats.symmetry_clauses, 0);
        assert!(stats.learned_equalities > 0);
        assert!(matches!(answer, EngineAnswer::Sat(_)));
    }

    #[test]
    fn encoded_atoms_project_back_to_typed_ir_and_exact_input_occurrences() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
        let q_decl = session.declare("q", &[sort], session.bool_sort()).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let q = session.apply(q_decl, &[a]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let ba = session.construct(Operator::Equal, &[b, a]).unwrap();
        let first = session.assert(ab, None).unwrap();
        let second = session.assert(ba, None).unwrap();
        let third = session.assert(q, None).unwrap();
        let inputs = [p, p, not_p];
        let snapshot = session
            .prepare_query(&inputs, CheckLimits::default())
            .unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = Encoder::new(&snapshot, &dag);
        encoder.encode(&control).unwrap();

        let a_ir = snapshot.ir_id(a).unwrap();
        let b_ir = snapshot.ir_id(b).unwrap();
        let p_ir = snapshot.ir_id(p).unwrap();
        let (equality, boolean) = {
            let mut arena = snapshot.ir_arena().unwrap().write().unwrap();
            let equality = arena.intern_equality_atom(a_ir, b_ir).unwrap();
            assert_eq!(arena.intern_equality_atom(b_ir, a_ir), Ok(equality));
            (equality, arena.intern_boolean_atom(p_ir).unwrap())
        };
        assert_ne!(equality, boolean);
        let eq_lit = encoder.solver.theory().atom_lit(equality).unwrap();
        let p_lit = encoder.solver.theory().atom_lit(boolean).unwrap();
        assert!(encoder.solver.is_frozen(p_lit.var()));
        assert!(encoder
            .solver
            .theory()
            .local_atoms(eq_lit.var())
            .contains(&equality));
        assert!(encoder
            .solver
            .theory()
            .local_atoms(p_lit.var())
            .contains(&boolean));
        for (atom, lit) in encoder.solver.theory().atom_bindings() {
            assert!(encoder
                .solver
                .theory()
                .local_atoms(lit.var())
                .contains(&atom));
            assert!(snapshot
                .ir_arena()
                .unwrap()
                .read()
                .unwrap()
                .atom(atom)
                .is_ok());
        }
        for (index, &theory_atom) in encoder.theory_atom.iter().enumerate() {
            if theory_atom {
                assert!(!encoder
                    .solver
                    .theory()
                    .local_atoms(Var(index as u32))
                    .is_empty());
            }
        }
        let a_node = encoder.solver.theory().term_node(a_ir).unwrap();
        let q_ir = snapshot.ir_id(q).unwrap();
        let q_node = encoder.solver.theory().term_node(q_ir).unwrap();
        assert_ne!(a_node, q_node);
        assert_eq!(snapshot.ir_term(p_ir), Some(p));
        assert_eq!(
            encoder.projection.input_origins().collect::<Vec<_>>(),
            vec![
                IrInputOrigin::Assertion {
                    id: first,
                    term: ab,
                    root: snapshot.ir_id(ab).unwrap(),
                },
                IrInputOrigin::Assertion {
                    id: second,
                    term: ba,
                    root: snapshot.ir_id(ba).unwrap(),
                },
                IrInputOrigin::Assertion {
                    id: third,
                    term: q,
                    root: q_ir,
                },
                IrInputOrigin::Assumption {
                    ordinal: 0,
                    term: p,
                    root: p_ir,
                    atom: p_ir,
                    negated: false,
                },
                IrInputOrigin::Assumption {
                    ordinal: 1,
                    term: p,
                    root: p_ir,
                    atom: p_ir,
                    negated: false,
                },
                IrInputOrigin::Assumption {
                    ordinal: 2,
                    term: not_p,
                    root: snapshot.ir_id(not_p).unwrap(),
                    atom: p_ir,
                    negated: true,
                },
            ]
        );

        let x = encoder.solver.new_var();
        let y = encoder.solver.new_var();
        assert!(encoder.solver.add_clause(&[p_lit, x.pos(), y.pos()]));
        assert!(encoder.solver.add_clause(&[p_lit]));
        encoder.solver.reduce();
        assert!(encoder.solver.is_frozen(p_lit.var()));
        assert_eq!(encoder.solver.solve(&[], &mut || false), SolveResult::Sat);
        let p_node = (0..dag.len() as u32)
            .find(|&id| dag.node(id).term == p)
            .unwrap();
        assert_eq!(encoder.ground_values()[p_node as usize], 1);

        let repeated = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let dag = Dag::build(&repeated, &control).unwrap();
        let mut next = Encoder::new(&repeated, &dag);
        next.encode(&control).unwrap();
        assert_eq!(repeated.ir_id(a), Some(a_ir));
        assert_eq!(repeated.ir_id(p), Some(p_ir));
        assert!(next.solver.theory().atom_lit(equality).is_some());
        assert!(next.solver.theory().atom_lit(boolean).is_some());

        let mut alias_session = Session::new();
        let alias_sort = alias_session.declare_sort("AliasU").unwrap();
        let alias_bool = alias_session.bool_sort();
        let alias_p_decl = alias_session.declare("alias_p", &[], alias_bool).unwrap();
        let alias_f_decl = alias_session
            .declare("alias_f", &[alias_bool], alias_sort)
            .unwrap();
        let alias_p = alias_session.apply(alias_p_decl, &[]).unwrap();
        let truth = alias_session.bool_const(true).unwrap();
        let normalized = alias_session
            .construct(Operator::Equal, &[truth, alias_p])
            .unwrap();
        let normalized_app = alias_session.apply(alias_f_decl, &[normalized]).unwrap();
        let p_app = alias_session.apply(alias_f_decl, &[alias_p]).unwrap();
        let same = alias_session
            .construct(Operator::Equal, &[normalized_app, p_app])
            .unwrap();
        alias_session.assert(same, None).unwrap();
        let alias_snapshot = alias_session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let alias_dag = Dag::build(&alias_snapshot, &control).unwrap();
        let mut alias_encoder = Encoder::new(&alias_snapshot, &alias_dag);
        alias_encoder.encode(&control).unwrap();
        let alias_p_ir = alias_snapshot.ir_id(alias_p).unwrap();
        let normalized_ir = alias_snapshot.ir_id(normalized).unwrap();
        let (alias_p_atom, normalized_atom) = {
            let mut arena = alias_snapshot.ir_arena().unwrap().write().unwrap();
            (
                arena.intern_boolean_atom(alias_p_ir).unwrap(),
                arena.intern_boolean_atom(normalized_ir).unwrap(),
            )
        };
        assert_eq!(
            alias_encoder.solver.theory().atom_lit(alias_p_atom),
            alias_encoder.solver.theory().atom_lit(normalized_atom)
        );
        assert_eq!(
            alias_encoder.solver.theory().term_node(alias_p_ir),
            alias_encoder.solver.theory().term_node(normalized_ir)
        );
    }

    #[test]
    fn repeated_equalities_keep_distinct_projection_aliases() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let bool_sort = session.bool_sort();
        let p_decl = session.declare("p", &[], bool_sort).unwrap();
        let f_decl = session.declare("f", &[bool_sort], sort).unwrap();
        let z_decl = session.declare("z", &[], sort).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let alias = session.construct(Operator::Equal, &[truth, p]).unwrap();
        let fp = session.apply(f_decl, &[p]).unwrap();
        let fa = session.apply(f_decl, &[alias]).unwrap();
        let z = session.apply(z_decl, &[]).unwrap();
        let first = session.construct(Operator::Equal, &[fp, z]).unwrap();
        let second = session.construct(Operator::Equal, &[z, fa]).unwrap();
        session.assert(first, None).unwrap();
        session.assert(second, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = Encoder::new(&snapshot, &dag);
        encoder.encode(&control).unwrap();
        let find = |term| {
            (0..dag.len() as u32)
                .find(|&id| dag.node(id).term == term)
                .unwrap()
        };
        let (fp_id, fa_id, z_id) = (find(fp), find(fa), find(z));
        let (fp_node, fa_node, z_node) = (
            encoder.node_cell(fp_id),
            encoder.node_cell(fa_id),
            encoder.node_cell(z_id),
        );
        assert_eq!(fp_node, fa_node);
        let lit = encoder.equality(fp_node, z_node, fp_id, z_id);
        assert_eq!(encoder.equality(z_node, fp_node, z_id, fp_id), lit);
        assert_eq!(encoder.equality(fa_node, z_node, fa_id, z_id), lit);
        let (first_atom, second_atom) = {
            let mut arena = snapshot.ir_arena().unwrap().write().unwrap();
            (
                arena
                    .intern_equality_atom(dag.ir_id(fp_id), dag.ir_id(z_id))
                    .unwrap(),
                arena
                    .intern_equality_atom(dag.ir_id(fa_id), dag.ir_id(z_id))
                    .unwrap(),
            )
        };
        assert_ne!(first_atom, second_atom);
        assert_eq!(encoder.solver.theory().atom_lit(first_atom), Some(lit));
        assert_eq!(encoder.solver.theory().atom_lit(second_atom), Some(lit));
        assert!(encoder.candidate.validate_for(&encoder.solver).is_ok());
        assert_eq!(encoder.solver.solve(&[], &mut || false), SolveResult::Sat);
        let values = encoder.ground_values();
        assert_eq!(values[fp_id as usize], values[z_id as usize]);
        assert_eq!(values[fa_id as usize], values[z_id as usize]);
    }

    #[test]
    fn retained_atom_and_term_counts_are_measured_under_scope_churn() {
        let mut session = Session::new();
        let baseline = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let baseline_arena = baseline.ir_arena().unwrap().read().unwrap();
        let initial = (baseline_arena.len(), baseline_arena.atom_len());
        drop(baseline_arena);
        let control = CheckControl::new(&CheckLimits::default());
        let mut first_atom = None;
        for _ in 0..24 {
            session.push(1).unwrap();
            let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
            let term = session.apply(declaration, &[]).unwrap();
            session.assert(term, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder = Encoder::new(&snapshot, &dag);
            encoder.encode(&control).unwrap();
            let ir = snapshot.ir_id(term).unwrap();
            let atom = snapshot
                .ir_arena()
                .unwrap()
                .write()
                .unwrap()
                .intern_boolean_atom(ir)
                .unwrap();
            if let Some(first) = first_atom {
                assert_ne!(first, atom);
            } else {
                first_atom = Some(atom);
            }
            session.pop(1).unwrap();
            session.reset_assertions().unwrap();
        }
        let final_snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let final_arena = final_snapshot.ir_arena().unwrap().read().unwrap();
        let retained = (final_arena.len(), final_arena.atom_len());
        assert_eq!((retained.0 - initial.0, retained.1 - initial.1), (24, 24));
        assert!(final_arena.atom(first_atom.unwrap()).is_ok());
        drop(final_arena);
        session.reset().unwrap();
        let after_reset = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let fresh = after_reset.ir_arena().unwrap().read().unwrap();
        assert_eq!((fresh.len(), fresh.atom_len()), (0, 0));
        assert!(matches!(
            fresh.atom(first_atom.unwrap()),
            Err(super::super::ir::IrError::ForeignEpoch)
        ));
    }

    fn sat_translation_fixture() -> (Session, QuerySnapshot, TermRef, TermRef, TermRef) {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let equality = session.construct(Operator::Equal, &[a, b]).unwrap();
        session.assert(equality, None).unwrap();
        session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        (
            session,
            snapshot,
            TermRef::Original(p),
            TermRef::Original(a),
            TermRef::Original(b),
        )
    }

    fn transient_preserves_canonical_polarity<P: sat::certificate::ProofPolicy>() {
        use crate::certify::{
            QfUfNode, TheoryPayload, TransientEvidence, TransientPayload, TransientSite,
        };
        let (_session, snapshot, p, _, _) = sat_translation_fixture();
        let mut certificate = CheckingCertificate::<P>::with_level(
            &snapshot,
            if P::ENABLED {
                UnsatEvidenceLevel::Full
            } else {
                UnsatEvidenceLevel::Lemma
            },
        );
        let not_p = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([p]),
                },
            )
            .unwrap();
        let binding = certificate.builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: p,
        });
        assert!(certificate.submit(binding).is_some());
        assert!(certificate.alias(not_p, Var(0).neg()));
        assert!(certificate.atom(not_p, Var(1).pos()));
        assert_eq!(
            certificate.check_transient(TransientEvidence {
                site: TransientSite::TheoryConflict,
                clause: Box::new([
                    SatLiteral::from(Var(0).neg()),
                    SatLiteral::from(Var(1).neg())
                ]),
                payload: TransientPayload::Theory(Some(TheoryPayload::QfUfOrderedConflict {
                    literals: Box::new([QfUfNode::Term(not_p), QfUfNode::Term(not_p)]),
                    steps: Box::new([]),
                })),
            }),
            Ok(())
        );
        assert!(!certificate.failed());
        assert_eq!(
            certificate.check_transient(TransientEvidence {
                site: TransientSite::TheoryConflict,
                clause: Box::new([
                    SatLiteral::from(Var(0).pos()),
                    SatLiteral::from(Var(1).neg()),
                ]),
                payload: TransientPayload::Theory(Some(TheoryPayload::QfUfOrderedConflict {
                    literals: Box::new([QfUfNode::Term(not_p), QfUfNode::Term(not_p)]),
                    steps: Box::new([]),
                })),
            }),
            Err(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidQfUfWitness,
            ))
        );
        assert!(certificate.failed());
    }

    #[test]
    fn sat_translation_transient_preserves_canonical_polarity() {
        transient_preserves_canonical_polarity::<sat::certificate::NoLrat>();
        transient_preserves_canonical_polarity::<sat::certificate::ProofIds>();
    }

    #[test]
    fn sat_translation_missing_bindings_do_not_fall_back() {
        use crate::certify::{
            TransientCertificateFailure, TransientEvidence, TransientPayload, TransientSite,
        };
        let (_session, snapshot, p, _, _) = sat_translation_fixture();
        for variable in [1, u32::MAX >> 1] {
            for lit in [Var(variable).pos(), Var(variable).neg()] {
                let mut certificate = CheckingCertificate::new(&snapshot);
                assert!(certificate.atom(p, Var(0).pos()));
                let emitted = certificate.checker.emitted_step_count();
                assert_eq!(certificate.literal_term(&snapshot, lit), None);
                assert_eq!(
                    certificate.check_transient(TransientEvidence {
                        site: TransientSite::LearnedClause,
                        clause: Box::new([SatLiteral::from(lit)]),
                        payload: TransientPayload::TrustedLearnedClause,
                    }),
                    Err(TransientCertificateFailure::MISSING_PAYLOAD)
                );
                assert_eq!(certificate.checker.emitted_step_count(), emitted);
                assert!(certificate.failed());
                assert!(!certificate.ready_for_search());
            }
        }
    }

    #[test]
    fn sat_translation_alias_records_and_preserves_first_binding() {
        let (_session, snapshot, _, a, b) = sat_translation_fixture();
        let mut certificate = CheckingCertificate::new(&snapshot);
        let equality = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Equal,
                    arguments: Box::new([a, b]),
                },
            )
            .unwrap();
        let binding = certificate.builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: equality,
        });
        assert!(certificate.submit(binding).is_some());
        assert!(certificate.remember_equality(a, b, Var(0).pos()));
        let not_equal = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([equality]),
                },
            )
            .unwrap();
        assert!(certificate.alias(not_equal, Var(0).neg()));
        assert_eq!(
            certificate.literal_term(&snapshot, Var(0).neg()),
            Some(not_equal)
        );
        let twice = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([not_equal]),
                },
            )
            .unwrap();
        assert!(certificate.alias(twice, Var(0).pos()));
        assert_eq!(
            certificate.literal_term(&snapshot, Var(0).neg()),
            Some(not_equal)
        );
        let positive = certificate.literal_term(&snapshot, Var(0).pos()).unwrap();
        assert_ne!(positive, not_equal);
        assert_ne!(positive, twice);
        assert!(!certificate.failed());
    }

    #[test]
    fn sat_translation_default_definition_records_and_preserves_first_binding() {
        let (_session, snapshot, _, a, b) = sat_translation_fixture();
        let mut certificate = CheckingCertificate::new(&snapshot);
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        assert!(certificate.local_truth(&snapshot, Var(0).pos(), &metadata));
        let equality = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Equal,
                    arguments: Box::new([a, b]),
                },
            )
            .unwrap();
        let binding = certificate.builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: equality,
        });
        assert!(certificate.submit(binding).is_some());
        assert!(certificate.remember_equality(a, b, Var(1).pos()));
        let not_equal = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([equality]),
                },
            )
            .unwrap();
        assert!(certificate.default_definition(
            &snapshot,
            DefaultDefinition {
                term: not_equal,
                lit: Var(1).neg(),
                auxiliaries: &[],
                direction: DefinitionDirection::Both,
                clauses: &mut Vec::new(),
            },
            &metadata
        ));
        assert_eq!(
            certificate.literal_term(&snapshot, Var(1).neg()),
            Some(not_equal)
        );
        let twice = certificate
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([not_equal]),
                },
            )
            .unwrap();
        assert!(certificate.default_definition(
            &snapshot,
            DefaultDefinition {
                term: twice,
                lit: Var(1).pos(),
                auxiliaries: &[],
                direction: DefinitionDirection::Both,
                clauses: &mut Vec::new(),
            },
            &metadata
        ));
        assert_eq!(
            certificate.literal_term(&snapshot, Var(1).neg()),
            Some(not_equal)
        );
        assert!(!certificate.failed());
    }

    #[test]
    fn sat_translation_slot_rejects_sparse_variables_without_growth() {
        let (_session, snapshot, p, _, _) = sat_translation_fixture();
        for variable in [1, u32::MAX >> 1, u32::MAX] {
            let mut certificate = CheckingCertificate::new(&snapshot);
            assert!(certificate.atom(p, Var(0).pos()));
            let size = (
                certificate.sat_terms.len(),
                certificate.sat_terms.capacity(),
            );
            assert!(certificate.sat_term_slot(variable).is_none());
            assert_eq!(
                (
                    certificate.sat_terms.len(),
                    certificate.sat_terms.capacity()
                ),
                size
            );
            assert_eq!(
                certificate.failure,
                Some(CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition
                ))
            );
            assert!(certificate.failed());
        }
    }

    /// Reading a certificate history buffer without the opt-in panics at the
    /// read with the history-recording message; the buffer is never handed out.
    #[test]
    #[should_panic(expected = "history recording was never enabled for this certificate")]
    fn reading_a_certificate_history_buffer_without_the_opt_in_panics() {
        let (_session, snapshot, _control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(check-sat)");
        let certificate = CheckingCertificate::new(&snapshot);
        certificate.consumed();
    }
}

#[cfg(test)]
mod lrat_tests {
    use super::tests::prepared_script;
    use super::*;

    fn run(script: &str) -> (EngineStats, CertificateStepCounts) {
        let _recording = enable_history_recording();
        let (_session, snapshot, control) = prepared_script(script);
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut stats,
            CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                &snapshot,
                UnsatEvidenceLevel::Full,
            ),
        );
        assert!(
            matches!(answer, EngineAnswer::Unsat(_)),
            "failure={:?}; sites={:?}; answer={:?}; script={script}",
            certificate.failure,
            certificate.transient_sites(),
            match &answer {
                EngineAnswer::CertificateFailure(f) => Some(*f),
                _ => None,
            }
        );
        assert_eq!(
            certificate.checker.certified_level(),
            Some(UnsatEvidenceLevel::Full)
        );
        assert_eq!(certificate.counts.final_conflicts, 1);
        assert!(certificate.terminal.is_some());
        (stats, certificate.counts)
    }

    const BINARY: &str = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)
        (assert (or a b))(assert (or a (not b)))
        (assert (or (not a) b))(assert (or (not a) (not b)))(check-sat)";

    #[test]
    fn moved_clause_handoff_preserves_exact_occurrences_and_rejects_mutations() {
        let _recording = enable_history_recording();
        let script = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)
            (assert (or a b))(assert (or a b))(check-sat)";
        for mutation in 0..5 {
            let (_session, snapshot, _control) = prepared_script(script);
            let mut certificate = CheckingCertificate::new(&snapshot);
            let roots = snapshot.assertions();
            let terms = snapshot.term(roots[0].term).unwrap().arguments.to_vec();
            for (variable, term) in terms.into_iter().enumerate() {
                assert!(certificate.atom(TermRef::Original(term), Var(variable as u32).pos()));
            }
            let clause = vec![Var(0).pos(), Var(1).pos()];
            let mut handles = Vec::new();
            for root in roots {
                let step = certificate.builder.step(CertificateRule::SatRootLowering {
                    occurrence: InputOccurrence::Assertion(root.id),
                    clauses: vec![sat_clause(&clause)].into_boxed_slice(),
                });
                handles.push(
                    certificate
                        .submit_clauses(step, ClauseSource::OriginalAssertion)
                        .unwrap(),
                );
            }
            assert_ne!(handles[0], handles[1]);
            assert_eq!(
                certificate.pending[0].0,
                AcceptedClauseId::new(handles[0], 0)
            );
            assert_eq!(
                certificate.pending[1].0,
                AcceptedClauseId::new(handles[1], 0)
            );
            let mut altered = clause.clone();
            let source = match mutation {
                1 => {
                    altered.reverse();
                    ClauseSource::OriginalAssertion
                }
                2 => {
                    altered[0] = !altered[0];
                    ClauseSource::OriginalAssertion
                }
                3 => {
                    altered[0] = Var(2).pos();
                    ClauseSource::OriginalAssertion
                }
                4 => ClauseSource::ProxyDefinition,
                _ => ClauseSource::OriginalAssertion,
            };
            assert_eq!(
                certificate.before_clause(&altered, source, ArtifactId::LOCAL),
                mutation == 0
            );
            if mutation == 0 {
                assert!(certificate.before_clause(&clause, source, ArtifactId::LOCAL));
                assert!(certificate.ready_for_search());
                assert_eq!(
                    certificate
                        .consumed()
                        .iter()
                        .map(|(id, _)| *id)
                        .collect::<Vec<_>>(),
                    handles
                        .iter()
                        .map(|&id| AcceptedClauseId::new(id, 0))
                        .collect::<Vec<_>>()
                );
            } else {
                assert!(certificate.failed());
                assert!(!certificate.ready_for_search());
                assert!(certificate.consumed().is_empty());
            }
        }
    }

    #[test]
    fn lemma_evidence_uses_zero_cost_proof_policy() {
        let _recording = enable_history_recording();
        fn no_lrat<C: sat::certificate::ProofPolicy<ProofClauses = sat::certificate::NoLrat>>(
            _: &C,
        ) {
        }
        let (_session, snapshot, control) = prepared_script(BINARY);
        let certificate = CheckingCertificate::new(&snapshot);
        no_lrat(&certificate);
        assert!(!certificate.wants_rup());
        assert_eq!(
            std::mem::size_of::<
                <CheckingCertificate<'_> as sat::certificate::ProofPolicy>::ProofClauses,
            >(),
            0
        );
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            certificate,
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)));
        assert_eq!(
            certificate.checker.certified_level(),
            Some(UnsatEvidenceLevel::Lemma)
        );
        assert!(certificate
            .transient_sites()
            .contains(&crate::certify::TransientSite::LearnedClause));
        assert!(certificate.accepted_clauses.is_empty());
        assert!(certificate.accepted_clause_keys.is_empty());
    }

    #[test]
    fn lemma_solver_retains_no_proof_clause_storage() {
        let _recording = enable_history_recording();
        fn check<P: sat::certificate::ProofPolicy>(level: UnsatEvidenceLevel) {
            let (_session, snapshot, control) = prepared_script(BINARY);
            let dag = Dag::build(&snapshot, &control).unwrap();
            let certificate = CheckingCertificate::<P>::with_level(&snapshot, level);
            let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
                .ok()
                .unwrap();
            assert!(encoder.encode(&control).is_ok());
            if level == UnsatEvidenceLevel::Lemma {
                assert_eq!(encoder.solver.proof_clause_count(), 0);
            } else {
                assert!(encoder.solver.proof_clause_count() > 0);
            }
            let assumptions = encoder.assumption_lits();
            assert_eq!(
                encoder.solver.solve(&assumptions, &mut || false),
                SolveResult::Unsat
            );
            assert!(encoder
                .solver
                .certificate
                .transient_sites()
                .contains(&crate::certify::TransientSite::LearnedClause));
            if level == UnsatEvidenceLevel::Lemma {
                assert_eq!(encoder.solver.proof_clause_count(), 0);
            } else {
                assert!(encoder.solver.proof_clause_count() > 0);
            }
        }
        check::<sat::certificate::NoLrat>(UnsatEvidenceLevel::Lemma);
        check::<sat::certificate::ProofIds>(UnsatEvidenceLevel::Full);
    }

    fn admit_input<T: crate::engine::theory::Theory>(
        solver: &mut Solver<T, CheckingCertificate<'_, sat::certificate::ProofIds>>,
        occurrence: InputOccurrence,
        clause: &[Lit],
    ) {
        let step = solver
            .certificate
            .builder
            .step(CertificateRule::SatRootLowering {
                occurrence,
                clauses: vec![sat_clause(clause)].into_boxed_slice(),
            });
        assert!(solver
            .certificate
            .submit_clauses(step, ClauseSource::OriginalAssertion)
            .is_some());
        assert!(solver.certificate.before_clause(
            clause,
            ClauseSource::OriginalAssertion,
            ArtifactId::LOCAL,
        ));
        solver.add_clause(clause);
    }

    fn replay_live_unit(
        certificate: &mut CheckingCertificate<'_, sat::certificate::ProofIds>,
        lit: Lit,
    ) {
        let clause = sat_clause(&[lit]);
        let handle = certificate
            .accepted_clause(&clause)
            .expect("live input unit");
        certificate
            .check_transient(crate::certify::TransientEvidence {
                site: crate::certify::TransientSite::RootExplanation,
                clause,
                payload: crate::certify::TransientPayload::Rup {
                    hints: vec![handle].into_boxed_slice(),
                },
            })
            .unwrap();
    }

    fn replay_live_unit_with_repeated_literal(
        certificate: &mut CheckingCertificate<'_, sat::certificate::ProofIds>,
        lit: Lit,
    ) {
        let handle = certificate
            .accepted_clause(&sat_clause(&[lit]))
            .expect("live input unit");
        certificate
            .check_transient(crate::certify::TransientEvidence {
                site: crate::certify::TransientSite::RootExplanation,
                clause: sat_clause(&[lit, lit]),
                payload: crate::certify::TransientPayload::Rup {
                    hints: vec![handle].into_boxed_slice(),
                },
            })
            .unwrap();
    }

    fn check_duplicate_input_units(root: bool) {
        let _recording = enable_history_recording();
        let mut session = crate::session::Session::new();
        let mut terms = Vec::new();
        for name in ["a", "b", "c"] {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
        }
        let [a, b, c] = [Var(0).pos(), Var(1).pos(), Var(2).pos()];
        let clauses = if root {
            vec![vec![!a, !c, b], vec![a], vec![a], vec![c]]
        } else {
            vec![vec![a], vec![a], vec![!a, b], vec![!b]]
        };
        let mut occurrences = Vec::new();
        for clause in &clauses {
            let arguments = clause
                .iter()
                .map(|lit| {
                    let term = terms[lit.var().index()];
                    if lit.is_negated() {
                        session.construct(Operator::Not, &[term]).unwrap()
                    } else {
                        term
                    }
                })
                .collect::<Vec<_>>();
            let term = if arguments.len() == 1 {
                arguments[0]
            } else {
                session.construct(Operator::Or, &arguments).unwrap()
            };
            occurrences.push(session.assert(term, None).unwrap());
        }
        let snapshot = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
            &snapshot,
            UnsatEvidenceLevel::Full,
        );
        for (&lit, &term) in [a, b, c].iter().zip(&terms).take(if root { 3 } else { 2 }) {
            assert!(certificate.atom(TermRef::Original(term), lit));
        }
        for clause in &clauses {
            for &lit in clause {
                if lit.is_negated() {
                    let term = session
                        .construct(Operator::Not, &[terms[lit.var().index()]])
                        .unwrap();
                    assert!(certificate.alias(TermRef::Original(term), lit));
                }
            }
        }
        let mut solver = Solver::new_with_certificate(crate::engine::theory::NoTheory, certificate);
        for _ in &terms {
            solver.new_var();
        }
        for (&occurrence, clause) in occurrences.iter().zip(&clauses) {
            admit_input(&mut solver, InputOccurrence::Assertion(occurrence), clause);
        }
        assert_eq!(
            solver.solve(&[], &mut || false),
            if root {
                SolveResult::Sat
            } else {
                SolveResult::Unsat
            },
            "{:?}",
            solver.certificate.failure
        );
        replay_live_unit(&mut solver.certificate, a);
        replay_live_unit_with_repeated_literal(&mut solver.certificate, a);
        assert!(solver.certificate.transient_sites().contains(&if root {
            crate::certify::TransientSite::RootExplanation
        } else {
            crate::certify::TransientSite::LearnedClause
        }));
    }

    #[test]
    fn duplicate_input_units_preserve_learned_hint_chain() {
        check_duplicate_input_units(false);
    }

    #[test]
    fn duplicate_input_units_preserve_root_hint_chain() {
        check_duplicate_input_units(true);
    }

    #[test]
    fn duplicate_equality_units_preserve_theory_conflict_hint_chain() {
        let _recording = enable_history_recording();
        use crate::engine::euf::{Euf, FuncId};
        let mut session = crate::session::Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut euf = Euf::new();
        let mut terms = Vec::new();
        let mut nodes = Vec::new();
        for (index, name) in ["a", "b", "c"].into_iter().enumerate() {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
            nodes.push(euf.app(FuncId(index as u32), &[]));
        }
        let mut equalities = Vec::new();
        for (index, (a, b)) in [(0, 1), (1, 2), (0, 2)].into_iter().enumerate() {
            equalities.push(
                session
                    .construct(Operator::Equal, &[terms[a], terms[b]])
                    .unwrap(),
            );
            euf.register_eq(Var(index as u32), nodes[a], nodes[b]);
        }
        let not_ac = session.construct(Operator::Not, &[equalities[2]]).unwrap();
        let occurrences = [equalities[0], equalities[0], equalities[1], not_ac]
            .map(|term| session.assert(term, None).unwrap());
        let snapshot = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
            &snapshot,
            UnsatEvidenceLevel::Full,
        );
        for (index, &term) in equalities.iter().enumerate() {
            let lit = Var(index as u32).pos();
            assert!(certificate.atom(TermRef::Original(term), lit));
            let (a, b) = [(0, 1), (1, 2), (0, 2)][index];
            assert!(certificate.remember_equality(
                TermRef::Original(terms[a]),
                TermRef::Original(terms[b]),
                lit
            ));
        }
        assert!(certificate.alias(TermRef::Original(not_ac), Var(2).neg()));
        for (&node, &term) in nodes.iter().zip(&terms) {
            euf.bind_certificate_node(
                node,
                crate::certify::QfUfNode::Term(TermRef::Original(term)),
            );
        }
        let mut solver = Solver::new_with_certificate(euf, certificate);
        for _ in &equalities {
            let var = solver.new_var();
            solver.set_theory_var(var);
        }
        for (&occurrence, lit) in
            occurrences
                .iter()
                .zip([Var(0).pos(), Var(0).pos(), Var(1).pos(), Var(2).neg()])
        {
            admit_input(&mut solver, InputOccurrence::Assertion(occurrence), &[lit]);
        }
        assert_eq!(
            solver.solve(&[], &mut || false),
            SolveResult::Unsat,
            "{:?}",
            solver.certificate.failure
        );
        replay_live_unit(&mut solver.certificate, Var(0).pos());
        // The root conflict is checked once, at its producer.
        assert!(solver
            .certificate
            .transient_sites()
            .contains(&crate::certify::TransientSite::RequestConflict));
        assert!(!solver
            .certificate
            .transient_sites()
            .contains(&crate::certify::TransientSite::TheoryConflict));
    }

    #[test]
    fn duplicate_units_preserve_cached_explanation_hint_chain() {
        let _recording = enable_history_recording();
        let script = r#"(set-logic QF_UF)
(declare-sort utt$2 0)
(declare-sort utt$4 0)
(declare-fun y$1186 () Bool)
(declare-fun y$14 () Bool)
(declare-fun y$147 () Bool)
(declare-fun y$154 () Bool)
(declare-fun y$16 () Bool)
(declare-fun y$160 () Bool)
(declare-fun y$165 () Bool)
(declare-fun y$170 () Bool)
(declare-fun y$212 () Bool)
(declare-fun y$25 () Bool)
(declare-fun y$3444 () Bool)
(declare-fun y$3445 () Bool)
(declare-fun y$b_6_ () utt$2)
(declare-fun y$b_7_ () utt$2)
(declare-fun y$move$next_rhs_op () utt$4)
(declare-fun y$n0s2 () utt$2)
(declare-fun y$n0s4 () utt$4)
(declare-fun y$s$0_op () utt$4)
(declare-fun y$s$127_op () Bool)
(declare-fun y$s$155_op () utt$2)
(declare-fun y$s$156_op () utt$2)
(declare-fun y$s$1577_op () utt$2)
(declare-fun y$s$157_op () utt$2)
(declare-fun y$s$158_op () utt$2)
(declare-fun y$s$163_op () utt$2)
(declare-fun y$s$164_op () utt$2)
(assert (= y$s$164_op (ite y$170 y$b_7_ y$b_6_)))
(assert (= y$s$158_op (ite y$165 y$s$164_op y$s$163_op)))
(assert (= y$s$155_op (ite y$160 y$s$158_op y$s$157_op)))
(assert (= y$s$1577_op (ite y$154 y$s$156_op y$s$155_op)))
(assert (= y$s$1577_op (ite y$154 y$s$156_op y$s$155_op)))
(assert (= y$212 (= y$n0s2 y$s$1577_op)))
(assert (= y$s$127_op (and y$147 y$212)))
(assert (= y$s$0_op (ite y$s$127_op y$move$next_rhs_op y$n0s4)))
(assert (= y$3444 (not y$3445)))
(assert y$3445)
(assert (= y$14 (= y$n0s2 y$b_6_)))
(assert (= y$16 (= y$n0s2 y$b_7_)))
(assert (= y$25 (and y$14 y$16)))
(assert (= y$25 (not y$1186)))
(check-sat)
"#;
        let (_session, snapshot, control) = prepared_script(script);
        let mut stats = EngineStats::default();
        let (answer, mut certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut stats,
            CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                &snapshot,
                UnsatEvidenceLevel::Full,
            ),
        );
        assert!(
            matches!(answer, EngineAnswer::Sat(_)),
            "{:?}",
            certificate.failure
        );
        let mut units: Vec<_> = certificate
            .accepted_clause_keys
            .values()
            .filter(|clause| clause.len() == 1)
            .map(|clause| clause[0])
            .collect();
        units.sort_unstable();
        units.dedup();
        for lit in units {
            replay_live_unit(&mut certificate, lit);
        }
        assert!(certificate
            .transient_sites()
            .contains(&crate::certify::TransientSite::CachedExplanation));
    }

    #[test]
    fn all_terminal_conflicts_are_checked_before_unsat() {
        for script in [
            "(set-logic QF_UF)(assert false)(check-sat)",
            "(set-logic QF_UF)(declare-const a Bool)(assert a)(assert (not a))(check-sat)",
            "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)
                (assert (or a b))(assert (not a))(assert (not b))(check-sat)",
            "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)
                (assert (or a b c))(assert (not a))(assert (not b))(assert (not c))(check-sat)",
            "(set-logic QF_UF)(declare-const a Bool)(assert a)(check-sat-assuming ((not a)))",
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)
                (declare-const c U)(assert (= a b))(assert (= b c))(assert (distinct a c))(check-sat)",
            BINARY,
        ] { run(script); }
    }

    #[test]
    fn full_trace_faults_reject_before_learning_or_unsat() {
        for fault in [
            CertificateFault::RupMissingHint,
            CertificateFault::RupStaleHint,
            CertificateFault::RupWrongClause,
        ] {
            let (_session, snapshot, control) = prepared_script(BINARY);
            let mut stats = EngineStats::default();
            let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                &snapshot,
                UnsatEvidenceLevel::Full,
            );
            certificate.fault = fault;
            let (answer, certificate) =
                solve_with_certificate(&snapshot, &control, &mut stats, certificate);
            assert!(
                !matches!(answer, EngineAnswer::Unsat(_) | EngineAnswer::Sat(_)),
                "{fault:?}"
            );
            assert!(
                matches!(certificate.failure, Some(CertificateOutcome::Rejected(_))),
                "{fault:?}: {:?}",
                certificate.failure
            );
            assert_eq!(stats.sat.learned_clauses, 0, "{fault:?}");
            assert_eq!(certificate.counts.final_conflicts, 0, "{fault:?}");
            assert_eq!(certificate.checker.certified_level(), None);
        }
    }

    #[test]
    fn full_minimized_random_clauses_match_bruteforce() {
        let mut minimized = 0;
        for seed in 0..200u64 {
            let mut state = seed + 1;
            let mut random = || {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                (state >> 32) as u32
            };
            let mut clauses = Vec::new();
            let mut script = String::from("(set-logic QF_UF)");
            for v in 0..7 {
                script.push_str(&format!("(declare-const x{v} Bool)"));
            }
            for _ in 0..30 {
                let mut clause = Vec::new();
                while clause.len() < 3 {
                    let v = random() % 7;
                    let positive = random() & 1 == 0;
                    if !clause.iter().any(|&(other, _)| other == v) {
                        clause.push((v, positive));
                    }
                }
                script.push_str("(assert (or");
                for &(v, positive) in &clause {
                    script.push_str(&if positive {
                        format!(" x{v}")
                    } else {
                        format!(" (not x{v})")
                    });
                }
                script.push_str("))");
                clauses.push(clause);
            }
            script.push_str("(check-sat)");
            let expected_sat = (0..128u32).any(|assignment| {
                clauses.iter().all(|clause| {
                    clause
                        .iter()
                        .any(|&(v, positive)| (assignment & (1 << v) != 0) == positive)
                })
            });
            let (_session, snapshot, control) = prepared_script(&script);
            let mut stats = EngineStats::default();
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut stats,
                CheckingCertificate::<sat::certificate::ProofIds>::with_level(
                    &snapshot,
                    UnsatEvidenceLevel::Full,
                ),
            );
            assert!(
                matches!(answer, EngineAnswer::Sat(_) | EngineAnswer::Unsat(_)),
                "seed={seed}; {:?}",
                certificate.failure
            );
            assert_eq!(
                matches!(answer, EngineAnswer::Sat(_)),
                expected_sat,
                "seed={seed}"
            );
            minimized += stats.sat.minimized_literals;
        }
        assert!(minimized > 0, "recursive minimization must run");
    }

    #[test]
    fn first_uip_minimization_binary_long_and_theory_reasons_replay() {
        let (stats, _) = run(BINARY);
        assert!(stats.sat.learned_clauses > 0);
        for width in 3..=6 {
            let mut script = String::from("(set-logic QF_UF)");
            for v in 0..width {
                script.push_str(&format!("(declare-const x{v} Bool)"));
            }
            for mask in 0..(1 << width) {
                script.push_str("(assert (or");
                for v in 0..width {
                    script.push_str(&if mask & (1 << v) == 0 {
                        format!(" x{v}")
                    } else {
                        format!(" (not x{v})")
                    });
                }
                script.push_str("))");
            }
            script.push_str("(check-sat)");
            let (stats, _) = run(&script);
            assert!(stats.sat.learned_clauses > 0);
        }
        run(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)
            (declare-const c U)(declare-const d U)(declare-fun f (U) U)
            (assert (or (and (= a b) (= b c)) (and (= a d) (= d c))))
            (assert (distinct (f a) (f c)))(check-sat)",
        );
    }
}

#[cfg(not(any(test, feature = "certify", feature = "proofs")))]
impl<S: LemmaStorage> sat::certificate::ProofPolicy for CheckingCertificate<'_, S> {
    type ProofClauses = sat::certificate::NoLrat;
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
impl<P: sat::certificate::ProofPolicy, S: LemmaStorage> sat::certificate::ProofPolicy
    for CheckingCertificate<'_, P, S>
{
    type ProofClauses = P::ProofClauses;
}

/// Test-only history recording switch: the count of live opt-ins on this thread,
/// sampled when a certificate is built. Off by default, so a certificate records
/// nothing unless a test on its own thread arms the switch before its first submission.
#[cfg(test)]
mod history_recording {
    use std::cell::Cell;
    thread_local! {
        static OPT_IN: Cell<u32> = const { Cell::new(0) };
    }
    pub(super) fn enabled() -> bool {
        OPT_IN.with(|opt| opt.get() > 0)
    }
    thread_local! {
        static EVENTS: std::cell::RefCell<Vec<(crate::certify::TransientSite, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    pub(super) fn event(site: crate::certify::TransientSite, open: bool) {
        EVENTS.with(|events| events.borrow_mut().push((site, open)));
    }
    pub(super) fn take_events() -> Vec<(crate::certify::TransientSite, bool)> {
        EVENTS.with(|events| std::mem::take(&mut *events.borrow_mut()))
    }
    pub(super) fn arm() {
        OPT_IN.with(|opt| {
            if opt.get() == 0 {
                let _ = take_events();
            }
            opt.set(opt.get() + 1);
        });
    }
    pub(super) fn disarm() {
        OPT_IN.with(|opt| opt.set(opt.get() - 1));
    }
}

#[cfg(test)]
struct HistorySwitch {
    on: bool,
}

#[cfg(test)]
impl HistorySwitch {
    fn at_construction() -> Self {
        Self {
            on: history_recording::enabled(),
        }
    }
    fn is_on(&self) -> bool {
        self.on
    }
    fn set(&mut self, on: bool) {
        self.on = on;
    }
}
#[cfg(test)]
pub(crate) struct HistoryRecording {
    _held: (),
}

#[cfg(test)]
impl Drop for HistoryRecording {
    fn drop(&mut self) {
        history_recording::disarm();
    }
}

/// Arms the test-only history recording on this thread for every certificate built
/// here while the guard is held; dropping the guard returns the switch to off.
#[cfg(test)]
pub(crate) fn enable_history_recording() -> HistoryRecording {
    history_recording::arm();
    HistoryRecording { _held: () }
}

/// Reading accessors over the certificate's history buffers; they refuse to hand out
/// a buffer that was never recorded, so a test missing its opt-in fails at the read
/// instead of asserting on an empty buffer.
#[cfg(test)]
impl<'a, P: sat::certificate::ProofPolicy, S: LemmaStorage> CheckingCertificate<'a, P, S> {
    fn assert_history_recorded(&self) {
        assert!(
            self.record_history.is_on(),
            "history recording was never enabled for this certificate; call enable_history_recording() before the certificate's first submission"
        );
    }
    fn consumed(&self) -> &[(AcceptedClauseId, Vec<Lit>)] {
        self.assert_history_recorded();
        &self.consumed
    }
    fn sources(&self) -> &[ClauseSource] {
        self.assert_history_recorded();
        &self.sources
    }
    fn rewrite_ids(&self) -> &[RewriteRuleId] {
        self.assert_history_recorded();
        &self.rewrite_ids
    }
    fn aliases(&self) -> &[(TermRef, Lit)] {
        self.assert_history_recorded();
        &self.aliases
    }
    fn definition_trace(&self) -> &[(TermRef, DefinitionDirection, usize)] {
        self.assert_history_recorded();
        &self.definition_trace
    }
    fn transient_sites(&self) -> &[crate::certify::TransientSite] {
        self.assert_history_recorded();
        &self.transient_sites
    }
    fn transient_raw(&self) -> &[(crate::certify::TransientSite, Vec<SatLiteral>, bool)] {
        self.assert_history_recorded();
        &self.transient_raw
    }
    fn transient_theory_payloads(
        &self,
    ) -> &[(crate::certify::TransientSite, crate::certify::TheoryPayload)] {
        self.assert_history_recorded();
        &self.transient_theory_payloads
    }
}

/// The search of a check over its solver, its assumptions and its stop poll.
type Search<C> =
    fn(&mut Solver<TheoryHub<UfOnly>, C>, &[Lit], &mut dyn FnMut() -> bool) -> SolveResult;

// Test-only: no release path calls it, and a release build would still generate code for its trait
// implementations.
#[cfg(all(test, feature = "two-worker"))]
pub(crate) mod worker_check;

#[allow(
    dead_code,
    reason = "Private named-core extraction awaits its session consumer."
)]
#[path = "unsat_core.rs"]
pub(crate) mod unsat_core;

pub(crate) mod bv_terminal;

#[cfg(test)]
mod quantified_ground_tests;

/// Decides a query at the Full evidence level, every learned clause checked, and returns its
/// certificate checker: what an UNSAT answer is worth is what that checker certified.
#[cfg(any(test, feature = "certify"))]
pub(crate) fn solve_fully_checked<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    stats: &mut EngineStats,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    CertificateChecker<'a>,
) {
    let (answer, checker, _) = solve_fully_checked_with_support(snapshot, control, stats, false);
    (answer, checker)
}

/// Returns a nonauthoritative support proposal from the accepted terminal's premises when requested.
#[cfg(any(test, feature = "certify"))]
pub(crate) fn solve_fully_checked_with_support<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    stats: &mut EngineStats,
    support: bool,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    CertificateChecker<'a>,
    Option<Vec<crate::session::AssertionId>>,
) {
    let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        snapshot,
        UnsatEvidenceLevel::Full,
    );
    certificate.core_support = support.then(core_support::CoreSupport::default);
    #[cfg(test)]
    {
        certificate.record_history.set(false);
    }
    certificate.control = Some(control);
    let (answer, mut certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    let support = certificate
        .terminal
        .and_then(|terminal| certificate.core_support.as_ref()?.terminal(terminal));
    let idle = CertificateChecker::new_lemma(snapshot, certificate.builder.binding().clone())
        .expect("certificate binding matches its captured query");
    (
        answer,
        std::mem::replace(&mut certificate.checker, idle),
        support,
    )
}

/// Decides a query at the Lemma evidence level, learned clauses trusted, and returns its
/// certificate checker.
#[cfg(test)]
pub(crate) fn solve_lemma_checked<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    stats: &mut EngineStats,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    CertificateChecker<'a>,
) {
    let mut certificate = CheckingCertificate::new(snapshot);
    certificate.record_history.set(false);
    certificate.control = Some(control);
    let (answer, mut certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    let idle = CertificateChecker::new_lemma(snapshot, certificate.builder.binding().clone())
        .expect("certificate binding matches its captured query");
    (answer, std::mem::replace(&mut certificate.checker, idle))
}
