use std::collections::hash_map::RandomState;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::BuildHasher;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, RwLock};
use std::time::{Duration, Instant};

use crate::certify::qf_uf::{check_qf_uf, CandidateError, Certification, CertifierFailure};
use crate::check_control::{CheckControl, ProducerFailure, StopReason};
#[cfg(feature = "proofs")]
use crate::conflict::{ConflictError, FinalAssumptionConflict};
use crate::definition::{
    is_core_name, Definition, DefinitionId, FunctionSymbol, PreparedDefinition, TemplateOperator,
};
use crate::elaboration::{ElaboratedTerm, LowerScratch};
#[cfg(feature = "proofs")]
use crate::encoding::{Encoding, EncodingError};
#[cfg(feature = "proofs")]
use crate::encoding_check::{check_controlled, CheckError as EncodingCheckError};
use crate::engine;
use crate::engine::array::ArrayRoles;
use crate::engine::artifact::{ArtifactError, CheckedArtifactLedger};
use crate::engine::encode::bv_terminal::Elimination;
use crate::engine::encode::{EngineAnswer, EngineStats};
use crate::engine::euf::EufStats;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{
    IrArena, IrError, IrSyntaxId, StringSyntaxBatch, StringSyntaxCommit, StringSyntaxSnapshot,
};
use crate::engine::sat::SolverStats;
use crate::model::{complete_term_values, BuiltModel, FiniteModel, ModelError, ModelValue};
#[cfg(feature = "proofs")]
use crate::model_eval::validate_original_roots_controlled;
use crate::model_eval::{evaluate_current_term, evaluate_value_operator, ModelEvalError};
#[cfg(feature = "proofs")]
use crate::proof_root::OwnedTerminal;
use crate::query::quantified::{OriginalCaptureError, SyntaxTranslator};
use crate::query::{
    Assumption, CaptureInputs, CheckLimits, LiveSignature, Logic, ProofMode, QuantifiedAssertions,
    QuerySnapshot, SessionConfig, SnapshotTerm,
};
use crate::reader::{SExpr, SExprKind, TokenKind};
#[cfg(feature = "proofs")]
use crate::search::{RootRefutation, Search, SearchLimits, SearchOutcome, TheorySearchError};
use crate::term::{
    Arity, Context, Declaration, DeclarationView, IdentityKind, InternTable, Operator,
    QuantifiedOperator, Sort, StorageStats, Term, TermError, TermView, Vacancy,
};

/// A capture failure of quantified originals as the term error a session
/// reports: a spent identity, or a binder it could not resolve.
fn capture_error(error: OriginalCaptureError) -> TermError {
    match error {
        OriginalCaptureError::CapacityExhausted => {
            TermError::IdentityExhausted(IdentityKind::Binder)
        }
        _ => TermError::UnknownHandle(IdentityKind::Binder),
    }
}

fn finalizer_failure<E>(
    failure: ProducerFailure<E>,
    f: impl FnOnce(E) -> FinalizeError,
) -> ProducerFailure<FinalizeError> {
    match failure {
        ProducerFailure::Invalid(error) => ProducerFailure::Invalid(f(error)),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

/// Why an admitted check has no definitive answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnknownReason {
    Stopped(StopReason),
    IncompleteReasoning,
    Array(ArrayUnknownReason),
    /// A rejected answer certificate or original BV model signals a solver soundness defect.
    CertificateRejected,
    /// An internal defect found while finishing this check, such as a lifted model that makes an original assertion
    /// false; the session latches as for any internal fault.
    InternalFault(CheckPhase),
}

/// Status of one current admitted check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckStatus {
    Sat,
    Unsat,
    Unknown(UnknownReason),
}

/// A rejected check, distinct from a logical unknown result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckError {
    Input(SessionError),
    Internal(CheckPhase),
    Unusable(CheckPhase),
    OriginalProofUnavailable,
}

/// The phase in which an internal check artifact was rejected.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckPhase {
    Encoding,
    EncodingCheck,
    Search,
    Model,
    OriginalEvaluation,
    Terminal,
    Capture,
}

/// An opaque reference to one current, validated total model.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModelHandle {
    owner: u64,
    generation: u64,
    mutation_epoch: u64,
}

/// One value in a validated model.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Value(ValueData);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum ValueData {
    Scalar(ModelValue),
    Array(array_model::ArrayValueRef),
}

impl Value {
    /// Returns the value's sort.
    pub fn sort(self) -> Sort {
        match self.0 {
            ValueData::Scalar(value) => value.sort(),
            ValueData::Array(value) => value.sort,
        }
    }

    /// Returns a Boolean value, if the sort is Boolean.
    pub fn as_bool(self) -> Option<bool> {
        match self.0 {
            ValueData::Scalar(value) => value.as_bool(),
            ValueData::Array(value) => value.boolean,
        }
    }
}

/// A rejected model access.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelAccessError {
    ForeignModel,
    StaleModel,
    Input(SessionError),
    InvalidValueTerm,
    UnknownAbstractValue,
    ArrayModelUnavailable,
    WrongValueSort,
    Internal,
}

#[derive(Debug)]
#[allow(
    dead_code,
    reason = "Finalization retains producer diagnostics beyond the public failure phase."
)]
pub(crate) enum FinalizeError {
    Unusable(CheckPhase),
    Session(SessionError),
    Artifact(ArtifactError),
    #[cfg(feature = "proofs")]
    Encoding(EncodingError),
    #[cfg(feature = "proofs")]
    EncodingCheck(EncodingCheckError),
    #[cfg(feature = "proofs")]
    Search(TheorySearchError),
    Model(ModelError),
    BitVector(Box<engine::bv_compose::ComposeError>),
    FunctionBitVector(Box<engine::uf_bv::Error>),
    Certification(CandidateError),
    OriginalEvaluation(ModelEvalError),
    #[cfg(feature = "proofs")]
    Terminal(ConflictError),
    #[cfg(feature = "proofs")]
    WrongCapture,
    #[cfg(feature = "proofs")]
    OriginalProofUnavailable,
}

impl From<FinalizeError> for CheckError {
    fn from(error: FinalizeError) -> Self {
        Self::from(&error)
    }
}

impl From<&FinalizeError> for CheckError {
    fn from(error: &FinalizeError) -> Self {
        match error {
            FinalizeError::Unusable(phase) => Self::Unusable(*phase),
            FinalizeError::Session(error) => Self::Input(error.clone()),
            FinalizeError::Artifact(error) if error.is_reconstruction() => {
                Self::Internal(CheckPhase::Model)
            }
            FinalizeError::Artifact(_) => Self::Internal(CheckPhase::EncodingCheck),
            #[cfg(feature = "proofs")]
            FinalizeError::Encoding(_) => Self::Internal(CheckPhase::Encoding),
            #[cfg(feature = "proofs")]
            FinalizeError::EncodingCheck(_) => Self::Internal(CheckPhase::EncodingCheck),
            #[cfg(feature = "proofs")]
            FinalizeError::Search(_) => Self::Internal(CheckPhase::Search),
            FinalizeError::Model(_)
            | FinalizeError::BitVector(_)
            | FinalizeError::FunctionBitVector(_) => Self::Internal(CheckPhase::Model),
            FinalizeError::Certification(error) => Self::Internal(match error {
                CandidateError::WrongCapture
                | CandidateError::MissingTermValue(_)
                | CandidateError::DuplicateTermValue(_)
                | CandidateError::ExtraTermValue(_)
                | CandidateError::InconsistentTermValue(_)
                | CandidateError::FalseAssertion(_)
                | CandidateError::FalseAssumption(_) => CheckPhase::OriginalEvaluation,
                _ => CheckPhase::Model,
            }),
            FinalizeError::OriginalEvaluation(_) => Self::Internal(CheckPhase::OriginalEvaluation),
            #[cfg(feature = "proofs")]
            FinalizeError::Terminal(_) => Self::Internal(CheckPhase::Terminal),
            #[cfg(feature = "proofs")]
            FinalizeError::WrongCapture => Self::Internal(CheckPhase::Capture),
            #[cfg(feature = "proofs")]
            FinalizeError::OriginalProofUnavailable => Self::OriginalProofUnavailable,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ResultTag {
    owner: u64,
    generation: u64,
    mutation_epoch: u64,
    produce_unsat_cores: bool,
    has_assumptions: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NamedCoreCheck(ResultTag);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NamedCoreAccessError {
    Disabled,
    NoCurrentCheck,
    NotUnsat,
    AssumptionsPresent,
    StaleCheck,
    UnsupportedArrayLogic,
}

enum ResultKind {
    Sat(Box<BuiltModel>),
    #[cfg(feature = "certify")]
    QuantifiedSat(Box<[BuiltModel; 1]>),
    ArraySat(Box<array_model::ArrayReadbackModel>),
    BitVectorUnsat(Box<bit_vector_solve::CheckedUnsat>),
    #[cfg(feature = "proofs")]
    RootUnsat(Box<RootRefutation>),
    #[cfg(feature = "proofs")]
    ConditionalUnsat(Box<FinalAssumptionConflict>),
    /// UNSAT from the default engine without a retained terminal (ruling O1).
    #[allow(
        dead_code,
        reason = "Committed UNSAT retains its checked ledger for the result lifetime."
    )]
    TrustedUnsat(Box<CheckedArtifactLedger>),
    #[allow(
        dead_code,
        reason = "Committed UNSAT retains its accepted evidence and ledger."
    )]
    CertifiedUnsat(
        Box<CheckedArtifactLedger>,
        crate::certify::UnsatEvidenceLevel,
    ),
    #[cfg(not(feature = "certify"))]
    StackUnsat,
    /// UNSAT of a quantified query: the quantified checker's refutation.
    #[cfg(any(test, feature = "certify"))]
    #[allow(
        dead_code,
        reason = "Committed UNSAT retains the refutation the checker accepted."
    )]
    QuantifiedUnsat(
        Box<(
            crate::certify::quantified::QuantifiedRefutation,
            Option<Vec<AssertionId>>,
        )>,
    ),
    Unknown(UnknownReason),
}

impl ResultKind {
    fn model(&self) -> Option<&FiniteModel> {
        match self {
            Self::Sat(model) => Some(model.get()),
            #[cfg(feature = "certify")]
            Self::QuantifiedSat(models) => Some(models[0].get()),
            _ => None,
        }
    }

    fn status(&self) -> CheckStatus {
        match self {
            Self::Sat(_) | Self::ArraySat(_) => CheckStatus::Sat,
            #[cfg(feature = "certify")]
            Self::QuantifiedSat(_) => CheckStatus::Sat,
            Self::BitVectorUnsat(checked) => {
                debug_assert_eq!(
                    checked.evidence_level(),
                    crate::certify::UnsatEvidenceLevel::Lemma
                );
                CheckStatus::Unsat
            }
            #[cfg(feature = "proofs")]
            Self::RootUnsat(_) | Self::ConditionalUnsat(_) => CheckStatus::Unsat,
            Self::TrustedUnsat(_) => CheckStatus::Unsat,
            #[cfg(not(feature = "certify"))]
            Self::StackUnsat => CheckStatus::Unsat,
            Self::CertifiedUnsat(_, _) => CheckStatus::Unsat,
            #[cfg(any(test, feature = "certify"))]
            Self::QuantifiedUnsat(_) => CheckStatus::Unsat,
            Self::Unknown(reason) => CheckStatus::Unknown(*reason),
        }
    }
}

struct CommittedResult {
    tag: ResultTag,
    kind: ResultKind,
    stats: CheckStats,
}

struct ProposedResult {
    kind: ResultKind,
    #[cfg(feature = "proofs")]
    search: Option<Box<Search>>,
}

impl ProposedResult {
    fn new(kind: ResultKind) -> Self {
        Self {
            kind,
            #[cfg(feature = "proofs")]
            search: None,
        }
    }
}

#[derive(Clone, Copy)]
enum BackendHealth {
    Ready,
    Rebuild,
    Unusable(CheckPhase),
}

#[allow(
    clippy::large_enum_variant,
    reason = "Keeping the owned proposal inline avoids allocating on every proof check."
)]
enum FinalDecision {
    Proposed(ProposedResult),
    CertificateRejected,
}

impl FinalDecision {
    fn veto_certificate(self) -> Self {
        Self::CertificateRejected
    }
}

/// An assertion identity owned by one session.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AssertionId {
    session: u64,
    index: u64,
}

impl AssertionId {
    pub(crate) fn owner(self) -> u64 {
        self.session
    }

    pub(crate) fn index(self) -> u64 {
        self.index
    }
}

/// An original assertion and its optional caller-supplied name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Assertion {
    pub id: AssertionId,
    pub term: Term,
    pub original_name: Option<String>,
    pub(crate) source: Option<Arc<ElaboratedTerm>>,
}

impl Assertion {
    /// Returns the submitted textual lowering record, when supplied.
    pub fn source(&self) -> Option<&ElaboratedTerm> {
        self.source.as_deref()
    }
}

/// One native or reader-elaborated temporary assumption.
#[derive(Clone, Copy, Debug)]
pub enum QueryAssumption<'a> {
    Native(Term),
    Textual(&'a ElaboratedTerm),
}

#[derive(Debug)]
struct CheckAdmission {
    owner: u64,
    generation: u64,
    mutation_epoch: u64,
    produce_unsat_cores: bool,
    has_assumptions: bool,
}

impl CheckAdmission {
    fn result_tag(&self) -> ResultTag {
        ResultTag {
            owner: self.owner,
            generation: self.generation,
            mutation_epoch: self.mutation_epoch,
            produce_unsat_cores: self.produce_unsat_cores,
            has_assumptions: self.has_assumptions,
        }
    }
}

#[derive(Debug)]
enum PreparedCheckState {
    Ready(Box<ReadyCheck>),
    Stopped(StopReason),
    Incomplete,
}

#[derive(Debug)]
struct ReadyCheck {
    snapshot: QuerySnapshot,
    control: CheckControl,
}

/// One admitted check with its exact capture, refusal, or pre-capture stop.
#[derive(Debug)]
pub struct PreparedCheck {
    admission: CheckAdmission,
    state: PreparedCheckState,
    prepare_time: Duration,
}

struct ValidatedQueryInputs {
    generation: u64,
    assumptions: Vec<Assumption>,
    assumption_sources: Vec<Option<ElaboratedTerm>>,
    unsupported_assumptions: bool,
    limits: CheckLimits,
}

impl PreparedCheck {
    /// Returns the exact captured query when preparation completed.
    pub fn snapshot(&self) -> Option<&QuerySnapshot> {
        match &self.state {
            PreparedCheckState::Ready(ready) => Some(&ready.snapshot),
            PreparedCheckState::Stopped(_) | PreparedCheckState::Incomplete => None,
        }
    }

    /// Returns the reason capture stopped before a query existed.
    pub fn stop_reason(&self) -> Option<StopReason> {
        match self.state {
            PreparedCheckState::Ready(_) | PreparedCheckState::Incomplete => None,
            PreparedCheckState::Stopped(reason) => Some(reason),
        }
    }

    #[cfg(test)]
    pub(crate) fn control(&self) -> Option<&CheckControl> {
        match &self.state {
            PreparedCheckState::Ready(ready) => Some(&ready.control),
            PreparedCheckState::Stopped(_) | PreparedCheckState::Incomplete => None,
        }
    }

    pub(crate) fn into_ready(self) -> Result<(QuerySnapshot, CheckControl), StopReason> {
        match self.state {
            PreparedCheckState::Ready(ready) => {
                let ReadyCheck { snapshot, control } = *ready;
                Ok((snapshot, control))
            }
            PreparedCheckState::Stopped(reason) => Err(reason),
            PreparedCheckState::Incomplete => unreachable!("an incomplete check has no capture"),
        }
    }
}

/// A rejected session operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SessionError {
    Term(TermError),
    DuplicateSort(String),
    DuplicateDeclaration(String),
    RetiredDefinition,
    UnknownDefinition,
    DefinitionIdentityExhausted,
    StaleDefinitionPreparation,
    UnknownSort(String),
    UnknownDeclaration(String),
    RetiredSort,
    RetiredDeclaration,
    NonBooleanAssertion { actual: Sort },
    ScopeUnderflow { requested: usize, available: usize },
    ScopeOverflow,
    AssertionIdentityExhausted,
    UnsupportedGlobalDeclarations,
    ProofsUnavailable,
    UnsupportedProofLogic(Logic),
    ArrayReductionUnavailable,
    ArrayLogicRequired,
    NotArraySort(Sort),
    UnsupportedArrayUnsatCores,
    InvalidAssumption(Term),
    InternalCapture(Box<TermError>),
    InvalidElaboratedTerm,
    InvalidTextualAssumption,
    ForeignQuery,
    StaleQuery,
    QueryGenerationExhausted,
    QuantifierOutsideLogic(Logic),
    OpenAssertion,
    UnsupportedModelQuery,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum InternalStringSyntaxError {
    ForeignContext,
    StaleContext,
    Term(TermError),
    Ir(IrError),
}

impl From<TermError> for SessionError {
    fn from(error: TermError) -> Self {
        Self::Term(error)
    }
}

/// Diagnostic visibility and retained-storage counts; retired terms remain allocated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SessionStats {
    pub scopes: usize,
    pub active_sorts: usize,
    pub active_declarations: usize,
    pub active_definitions: usize,
    pub active_assertions: usize,
    pub visible_terms: usize,
    pub retired_sorts: usize,
    pub retired_declarations: usize,
    pub retired_definitions: u64,
    pub retired_assertions: u64,
    pub retired_terms: usize,
    pub storage: StorageStats,
}

/// Phase times and counters of one check, displayed as the SMT-LIB `get-info :all-statistics`
/// response; engine entries exist only when the default engine decided the check.
#[derive(Clone, Debug, Default)]
pub struct CheckStats {
    prepare_time: Duration,
    validate_time: Duration,
    total_time: Duration,
    engine: Option<EngineStats>,
    bit_vector: Option<Box<engine::bv_compose::Metrics>>,
}

/// Decimal seconds, truncated to the microsecond.
struct Seconds(Duration);

impl fmt::Display for Seconds {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "{}.{:06}",
            self.0.as_secs(),
            self.0.subsec_micros()
        )
    }
}

impl fmt::Display for CheckStats {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "(:time {} :prepare-time {}",
            Seconds(self.total_time),
            Seconds(self.prepare_time)
        )?;
        if let Some(metrics) = &self.bit_vector {
            #[allow(clippy::disallowed_methods, reason = "R B385")]
            for (key, nanos) in [
                ("bv-compile-time", metrics.compile_ns),
                ("bv-root-check-time", metrics.root_check_ns),
                ("bv-gate-check-time", metrics.gate_check_ns),
                ("bv-operation-check-time", metrics.compare_ns),
                ("bv-certificate-time", metrics.certificate_ns),
                ("bv-search-time", metrics.search_ns),
                ("bv-model-time", metrics.model_ns),
                ("bv-original-check-time", self.validate_time.as_nanos()),
            ] {
                write!(
                    formatter,
                    " :{key} {}",
                    Seconds(Duration::from_nanos(
                        u64::try_from(nanos).unwrap_or(u64::MAX)
                    ))
                )?;
            }
        }
        let Some(engine) = &self.engine else {
            return formatter.write_str(")");
        };
        // Exhaustive patterns: a new counter does not compile until it is displayed.
        let EngineStats {
            dag_time,
            encode_time,
            symmetry_time,
            eq_learn_time,
            search_time,
            model_time,
            dag_nodes,
            vars,
            clauses,
            symmetry_clauses,
            learned_equalities,
            sat,
            euf,
        } = engine;
        let SolverStats {
            decisions,
            propagations,
            conflicts,
            restarts,
            learned_clauses,
            theory_propagations,
            theory_conflicts,
            theory_lemmas,
            reductions,
            mode_switches,
            rephases,
            explanations,
            minimized_literals,
        } = sat;
        let EufStats {
            merges,
            congruences,
            propagations: euf_propagations,
            conflicts: euf_conflicts,
            explanations: euf_explanations,
        } = euf;
        for (key, time) in [
            ("dag-time", dag_time),
            ("encode-time", encode_time),
            ("symmetry-time", symmetry_time),
            ("eq-learn-time", eq_learn_time),
            ("search-time", search_time),
            ("model-time", model_time),
            ("validate-time", &self.validate_time),
        ] {
            write!(formatter, " :{key} {}", Seconds(*time))?;
        }
        for (key, count) in [
            ("dag-nodes", dag_nodes),
            ("vars", vars),
            ("clauses", clauses),
            ("symmetry-clauses", symmetry_clauses),
            ("learned-equalities", learned_equalities),
            ("decisions", decisions),
            ("propagations", propagations),
            ("conflicts", conflicts),
            ("restarts", restarts),
            ("learned-clauses", learned_clauses),
            ("theory-propagations", theory_propagations),
            ("theory-conflicts", theory_conflicts),
            ("theory-lemmas", theory_lemmas),
            ("reductions", reductions),
            ("mode-switches", mode_switches),
            ("rephases", rephases),
            ("explanations", explanations),
            ("minimized-literals", minimized_literals),
            ("euf-merges", merges),
            ("euf-congruences", congruences),
            ("euf-propagations", euf_propagations),
            ("euf-conflicts", euf_conflicts),
            ("euf-explanations", euf_explanations),
        ] {
            write!(formatter, " :{key} {count}")?;
        }
        formatter.write_str(")")
    }
}

/// Live function names; each name's text is owned by its declaration or definition.
#[derive(Default)]
struct FunctionNames {
    table: InternTable,
    entries: Vec<FunctionSymbol>,
    /// Input text chooses the names, so their tags come from a keyed hash.
    hasher: RandomState,
    cache: NameCache,
}

/// A name of at most [`ShortName::MAX`] bytes as zero-padded little-endian words.
#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct ShortName {
    words: [u64; 2],
    /// The name's length plus one; zero marks no name.
    len: u32,
}

impl ShortName {
    const MAX: usize = 16;

    #[inline]
    fn new(name: &str) -> Option<Self> {
        let bytes = name.as_bytes();
        let len = bytes.len();
        let half = |part: &[u8]| u64::from(u32::from_le_bytes(part.try_into().expect("4 bytes")));
        let word = |part: &[u8]| u64::from_le_bytes(part.try_into().expect("8 bytes"));
        let words = match len {
            0 => [0, 0],
            1..=3 => [
                u64::from(bytes[0])
                    | u64::from(bytes[len / 2]) << (8 * (len / 2))
                    | u64::from(bytes[len - 1]) << (8 * (len - 1)),
                0,
            ],
            4..=8 => [
                half(&bytes[..4]) | half(&bytes[len - 4..]) << (8 * (len - 4)),
                0,
            ],
            9..=Self::MAX => [
                word(&bytes[..8]),
                word(&bytes[len - 8..]) >> (8 * (16 - len)),
            ],
            _ => return None,
        };
        Some(Self {
            words,
            len: len as u32 + 1,
        })
    }

    #[inline]
    fn slot(self, slots: usize) -> usize {
        let mixed = (self.words[0] ^ self.words[1].rotate_left(29) ^ u64::from(self.len))
            .wrapping_mul(0x9E37_79B9_7F4A_7C15);
        (mixed >> 32) as usize & (slots - 1)
    }
}

/// A bounded direct-mapped cache of short names' tags and declarations, indexed by an unkeyed
/// hash: a hit compares the whole name and a miss is exactly the keyed lookup, so names that
/// collide in the cache cost no more than uncached ones.
#[derive(Default)]
struct NameCache {
    slots: Vec<NameSlot>,
    /// Advances whenever a name leaves the table, which voids every cached declaration.
    version: u32,
}

#[derive(Clone, Copy, Default)]
struct NameSlot {
    name: ShortName,
    tag: u32,
    /// The cache version `declaration` was read in.
    version: u32,
    /// The bound declaration's index plus one, or zero when unread.
    declaration: u32,
}

impl NameCache {
    const MIN_SLOTS: usize = 1 << 8;
    const MAX_SLOTS: usize = 1 << 14;

    #[inline]
    fn get(&self, name: ShortName) -> Option<&NameSlot> {
        if self.slots.is_empty() {
            return None;
        }
        let slot = &self.slots[name.slot(self.slots.len())];
        (slot.name == name).then_some(slot)
    }

    /// Caches `name`'s tag and the declaration it names, if any, for a table of `names`
    /// entries.
    fn fill(&mut self, name: ShortName, tag: u32, declaration: Option<Declaration>, names: usize) {
        let wanted = (2 * names)
            .next_power_of_two()
            .clamp(Self::MIN_SLOTS, Self::MAX_SLOTS);
        if self.slots.len() < wanted {
            self.slots = vec![NameSlot::default(); wanted];
        }
        let position = name.slot(self.slots.len());
        self.slots[position] = NameSlot {
            name,
            tag,
            version: self.version,
            declaration: declaration.map_or(0, |declaration| {
                u32::try_from(declaration.index() + 1).expect("declaration indices are u32")
            }),
        };
    }

    fn invalidate(&mut self) {
        self.version = self.version.wrapping_add(1);
        if self.version == 0 {
            self.slots.fill(NameSlot::default());
        }
    }
}

/// Resolves the name of a live symbol.
#[derive(Clone, Copy)]
struct SymbolNames<'a> {
    context: &'a Context,
    definitions: &'a FxHashMap<DefinitionId, Arc<Definition>>,
}

impl<'a> SymbolNames<'a> {
    fn name(self, symbol: FunctionSymbol) -> &'a str {
        match symbol {
            FunctionSymbol::Declaration(declaration) => self
                .context
                .declaration_name(declaration)
                .expect("named declaration"),
            FunctionSymbol::Definition(id) => {
                &self.definitions.get(&id).expect("named definition").name
            }
        }
    }
}

impl FunctionNames {
    fn tag(&self, name: &str) -> u32 {
        (self.hasher.hash_one(name) >> 32) as u32
    }

    /// Returns [`Self::tag`] of `name`, from the cache when it holds `name`.
    #[inline]
    fn cached_tag(&mut self, name: &str) -> u32 {
        let Some(short) = ShortName::new(name) else {
            return self.tag(name);
        };
        if let Some(slot) = self.cache.get(short) {
            return slot.tag;
        }
        let tag = self.tag(name);
        self.cache.fill(short, tag, None, self.entries.len());
        tag
    }

    /// Like [`Self::get_tagged`], answering from the cache when it can; `tag`, when known, is
    /// [`Self::tag`] of `name`.
    #[inline]
    fn get_cached(
        &mut self,
        name: &str,
        tag: Option<u32>,
        names: SymbolNames<'_>,
    ) -> Option<FunctionSymbol> {
        let Some(short) = ShortName::new(name) else {
            let tag = tag.unwrap_or_else(|| self.tag(name));
            return self.get_tagged(name, tag, names);
        };
        let mut tag = tag;
        if let Some(slot) = self.cache.get(short) {
            if slot.declaration != 0 && slot.version == self.cache.version {
                return Some(FunctionSymbol::Declaration(
                    names.context.declaration_at(slot.declaration - 1),
                ));
            }
            tag = Some(slot.tag);
        }
        let tag = tag.unwrap_or_else(|| self.tag(name));
        let symbol = self.get_tagged(name, tag, names);
        let declaration = match symbol {
            Some(FunctionSymbol::Declaration(declaration)) => Some(declaration),
            _ => None,
        };
        self.cache.fill(short, tag, declaration, self.entries.len());
        symbol
    }

    fn get(&self, name: &str, names: SymbolNames<'_>) -> Option<FunctionSymbol> {
        self.get_tagged(name, self.tag(name), names)
    }

    /// `tag` is [`Self::tag`] of `name`.
    #[inline]
    fn get_tagged(&self, name: &str, tag: u32, names: SymbolNames<'_>) -> Option<FunctionSymbol> {
        self.find_tagged(name, tag, names)
            .map(|entry| self.entries[entry as usize])
    }

    fn find(&self, name: &str, names: SymbolNames<'_>) -> Option<u32> {
        self.find_tagged(name, self.tag(name), names)
    }

    #[inline]
    fn find_tagged(&self, name: &str, tag: u32, names: SymbolNames<'_>) -> Option<u32> {
        self.table.find(tag, |entry| {
            names.name(self.entries[entry as usize]) == name
        })
    }

    /// Entry indices, plus one, are `u32`s.
    fn is_full(&self) -> bool {
        u32::try_from(self.entries.len()).map_or(true, |len| len == u32::MAX)
    }

    /// The table is not full and `name` is absent.
    fn insert(&mut self, name: &str, symbol: FunctionSymbol) {
        self.insert_tagged(self.tag(name), symbol);
    }

    /// The table is not full, and the name whose [`Self::tag`] is `tag` is absent.
    fn insert_tagged(&mut self, tag: u32, symbol: FunctionSymbol) {
        let entry = u32::try_from(self.entries.len()).expect("function name table has room");
        self.entries.push(symbol);
        self.table.insert(tag, entry);
    }

    /// Like [`Self::get_tagged`], or else where [`Self::insert_at`] places `name`.
    fn search_tagged(
        &mut self,
        name: &str,
        tag: u32,
        names: SymbolNames<'_>,
    ) -> Result<FunctionSymbol, Vacancy> {
        self.table.reserve_one();
        self.table
            .search(tag, |entry| {
                names.name(self.entries[entry as usize]) == name
            })
            .map(|entry| self.entries[entry as usize])
    }

    /// Adds `symbol` where [`Self::search_tagged`] found its absent name under `tag`, the
    /// table unchanged since; the table is not full. Inlined into the
    /// declaration path, which also inlines `Context::declare`.
    #[inline(always)]
    fn insert_at(&mut self, vacancy: Vacancy, tag: u32, symbol: FunctionSymbol) {
        let entry = u32::try_from(self.entries.len()).expect("function name table has room");
        self.entries.push(symbol);
        self.table.insert_at(vacancy, tag, entry);
    }

    fn remove(&mut self, name: &str, names: SymbolNames<'_>) {
        let Some(entry) = self.find(name, names) else {
            return;
        };
        self.cache.invalidate();
        self.table.remove(self.tag(name), entry);
        self.entries.swap_remove(entry as usize);
        if let Some(&moved) = self.entries.get(entry as usize) {
            let last = u32::try_from(self.entries.len()).expect("entry indices are u32");
            self.table.replace(self.tag(names.name(moved)), last, entry);
        }
    }

    fn clear(&mut self) {
        self.table.clear();
        self.entries.clear();
        self.cache.invalidate();
    }
}

/// Live declarations of the current context generation, flagged by declaration index.
#[derive(Default)]
struct ActiveDeclarations {
    flags: Vec<bool>,
    len: usize,
}

impl ActiveDeclarations {
    // Inlined into the declaration path, as with one caller; the reserved
    // quantified declarations are its other.
    #[inline(always)]
    fn insert(&mut self, declaration: Declaration) {
        let index = declaration.index();
        if self.flags.len() <= index {
            self.flags.resize(index + 1, false);
        }
        if !std::mem::replace(&mut self.flags[index], true) {
            self.len += 1;
        }
    }

    fn remove(&mut self, declaration: Declaration) {
        if let Some(flag) = self.flags.get_mut(declaration.index()) {
            if std::mem::take(flag) {
                self.len -= 1;
            }
        }
    }

    /// Callers pass only declarations the context accepts for its current generation.
    fn contains(&self, declaration: Declaration) -> bool {
        self.flags
            .get(declaration.index())
            .copied()
            .unwrap_or(false)
    }

    fn len(&self) -> usize {
        self.len
    }

    fn clear(&mut self) {
        self.flags.clear();
        self.len = 0;
    }
}

struct Scope {
    identity: Arc<crate::query::ScopeIdentity>,
    sorts: Vec<(String, Sort)>,
    sort_aliases: Vec<String>,
    array_roles: Vec<ArrayRoles>,
    declarations: Vec<Declaration>,
    definitions: Vec<(String, DefinitionId)>,
    bit_vector_environment:
        RwLock<Option<Arc<crate::elaboration::bv_syntax::public::PublicEnvironment>>>,
    assertions: Vec<Assertion>,
    /// Why an assertion of this level was withheld; while the level lives, every check answers unknown for it.
    withheld: Option<UnknownReason>,
}

impl Scope {
    fn new(identity: Arc<crate::query::ScopeIdentity>) -> Self {
        Self {
            identity,
            sorts: Vec::new(),
            sort_aliases: Vec::new(),
            array_roles: Vec::new(),
            declarations: Vec::new(),
            definitions: Vec::new(),
            bit_vector_environment: RwLock::new(None),
            assertions: Vec::new(),
            withheld: None,
        }
    }
}

/// Owns a serial term context and a stack of local declarations and assertions.
pub struct Session {
    context: Context,
    ir: Arc<RwLock<IrArena>>,
    scopes: Vec<Scope>,
    next_scope: u64,
    sort_names: HashMap<String, Sort>,
    function_names: FunctionNames,
    /// Live assertions per original name.
    assertion_names: HashMap<String, usize>,
    active_sorts: FxHashSet<Sort>,
    active_declarations: ActiveDeclarations,
    live_term_cache: RwLock<Vec<Option<Term>>>,
    active_definitions: FxHashSet<DefinitionId>,
    definitions: FxHashMap<DefinitionId, Arc<Definition>>,
    next_definition: u64,
    next_assertion: u64,
    config: SessionConfig,
    native_uf_source: bool,
    fp_array_lowering: bool,
    array_state: array::ArrayState,
    query_generation: u64,
    mutation_epoch: u64,
    produce_unsat_cores: bool,
    current_result: Option<CommittedResult>,
    #[cfg(not(feature = "certify"))]
    unsat_depth: Option<usize>,
    #[cfg(not(feature = "certify"))]
    unsat_scope: Option<Arc<crate::query::ScopeIdentity>>,
    backend_health: BackendHealth,
    runtime: Option<crate::__runtime::RuntimeResources>,
    memory_shed: bool,
    memory_rebuild_failed: bool,
    /// Whether a bit-vector check has started since the last reset.
    bit_vector_checked: bool,
    #[cfg(feature = "proofs")]
    cached_search: Option<Search>,
    lower_scratch: LowerScratch,
    #[cfg(all(test, feature = "proofs"))]
    legacy_engine: bool,
    #[cfg(all(test, feature = "proofs"))]
    reduction_enabled: bool,
    #[cfg(all(test, feature = "proofs"))]
    restart_quota: Option<usize>,
    #[cfg(test)]
    live_term_walk_visits: AtomicUsize,
    #[cfg(test)]
    result_commits: usize,
    #[cfg(test)]
    search_calls: usize,
    #[cfg(test)]
    check_panic_site: Option<&'static str>,
    /// Alters a quantified refutation before it is checked.
    #[cfg(test)]
    quantified_fault: Option<fn(&mut Vec<crate::certify::quantified::QuantifiedStep>) -> bool>,
}

pub(crate) struct TermBatch<'a> {
    session: &'a mut Session,
    /// Whether every sort and declaration is live; a batch declares nothing.
    all_symbols_active: bool,
}

#[allow(
    dead_code,
    reason = "Handle-based batch accessors coexist with the indexed elaboration path."
)]
impl TermBatch<'_> {
    pub(crate) fn with_term_batch<T, E>(
        &mut self,
        build: impl FnOnce(&mut TermBatch<'_>) -> Result<T, E>,
    ) -> Result<T, E> {
        let keep = self.session.context.storage_stats().live_terms;
        let result = build(self);
        if result.is_err() {
            self.session
                .context
                .discard_term_tail(keep)
                .expect("term batch boundary remains valid");
            self.session.truncate_live_term_cache(keep);
        }
        result
    }

    pub(crate) fn bool_sort(&self) -> Sort {
        self.session.bool_sort()
    }

    pub(crate) fn bit_vector_logic(&self) -> bool {
        self.session.config.logic.is_quantified_bit_vector()
    }

    pub(crate) fn bit_vector_sort(&mut self, width: u32) -> Result<Sort, SessionError> {
        self.session.bit_vector_sort(width)
    }

    pub(crate) fn bit_vector_literal(
        &mut self,
        decimal: &str,
        width: u32,
    ) -> Result<u32, SessionError> {
        Ok(self
            .session
            .bit_vector_literal(decimal, width)?
            .identity_key()
            .3)
    }

    pub(crate) fn bit_vector_apply(
        &mut self,
        operator: crate::term::BitVectorOperator,
        arguments: &[u32],
    ) -> Result<u32, SessionError> {
        let terms: Vec<_> = arguments.iter().map(|&index| self.term_at(index)).collect();
        Ok(self
            .session
            .bit_vector_apply(operator, &terms)?
            .identity_key()
            .3)
    }

    pub(crate) fn array_operator(&self, name: &str, sort: Sort) -> Option<Declaration> {
        self.session.array_operator(name, sort)
    }

    pub(crate) fn function_symbol(&self, name: &str) -> Option<FunctionSymbol> {
        self.session.function_symbol(name)
    }

    /// Returns the keyed tag that function-name lookups hash `name` to.
    #[inline]
    pub(crate) fn symbol_tag(&mut self, name: &str) -> u32 {
        self.session.function_names.cached_tag(name)
    }

    /// Resolves a live function name; `tag`, when known, is its [`Self::symbol_tag`].
    #[inline]
    pub(crate) fn tagged_function_symbol(
        &mut self,
        name: &str,
        tag: Option<u32>,
    ) -> Option<FunctionSymbol> {
        let session = &mut *self.session;
        let names = SymbolNames {
            context: &session.context,
            definitions: &session.definitions,
        };
        session.function_names.get_cached(name, tag, names)
    }

    /// Returns a live declaration's argument sorts.
    #[inline]
    pub(crate) fn declaration_arguments(
        &self,
        declaration: Declaration,
    ) -> Result<&[Sort], SessionError> {
        if self.all_symbols_active {
            return Ok(self.session.context.declaration_arguments_of(declaration)?);
        }
        Ok(self.session.declaration(declaration)?.arguments)
    }

    /// Constructs or retrieves a term from indices of terms this session's context holds,
    /// each built from live symbols.
    #[inline]
    pub(crate) fn construct_indices(
        &mut self,
        operator: Operator,
        arguments: &[u32],
    ) -> Result<u32, SessionError> {
        let session = &mut *self.session;
        if self.all_symbols_active {
            return Ok(session.context.construct_indices(operator, arguments)?);
        }
        if let Operator::Apply(declaration) = operator {
            session.validate_declaration(declaration)?;
        }
        let index = session.context.construct_indices(operator, arguments)?;
        session.cache_live_terms(&[session.context.term_at(index)]);
        Ok(index)
    }

    /// The existing term applying a live nullary declaration, when taking it needs no
    /// liveness bookkeeping.
    #[inline]
    pub(crate) fn existing_constant(&self, declaration: Declaration) -> Option<u32> {
        if !self.all_symbols_active {
            return None;
        }
        self.session
            .context
            .existing_constant(declaration)
            .ok()
            .flatten()
    }

    /// Returns the handle of the term at a context index.
    #[inline]
    pub(crate) fn term_at(&self, index: u32) -> Term {
        self.session.context.term_at(index)
    }

    /// Returns the sort of the term at a context index.
    #[inline]
    pub(crate) fn sort_at(&self, index: u32) -> Sort {
        self.session.context.sort_at(index)
    }

    /// The operator and argument indices of the term at a context index.
    pub(crate) fn operator_at(&self, index: u32) -> (Operator, Vec<u32>) {
        let view = self
            .session
            .context
            .term(self.term_at(index))
            .expect("a context index names a term");
        (view.operator, view.argument_indices().to_vec())
    }

    pub(crate) fn lookup_sort(&self, name: &str) -> Result<Sort, SessionError> {
        self.session.lookup_sort(name)
    }

    /// The reserved declaration of a quantified operator, a pattern over
    /// `triggers`; see [`Session::quantified_declaration`].
    pub(crate) fn quantified_declaration(
        &mut self,
        operator: QuantifiedOperator,
        triggers: &[Sort],
    ) -> Result<Declaration, SessionError> {
        self.session.quantified_declaration(operator, triggers)
    }

    /// The quantified operator `declaration` spells, when it is reserved.
    pub(crate) fn quantified_operator(
        &self,
        declaration: Declaration,
    ) -> Option<QuantifiedOperator> {
        self.session.context.quantified_operator(declaration)
    }

    /// Whether the session's logic admits quantified syntax.
    pub(crate) fn quantified_logic(&self) -> bool {
        self.session.config.logic.has_quantifiers()
    }

    pub(crate) fn definition(&self, id: DefinitionId) -> Result<Arc<Definition>, SessionError> {
        self.session.definition(id)
    }

    pub(crate) fn declaration(
        &self,
        declaration: Declaration,
    ) -> Result<DeclarationView<'_>, SessionError> {
        self.session.declaration(declaration)
    }

    pub(crate) fn construct(
        &mut self,
        operator: Operator,
        arguments: &[Term],
    ) -> Result<Term, SessionError> {
        self.session.construct(operator, arguments)
    }

    pub(crate) fn term_sort(&self, term: Term) -> Result<Sort, SessionError> {
        self.session.term_sort(term)
    }

    pub(crate) fn term(&self, term: Term) -> Result<TermView<'_>, SessionError> {
        self.session.term(term)
    }
}

impl Session {
    /// Creates a session with checked context identity allocation.
    pub fn try_new() -> Result<Self, SessionError> {
        Self::try_with_config(SessionConfig::default())
    }

    /// Creates a session with supported logic and proof configuration.
    pub fn try_with_config(config: SessionConfig) -> Result<Self, SessionError> {
        Self::validate_config(config)?;
        let context = Context::try_new()?;
        let boolean = context.bool_sort();
        let ir = IrArena::try_new(boolean)
            .map_err(|_| SessionError::Term(TermError::IdentityExhausted(IdentityKind::Context)))?;
        let root_scope = crate::query::ScopeIdentity::new(context.identity(), 0, None);
        Ok(Self {
            context,
            ir: Arc::new(RwLock::new(ir)),
            scopes: vec![Scope::new(root_scope)],
            next_scope: 1,
            sort_names: HashMap::from([(String::from("Bool"), boolean)]),
            function_names: FunctionNames::default(),
            assertion_names: HashMap::new(),
            active_sorts: FxHashSet::from_iter([boolean]),
            active_declarations: ActiveDeclarations::default(),
            live_term_cache: RwLock::new(Vec::new()),
            active_definitions: FxHashSet::default(),
            definitions: FxHashMap::default(),
            next_definition: 0,
            next_assertion: 0,
            config,
            native_uf_source: false,
            fp_array_lowering: false,
            array_state: array::ArrayState::default(),
            query_generation: 0,
            mutation_epoch: 0,
            produce_unsat_cores: false,
            current_result: None,
            #[cfg(not(feature = "certify"))]
            unsat_depth: None,
            #[cfg(not(feature = "certify"))]
            unsat_scope: None,
            backend_health: BackendHealth::Ready,
            runtime: None,
            memory_shed: false,
            memory_rebuild_failed: false,
            bit_vector_checked: false,
            #[cfg(feature = "proofs")]
            cached_search: None,
            lower_scratch: LowerScratch::default(),
            #[cfg(all(test, feature = "proofs"))]
            legacy_engine: false,
            #[cfg(all(test, feature = "proofs"))]
            reduction_enabled: true,
            #[cfg(all(test, feature = "proofs"))]
            restart_quota: None,
            #[cfg(test)]
            live_term_walk_visits: AtomicUsize::new(0),
            #[cfg(test)]
            result_commits: 0,
            #[cfg(test)]
            search_calls: 0,
            #[cfg(test)]
            check_panic_site: None,
            #[cfg(test)]
            quantified_fault: None,
        })
    }

    /// Creates a session bound to the internal process runtime.
    #[doc(hidden)]
    pub fn try_with_runtime(
        config: SessionConfig,
        runtime: crate::__runtime::RuntimeResources,
    ) -> Result<Self, SessionError> {
        let mut session = Self::try_with_config(config)?;
        session.runtime = Some(runtime);
        Ok(session)
    }

    /// The internal process runtime the session is bound to, if any.
    #[doc(hidden)]
    pub fn runtime_resources(&self) -> Option<crate::__runtime::RuntimeResources> {
        self.runtime.clone()
    }

    /// Creates a session, panicking only if process-wide context IDs are exhausted.
    pub fn new() -> Self {
        Self::try_new().expect("context IDs exhausted")
    }

    /// Returns the built-in Boolean sort.
    pub fn bool_sort(&self) -> Sort {
        self.context.bool_sort()
    }

    pub(crate) fn stored_term_count(&self) -> usize {
        self.context.storage_stats().live_terms
    }

    /// Returns the configuration used by the next prepared query.
    pub fn config(&self) -> SessionConfig {
        self.config
    }

    /// Returns the generation used to validate current query snapshots.
    pub fn query_generation(&self) -> u64 {
        self.query_generation
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn mutation_epoch(&self) -> u64 {
        self.mutation_epoch
    }

    /// Returns whether a failed cold rebuild requires a full reset.
    pub fn is_unusable(&self) -> bool {
        matches!(self.backend_health, BackendHealth::Unusable(_))
    }

    /// Frees the previous check's remains parked in the session's IR arena.
    fn reclaim_check_remains(&mut self) {
        self.ir
            .write()
            .expect("IR arena lock poisoned")
            .reclaim_check_remains();
    }

    #[cfg(test)]
    pub(crate) fn parked_remains(&self) -> bool {
        self.ir
            .read()
            .expect("IR arena lock poisoned")
            .check_remains_parked()
    }

    fn ensure_usable(&self) -> Result<(), FinalizeError> {
        match self.backend_health {
            BackendHealth::Unusable(phase) => Err(FinalizeError::Unusable(phase)),
            _ => Ok(()),
        }
    }

    fn record_internal_fault(&mut self, phase: CheckPhase) {
        self.current_result = None;
        #[cfg(not(feature = "certify"))]
        {
            self.unsat_depth = None;
            self.unsat_scope = None;
        }
        #[cfg(feature = "proofs")]
        {
            self.cached_search = None;
        }
        self.backend_health = match self.backend_health {
            BackendHealth::Ready => BackendHealth::Rebuild,
            BackendHealth::Rebuild => BackendHealth::Unusable(phase),
            unusable @ BackendHealth::Unusable(_) => unusable,
        };
    }

    /// Returns the current check's committed status, if any.
    pub fn check_status(&self) -> Option<CheckStatus> {
        self.current_result().map(|result| result.kind.status())
    }

    /// Returns the current UNSAT check's recorded evidence level.
    pub(crate) fn unsat_evidence_level(&self) -> Option<crate::certify::UnsatEvidenceLevel> {
        use crate::certify::UnsatEvidenceLevel;
        match &self.current_result()?.kind {
            ResultKind::BitVectorUnsat(checked) => Some(checked.evidence_level()),
            ResultKind::CertifiedUnsat(_, level) => Some(*level),
            ResultKind::TrustedUnsat(_) => Some(UnsatEvidenceLevel::Trusted),
            #[cfg(not(feature = "certify"))]
            ResultKind::StackUnsat => Some(UnsatEvidenceLevel::Trusted),
            #[cfg(feature = "proofs")]
            ResultKind::RootUnsat(_) | ResultKind::ConditionalUnsat(_) => {
                Some(UnsatEvidenceLevel::Full)
            }
            #[cfg(any(test, feature = "certify"))]
            ResultKind::QuantifiedUnsat(_) => Some(UnsatEvidenceLevel::Full),
            #[cfg(feature = "certify")]
            ResultKind::QuantifiedSat(_) => None,
            ResultKind::Sat(_) | ResultKind::ArraySat(_) | ResultKind::Unknown(_) => None,
        }
    }

    /// Reports `:produce-unsat-cores`: whether the next check records what a core request needs.
    pub fn produce_unsat_cores(&self) -> bool {
        self.produce_unsat_cores
    }

    /// How the next bit-vector check eliminates. A check after another one, or inside a pushed
    /// scope, is one of an incremental session's many checks: the session eliminates at most
    /// once. Under `:produce-unsat-cores` the core passes re-solve the query, so its eliminated
    /// search is bounded.
    fn bit_vector_elimination(&self) -> Elimination {
        if self.bit_vector_checked || self.scopes.len() > 1 {
            Elimination::Skip
        } else if self.produce_unsat_cores {
            Elimination::Bounded
        } else {
            Elimination::Run
        }
    }

    /// Sets `:produce-unsat-cores` for later checks; a full reset clears it and `reset_assertions`
    /// keeps it. A check answered before the change serves no core afterwards.
    pub fn set_produce_unsat_cores(&mut self, enabled: bool) -> Result<(), SessionError> {
        // An array core shrinks on the query the array route refuted, which only certify keeps.
        #[cfg(not(feature = "certify"))]
        if enabled && self.config.logic == Logic::QfAx {
            return Err(SessionError::UnsupportedArrayUnsatCores);
        }
        if self.produce_unsat_cores != enabled {
            let generation = self.next_query_generation()?;
            self.produce_unsat_cores = enabled;
            self.commit_mutation(generation);
        }
        Ok(())
    }

    #[allow(
        dead_code,
        reason = "Named-core access is retained for the unsat-core command path."
    )]
    pub(crate) fn named_core_check(&self) -> Result<NamedCoreCheck, NamedCoreAccessError> {
        #[cfg(not(feature = "certify"))]
        if self.config.logic == Logic::QfAx {
            return Err(NamedCoreAccessError::UnsupportedArrayLogic);
        }
        if !self.produce_unsat_cores {
            return Err(NamedCoreAccessError::Disabled);
        }
        let result = self
            .current_result()
            .ok_or(NamedCoreAccessError::NoCurrentCheck)?;
        if !result.tag.produce_unsat_cores {
            return Err(NamedCoreAccessError::Disabled);
        }
        if result.kind.status() != CheckStatus::Unsat {
            return Err(NamedCoreAccessError::NotUnsat);
        }
        if result.tag.has_assumptions {
            return Err(NamedCoreAccessError::AssumptionsPresent);
        }
        Ok(NamedCoreCheck(result.tag))
    }

    #[allow(
        dead_code,
        reason = "Named-core access is retained for the unsat-core command path."
    )]
    pub(crate) fn validate_named_core_check(
        &self,
        check: NamedCoreCheck,
    ) -> Result<(), NamedCoreAccessError> {
        if self.named_core_check()? != check {
            return Err(NamedCoreAccessError::StaleCheck);
        }
        Ok(())
    }

    /// Returns the current check's statistics, if any.
    pub fn check_stats(&self) -> Option<&CheckStats> {
        let result = self.current_result()?;
        if matches!(
            result.kind,
            ResultKind::Unknown(UnknownReason::InternalFault(_))
        ) {
            None
        } else {
            Some(&result.stats)
        }
    }

    /// Checks native assumptions with a validated backend.
    pub fn check(
        &mut self,
        assumptions: &[Term],
        limits: CheckLimits,
    ) -> Result<CheckStatus, CheckError> {
        self.ensure_usable().map_err(CheckError::from)?;
        let prepared = self
            .prepare_controlled_query(assumptions, limits)
            .map_err(|error| match error {
                SessionError::InternalCapture(_) => CheckError::Internal(CheckPhase::Capture),
                error => CheckError::Input(error),
            })?;
        self.check_prepared(prepared)
    }

    /// Completes the exact check already admitted by this session.
    pub fn check_prepared(&mut self, prepared: PreparedCheck) -> Result<CheckStatus, CheckError> {
        self.ensure_array_reduction_available()
            .map_err(CheckError::Input)?;
        self.finalize_prepared_check(
            prepared,
            #[cfg(feature = "proofs")]
            SearchLimits {
                steps: usize::MAX,
                conflicts: usize::MAX,
            },
        )
        .map_err(CheckError::from)
    }

    /// Contains an admitted competition check and reports whether recovery is required.
    pub fn check_prepared_competition(
        &mut self,
        prepared: PreparedCheck,
    ) -> (Result<CheckStatus, CheckError>, bool) {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        let tag = prepared.admission.result_tag();
        let stats = CheckStats {
            prepare_time: prepared.prepare_time,
            ..CheckStats::default()
        };
        #[allow(clippy::disallowed_methods, reason = "R B391")]
        let started = Instant::now();
        match catch_unwind(AssertUnwindSafe(|| self.check_prepared(prepared))) {
            Ok(result) => (result, false),
            Err(payload) => {
                // A custom panic payload can panic again in Drop.
                std::mem::forget(payload);
                self.current_result = None;
                #[cfg(not(feature = "certify"))]
                {
                    self.unsat_depth = None;
                    self.unsat_scope = None;
                }
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                let result = self
                    .finalize_decision(
                        tag,
                        None,
                        stats,
                        started,
                        Ok(FinalDecision::Proposed(ProposedResult::new(
                            ResultKind::Unknown(UnknownReason::IncompleteReasoning),
                        ))),
                        |_| {},
                    )
                    .map_err(CheckError::from);
                self.backend_health = BackendHealth::Rebuild;
                (result, true)
            }
        }
    }

    /// Reports a stopped exact-state recapture to the competition runner.
    pub fn competition_memory_rebuild_failed(&self) -> bool {
        self.memory_rebuild_failed
    }

    fn shed_check_caches(&mut self) {
        self.current_result = None;
        #[cfg(feature = "proofs")]
        {
            self.cached_search = None;
        }
        self.lower_scratch = LowerScratch::default();
        self.live_term_cache = RwLock::new(Vec::new());
        self.function_names.cache.slots = Vec::new();
        crate::check_control::finish_disposal();
        self.memory_shed = true;
    }

    /// Rebuilds derived check state from the live exact originals after a contained panic.
    pub fn rebuild_after_check_panic(&mut self) -> Result<(), SessionError> {
        #[cfg(feature = "test-panic-injection")]
        crate::panic_injection::inject("rebuild");
        #[cfg(feature = "proofs")]
        {
            self.cached_search = None;
        }
        self.lower_scratch = LowerScratch::default();
        self.live_term_cache = RwLock::new(Vec::new());
        self.ir = Arc::new(RwLock::new(IrArena::try_new(self.bool_sort()).map_err(
            |_| SessionError::Term(TermError::IdentityExhausted(IdentityKind::Context)),
        )?));
        let (inputs, _) = self
            .collect_capture_inputs(
                ValidatedQueryInputs {
                    generation: self.query_generation,
                    assumptions: Vec::new(),
                    assumption_sources: Vec::new(),
                    unsupported_assumptions: false,
                    limits: CheckLimits::default(),
                },
                None,
            )
            .expect("uncontrolled collection cannot stop");
        QuerySnapshot::capture_with_ir(&self.context, inputs, Arc::clone(&self.ir))?;
        self.backend_health = BackendHealth::Ready;
        Ok(())
    }

    /// Returns a handle for the current validated total model.
    pub fn current_model_handle(&self) -> Option<ModelHandle> {
        let result = self.current_result()?;
        if result.kind.model().is_none() && !matches!(result.kind, ResultKind::ArraySat(_)) {
            return None;
        }
        Some(ModelHandle {
            owner: result.tag.owner,
            generation: result.tag.generation,
            mutation_epoch: result.tag.mutation_epoch,
        })
    }

    /// Evaluates a live ground term in the current validated total model.
    pub fn get_value(&self, handle: ModelHandle, term: Term) -> Result<Value, ModelAccessError> {
        if let ResultKind::ArraySat(model) = &self.result_for_model(handle)?.kind {
            return model
                .get_value(self, handle, term)
                .map(|value| Value(ValueData::Array(value)));
        }
        let model = self.model_for_handle(handle)?;
        if self.config.logic.is_bit_vector() {
            let sort = self.term_sort(term).map_err(ModelAccessError::Input)?;
            if self.array_roles().any(|roles| roles.array == sort) {
                return Err(ModelAccessError::Input(SessionError::UnsupportedModelQuery));
            }
        }
        if self.context.has_quantified_syntax()
            && self
                .context
                .holds_quantified_syntax(term)
                .map_err(|error| ModelAccessError::Input(error.into()))?
        {
            return Err(ModelAccessError::Input(SessionError::UnsupportedModelQuery));
        }
        evaluate_current_term(model, self, term)
            .map(|value| Value(ValueData::Scalar(value)))
            .map_err(|error| match error {
                ModelEvalError::Session(error) => ModelAccessError::Input(error),
                ModelEvalError::UnsupportedBitVectorWidth { .. } => {
                    ModelAccessError::InvalidValueTerm
                }
                _ => ModelAccessError::Internal,
            })
    }

    fn result_for_model(&self, handle: ModelHandle) -> Result<&CommittedResult, ModelAccessError> {
        if handle.owner != self.context.identity() {
            return Err(ModelAccessError::ForeignModel);
        }
        let result = self.current_result().ok_or(ModelAccessError::StaleModel)?;
        if handle.generation != result.tag.generation
            || handle.mutation_epoch != result.tag.mutation_epoch
        {
            return Err(ModelAccessError::StaleModel);
        }
        Ok(result)
    }

    fn model_for_handle(&self, handle: ModelHandle) -> Result<&FiniteModel, ModelAccessError> {
        let result = self.result_for_model(handle)?;
        if matches!(result.kind, ResultKind::ArraySat(_)) {
            return Err(ModelAccessError::ArrayModelUnavailable);
        }
        result.kind.model().ok_or(ModelAccessError::StaleModel)
    }

    /// Renders every live declaration's total interpretation in the current model.
    pub fn serialize_model(&self, handle: ModelHandle) -> Result<String, ModelAccessError> {
        if let ResultKind::ArraySat(model) = &self.result_for_model(handle)?.kind {
            return model.render_model(self, handle);
        }
        ModelRenderer::new(self.model_for_handle(handle)?, handle).render_model()
    }

    /// Renders a value returned by the current model.
    pub fn serialize_value(
        &self,
        handle: ModelHandle,
        value: Value,
    ) -> Result<String, ModelAccessError> {
        match value.0 {
            ValueData::Scalar(value) => {
                ModelRenderer::new(self.model_for_handle(handle)?, handle).value_text(value)
            }
            ValueData::Array(value) => match &self.result_for_model(handle)?.kind {
                ResultKind::ArraySat(model) => model.render_value(self, handle, value),
                _ => Err(ModelAccessError::UnknownAbstractValue),
            },
        }
    }

    /// Evaluates a result-only term containing values emitted by this model.
    pub fn get_value_readback(
        &self,
        handle: ModelHandle,
        term: &SExpr,
    ) -> Result<String, ModelAccessError> {
        let model = match &self.result_for_model(handle)?.kind {
            ResultKind::ArraySat(model) => return model.readback(self, handle, term),
            kind => kind.model().ok_or(ModelAccessError::StaleModel)?,
        };
        let renderer = ModelRenderer::new(model, handle);
        let value = ReadbackEvaluator::new(self, &renderer).evaluate(term)?;
        renderer.value_text(value)
    }

    fn current_result(&self) -> Option<&CommittedResult> {
        self.current_result.as_ref().filter(|result| {
            result.tag.owner == self.context.identity()
                && result.tag.mutation_epoch == self.mutation_epoch
        })
    }

    pub(crate) fn current_model(&self) -> Option<&FiniteModel> {
        self.current_result()?.kind.model()
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn current_terminal(&self) -> Option<&OwnedTerminal> {
        match &self.current_result()?.kind {
            ResultKind::RootUnsat(root) => Some(root.owned()),
            ResultKind::ConditionalUnsat(conflict) => conflict.owned(),
            _ => None,
        }
    }

    /// Writes an Alethe certificate for the current committed proof-enabled UNSAT result.
    #[cfg(feature = "proofs")]
    pub fn write_current_unsat_proof(
        &self,
        output: &mut impl std::io::Write,
    ) -> std::io::Result<()> {
        if self.config.proof_mode != ProofMode::Enabled {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "proof production was not enabled",
            ));
        }
        self.current_terminal()
            .ok_or_else(|| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    "no current committed UNSAT result",
                )
            })?
            .write_alethe(output)
    }

    /// Rejects the optional global-declarations mode when enabled.
    pub fn set_global_declarations(&self, enabled: bool) -> Result<(), SessionError> {
        if enabled {
            Err(SessionError::UnsupportedGlobalDeclarations)
        } else {
            Ok(())
        }
    }

    /// Looks up a live sort name.
    pub fn lookup_sort(&self, name: &str) -> Result<Sort, SessionError> {
        self.sort_names
            .get(name)
            .copied()
            .ok_or_else(|| SessionError::UnknownSort(name.to_owned()))
    }

    /// Looks up a live function or constant name.
    pub fn lookup_declaration(&self, name: &str) -> Result<Declaration, SessionError> {
        match self.function_symbol(name) {
            Some(FunctionSymbol::Declaration(declaration)) => Ok(declaration),
            _ => Err(SessionError::UnknownDeclaration(name.to_owned())),
        }
    }

    pub(crate) fn identity(&self) -> u64 {
        self.context.identity()
    }

    pub(crate) fn commit_internal_string_syntax(
        &mut self,
        batch: StringSyntaxBatch,
    ) -> Result<StringSyntaxCommit, InternalStringSyntaxError> {
        let syntax_context = batch.context();
        if syntax_context.owner() != self.context.identity() {
            return Err(InternalStringSyntaxError::ForeignContext);
        }
        if syntax_context.generation() != self.query_generation {
            return Err(InternalStringSyntaxError::StaleContext);
        }
        let plan = self
            .context
            .plan_string_reglan_sorts()
            .map_err(InternalStringSyntaxError::Term)?;
        let sorts = plan.sorts();
        let arena = Arc::clone(&self.ir);
        let mut arena = arena.write().expect("IR arena lock poisoned");
        arena
            .preflight_string_syntax(&batch, sorts)
            .map_err(InternalStringSyntaxError::Ir)?;
        self.context
            .reserve_string_reglan_sorts(plan)
            .map_err(InternalStringSyntaxError::Term)?;
        let installed = self.context.commit_string_reglan_sorts(plan);
        assert_eq!(installed, sorts);
        Ok(arena.commit_string_syntax(batch, sorts))
    }

    #[allow(
        dead_code,
        reason = "Source-syntax readout supports reconstruction beyond the ground QF_UF engine."
    )]
    pub(crate) fn internal_string_syntax_snapshot(
        &self,
        id: IrSyntaxId,
    ) -> Result<StringSyntaxSnapshot, IrError> {
        self.ir
            .read()
            .expect("IR arena lock poisoned")
            .string_syntax_snapshot(id)
    }

    #[cfg(test)]
    pub(crate) fn internal_string_syntax_counts(&self) -> (usize, usize, usize, usize) {
        self.ir
            .read()
            .expect("IR arena lock poisoned")
            .string_syntax_counts()
    }

    #[cfg(test)]
    pub(crate) fn internal_string_sorts(&self) -> Option<(Sort, Sort)> {
        self.ir
            .read()
            .expect("IR arena lock poisoned")
            .string_sorts()
    }

    pub(crate) fn function_symbol(&self, name: &str) -> Option<FunctionSymbol> {
        self.function_names.get(name, self.symbol_names())
    }

    fn symbol_names(&self) -> SymbolNames<'_> {
        SymbolNames {
            context: &self.context,
            definitions: &self.definitions,
        }
    }

    /// Looks up a live function definition by name.
    pub fn lookup_definition(&self, name: &str) -> Result<DefinitionId, SessionError> {
        match self.function_symbol(name) {
            Some(FunctionSymbol::Definition(definition)) => Ok(definition),
            _ => Err(SessionError::UnknownDefinition),
        }
    }

    pub(crate) fn has_quantified_definitions(&self) -> bool {
        self.active_definitions.iter().any(|id| {
            self.definitions[id]
                .template
                .nodes
                .iter()
                .any(|node| matches!(node.operator, TemplateOperator::Quantified(_)))
        })
    }

    /// Returns an owned record for a live definition.
    pub fn definition(&self, id: DefinitionId) -> Result<Arc<Definition>, SessionError> {
        if id.session != self.context.identity() {
            return Err(SessionError::UnknownDefinition);
        }
        if !self.active_definitions.contains(&id) {
            return Err(SessionError::RetiredDefinition);
        }
        self.definitions
            .get(&id)
            .cloned()
            .ok_or(SessionError::UnknownDefinition)
    }

    pub(crate) fn register_definition(
        &mut self,
        prepared: PreparedDefinition,
    ) -> Result<DefinitionId, SessionError> {
        if prepared.owner != self.context.identity() || prepared.generation != self.query_generation
        {
            return Err(SessionError::StaleDefinitionPreparation);
        }
        if is_core_name(&prepared.name) || self.function_symbol(&prepared.name).is_some() {
            return Err(SessionError::DuplicateDeclaration(prepared.name));
        }
        for parameter in &prepared.parameters {
            self.validate_sort(parameter.sort)?;
        }
        self.validate_sort(prepared.result)?;
        for node in &prepared.template.nodes {
            self.validate_sort(node.sort)?;
            match node.operator {
                TemplateOperator::Declaration(id) => self.validate_declaration(id)?,
                TemplateOperator::Definition(id) => {
                    self.definition(id)?;
                }
                _ => {}
            }
        }
        let next = self
            .next_definition
            .checked_add(1)
            .filter(|_| !self.function_names.is_full())
            .ok_or(SessionError::DefinitionIdentityExhausted)?;
        let generation = self.next_query_generation()?;
        let id = DefinitionId {
            session: self.context.identity(),
            index: self.next_definition,
        };
        let name = prepared.name.clone();
        let definition = Arc::new(prepared.into_definition(id));
        self.definitions.insert(id, definition);
        self.function_names
            .insert(&name, FunctionSymbol::Definition(id));
        self.active_definitions.insert(id);
        self.scopes
            .last_mut()
            .expect("base scope")
            .definitions
            .push((name, id));
        self.next_definition = next;
        self.commit_mutation(generation);
        Ok(id)
    }

    /// Declares a fresh nullary uninterpreted sort at the current scope.
    pub fn declare_sort(&mut self, name: impl Into<String>) -> Result<Sort, SessionError> {
        let name = name.into();
        if matches!(self.config.logic, Logic::QfBv | Logic::Bv) {
            return Err(TermError::InvalidBitVector.into());
        }
        if self.sort_names.contains_key(&name) {
            return Err(SessionError::DuplicateSort(name));
        }
        let generation = self.next_query_generation()?;
        let sort = self.context.fresh_sort(name.clone())?;
        self.sort_names.insert(name.clone(), sort);
        self.active_sorts.insert(sort);
        self.scopes
            .last_mut()
            .expect("base scope")
            .sorts
            .push((name, sort));
        self.commit_mutation(generation);
        Ok(sort)
    }

    pub(crate) fn define_sort(&mut self, name: &str, sort: Sort) -> Result<Sort, SessionError> {
        if self.sort_names.contains_key(name) {
            return Err(SessionError::DuplicateSort(name.to_owned()));
        }
        self.validate_sort(sort)?;
        let generation = self.next_query_generation()?;
        self.sort_names.insert(name.to_owned(), sort);
        self.scopes
            .last_mut()
            .expect("base scope")
            .sort_aliases
            .push(name.to_owned());
        self.commit_mutation(generation);
        Ok(sort)
    }

    /// Declares a fresh function or constant at the current scope.
    pub fn declare(
        &mut self,
        name: impl Into<String>,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<Declaration, SessionError> {
        self.declare_name(&name.into(), arguments, result)
    }

    /// Like [`Self::declare`], for a borrowed name.
    #[inline]
    pub(crate) fn declare_name(
        &mut self,
        name: &str,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<Declaration, SessionError> {
        if self.config.logic.is_bit_vector() {
            self.validate_bit_vector_declaration(name, arguments, result)?;
        }
        let tag = self.function_names.tag(name);
        if is_core_name(name) {
            return Err(SessionError::DuplicateDeclaration(name.to_owned()));
        }
        let names = SymbolNames {
            context: &self.context,
            definitions: &self.definitions,
        };
        let Err(vacancy) = self.function_names.search_tagged(name, tag, names) else {
            return Err(SessionError::DuplicateDeclaration(name.to_owned()));
        };
        for &sort in arguments {
            self.validate_sort(sort)?;
        }
        self.validate_sort(result)?;
        if self.function_names.is_full() {
            return Err(TermError::IdentityExhausted(IdentityKind::Declaration).into());
        }
        let generation = self.next_query_generation()?;
        let declaration = self.context.declare(name, arguments, result)?;
        self.function_names
            .insert_at(vacancy, tag, FunctionSymbol::Declaration(declaration));
        self.active_declarations.insert(declaration);
        self.scopes
            .last_mut()
            .expect("base scope")
            .declarations
            .push(declaration);
        self.commit_mutation(generation);
        Ok(declaration)
    }

    /// Returns a live sort's display name.
    pub fn sort_name(&self, sort: Sort) -> Result<Option<&str>, SessionError> {
        self.validate_sort(sort)?;
        Ok(self.context.sort_name(sort)?)
    }

    /// Returns a live declaration's name and signature.
    pub fn declaration(
        &self,
        declaration: Declaration,
    ) -> Result<DeclarationView<'_>, SessionError> {
        self.validate_declaration(declaration)?;
        Ok(self.context.declaration(declaration)?)
    }

    /// Constructs or retrieves a well-sorted term using live symbols.
    pub fn construct(
        &mut self,
        operator: Operator,
        arguments: &[Term],
    ) -> Result<Term, SessionError> {
        if matches!(operator, Operator::BitVector(_)) {
            self.ensure_bit_vector_logic()?;
        }
        if self.all_symbols_active() {
            return Ok(self.context.construct_handles_first(operator, arguments)?);
        }
        if let Operator::Apply(declaration) = operator {
            self.validate_declaration(declaration)?;
        }
        for &argument in arguments {
            self.validate_term(argument)?;
        }
        let term = self.context.construct(operator, arguments)?;
        self.cache_live_terms(&[term]);
        Ok(term)
    }

    pub(crate) fn with_term_batch<T, E>(
        &mut self,
        build: impl FnOnce(&mut TermBatch<'_>) -> Result<T, E>,
    ) -> Result<T, E> {
        let all_symbols_active = self.all_symbols_active();
        TermBatch {
            session: self,
            all_symbols_active,
        }
        .with_term_batch(build)
    }

    /// Lends the buffers that lowering reuses between terms.
    pub(crate) fn take_lower_scratch(&mut self) -> LowerScratch {
        std::mem::take(&mut self.lower_scratch)
    }

    /// Returns buffers lent by [`Self::take_lower_scratch`].
    pub(crate) fn restore_lower_scratch(&mut self, scratch: LowerScratch) {
        self.lower_scratch = scratch;
    }

    pub(crate) fn with_command_terms<T, E>(
        &mut self,
        build: impl FnOnce(&mut Session) -> Result<T, E>,
    ) -> Result<T, E> {
        if self.config.logic.is_bit_vector() {
            return self.with_bit_vector_command_terms(build);
        }
        self.with_command_term_tail(build)
    }

    pub(crate) fn with_command_term_tail<T, E>(
        &mut self,
        build: impl FnOnce(&mut Session) -> Result<T, E>,
    ) -> Result<T, E> {
        let keep = self.context.storage_stats().live_terms;
        let result = build(self);
        if result.is_err() {
            self.context
                .discard_term_tail(keep)
                .expect("command term boundary remains valid");
            self.truncate_live_term_cache(keep);
        }
        result
    }

    /// Constructs a Boolean literal.
    pub fn bool_const(&mut self, value: bool) -> Result<Term, SessionError> {
        self.construct(Operator::BoolConst(value), &[])
    }

    /// Constructs a function or constant application.
    pub fn apply(
        &mut self,
        declaration: Declaration,
        arguments: &[Term],
    ) -> Result<Term, SessionError> {
        self.construct(Operator::Apply(declaration), arguments)
    }

    /// Constructs a universal quantifier over one variable of `sort`; in `body`,
    /// [`Self::bound_variable`] index zero is that variable.
    pub fn forall(&mut self, sort: Sort, body: Term) -> Result<Term, SessionError> {
        self.validate_sort(sort)?;
        let declaration = self.quantified_declaration(QuantifiedOperator::Forall(sort), &[])?;
        self.apply(declaration, &[body])
    }

    /// Constructs an existential quantifier over one variable of `sort`; in
    /// `body`, [`Self::bound_variable`] index zero is that variable.
    pub fn exists(&mut self, sort: Sort, body: Term) -> Result<Term, SessionError> {
        self.validate_sort(sort)?;
        let declaration = self.quantified_declaration(QuantifiedOperator::Exists(sort), &[])?;
        self.apply(declaration, &[body])
    }

    /// Constructs the variable of `sort` that the enclosing quantifier `index`
    /// binds, counting from the innermost, zero. An assertion is admitted only
    /// when each such variable has a quantifier of its sort.
    pub fn bound_variable(&mut self, index: u32, sort: Sort) -> Result<Term, SessionError> {
        self.validate_sort(sort)?;
        let operator = QuantifiedOperator::Bound { index, sort };
        let declaration = self.quantified_declaration(operator, &[])?;
        self.apply(declaration, &[])
    }

    /// Constructs `body` annotated with one trigger group; as the body of a
    /// quantifier asserted at the root, the group guides its instances, and
    /// the term means `body`.
    pub fn pattern(&mut self, body: Term, triggers: &[Term]) -> Result<Term, SessionError> {
        if triggers.is_empty() {
            return Err(TermError::Arity {
                expected: Arity::AtLeast(2),
                actual: 1,
            }
            .into());
        }
        let mut sorts = Vec::with_capacity(triggers.len());
        for &trigger in triggers {
            sorts.push(self.term_sort(trigger)?);
        }
        let declaration = self.quantified_declaration(QuantifiedOperator::Pattern, &sorts)?;
        let mut arguments = Vec::with_capacity(triggers.len() + 1);
        arguments.push(body);
        arguments.extend_from_slice(triggers);
        self.apply(declaration, &arguments)
    }

    /// The quantified operator `declaration` spells, when it is one of the
    /// reserved declarations the binder builders apply.
    pub fn quantified_operator(&self, declaration: Declaration) -> Option<QuantifiedOperator> {
        self.context.quantified_operator(declaration)
    }

    /// The reserved declaration of `operator`, a pattern over `triggers`; it
    /// stays live in every scope from its making on.
    pub(crate) fn quantified_declaration(
        &mut self,
        operator: QuantifiedOperator,
        triggers: &[Sort],
    ) -> Result<Declaration, SessionError> {
        if matches!(self.config.logic, Logic::UfBv | Logic::Abv | Logic::Aufbv) {
            let sort = match operator {
                QuantifiedOperator::Forall(sort)
                | QuantifiedOperator::Exists(sort)
                | QuantifiedOperator::Bound { sort, .. } => Some(sort),
                _ => None,
            };
            if sort.is_some_and(|sort| self.array_roles().any(|roles| roles.array == sort)) {
                return Err(TermError::InvalidBitVector.into());
            }
        }
        let (declaration, made) = self.context.quantified_declaration(operator, triggers)?;
        if made {
            self.active_declarations.insert(declaration);
        }
        Ok(declaration)
    }

    /// Returns a visible term's sort.
    #[inline]
    pub fn term_sort(&self, term: Term) -> Result<Sort, SessionError> {
        self.validate_term(term)
    }

    /// Returns a visible term's typed view.
    pub fn term(&self, term: Term) -> Result<TermView<'_>, SessionError> {
        self.validate_term(term)?;
        Ok(self.context.term(term)?)
    }

    /// Adds a Boolean term with a fresh assertion identity.
    pub fn assert(
        &mut self,
        term: Term,
        original_name: Option<String>,
    ) -> Result<AssertionId, SessionError> {
        self.insert_assertion(term, original_name, None)
    }

    /// Adds an authenticated textual Boolean assertion.
    pub fn assert_elaborated(
        &mut self,
        source: ElaboratedTerm,
        original_name: Option<String>,
    ) -> Result<AssertionId, SessionError> {
        if !source.authentic_for(self) {
            return Err(SessionError::InvalidElaboratedTerm);
        }
        self.insert_assertion(source.term, original_name, Some(source))
    }

    /// Reserves an assertion identity whose scope requires unknown until popped or reset.
    pub(crate) fn withhold_assertion(
        &mut self,
        reason: UnknownReason,
    ) -> Result<AssertionId, SessionError> {
        let next = self
            .next_assertion
            .checked_add(1)
            .ok_or(SessionError::AssertionIdentityExhausted)?;
        let generation = self.next_query_generation()?;
        let id = AssertionId {
            session: self.context.identity(),
            index: self.next_assertion,
        };
        self.scopes
            .last_mut()
            .expect("base scope")
            .withheld
            .get_or_insert(reason);
        self.next_assertion = next;
        self.commit_mutation(generation);
        Ok(id)
    }

    /// A stop control for command work outside a check: no clock limit, only the session's memory signal.
    pub(crate) fn command_control(&self) -> CheckControl {
        CheckControl::with_runtime(&CheckLimits::default(), self.runtime.clone())
    }

    fn insert_assertion(
        &mut self,
        term: Term,
        original_name: Option<String>,
        source: Option<ElaboratedTerm>,
    ) -> Result<AssertionId, SessionError> {
        let sort = self.validate_term(term)?;
        if sort != self.bool_sort() {
            return Err(SessionError::NonBooleanAssertion { actual: sort });
        }
        if self.context.has_quantified_syntax() {
            if let Some(reason) = self.admit_quantified_assertion(term)? {
                return self.withhold_assertion(reason);
            }
        }
        let next = self
            .next_assertion
            .checked_add(1)
            .ok_or(SessionError::AssertionIdentityExhausted)?;
        let generation = self.next_query_generation()?;
        let id = AssertionId {
            session: self.context.identity(),
            index: self.next_assertion,
        };
        if let Some(name) = &original_name {
            *self.assertion_names.entry(name.clone()).or_default() += 1;
        }
        self.scopes
            .last_mut()
            .expect("base scope")
            .assertions
            .push(Assertion {
                id,
                term,
                original_name,
                source: source.map(Arc::new),
            });
        self.next_assertion = next;
        self.commit_mutation(generation);
        Ok(id)
    }

    /// Checks an assertion `term` that holds quantified syntax, which only a
    /// closed formula under a quantified logic may, and constructs `true`, the
    /// ground root a capture holds for it.
    #[cold]
    #[inline(never)]
    fn admit_quantified_assertion(
        &mut self,
        term: Term,
    ) -> Result<Option<UnknownReason>, SessionError> {
        if !self.context.holds_quantified_syntax(term)? {
            return Ok(None);
        }
        if !self.config.logic.has_quantifiers() {
            return Err(SessionError::QuantifierOutsideLogic(self.config.logic));
        }
        let control = self.command_control();
        let translated = SyntaxTranslator::new(&self.context, self.bool_sort())
            .map_err(ProducerFailure::Invalid)
            .and_then(|mut translator| translator.formula(term, Some(&control)));
        match translated {
            Ok(_) => {
                let truth = self.bool_const(true)?;
                self.context.keep_truth(truth);
                Ok(None)
            }
            Err(ProducerFailure::Invalid(OriginalCaptureError::UnboundIndex(_))) => {
                Err(SessionError::OpenAssertion)
            }
            Err(ProducerFailure::Invalid(OriginalCaptureError::SortMismatch {
                expected,
                actual,
            })) => Err(SessionError::Term(TermError::SortMismatch {
                expected,
                actual,
            })),
            Err(ProducerFailure::Invalid(OriginalCaptureError::CapacityExhausted)) => {
                let reason = control
                    .exhaust(crate::check_control::ResourceKind::Memory)
                    .expect_err("memory exhaustion stops admission");
                Ok(Some(UnknownReason::Stopped(reason)))
            }
            Err(ProducerFailure::Invalid(error)) => Err(SessionError::Term(capture_error(error))),
            Err(ProducerFailure::Stopped(reason)) => Ok(Some(UnknownReason::Stopped(reason))),
        }
    }

    /// Enumerates original assertions in submission order.
    pub fn assertions(&self) -> impl Iterator<Item = &Assertion> {
        self.scopes.iter().flat_map(|scope| scope.assertions.iter())
    }

    pub(crate) fn has_assertion_named(&self, name: &str) -> bool {
        self.assertion_names.contains_key(name)
    }

    /// Finds a live original assertion by identity.
    pub fn assertion(&self, id: AssertionId) -> Option<&Assertion> {
        if id.session != self.context.identity() {
            return None;
        }
        self.assertions().find(|assertion| assertion.id == id)
    }

    /// Pushes local assertion levels.
    pub fn push(&mut self, count: usize) -> Result<(), SessionError> {
        self.scopes
            .len()
            .checked_add(count)
            .ok_or(SessionError::ScopeOverflow)?;
        if count == 0 {
            return Ok(());
        }
        let generation = self.next_query_generation()?;
        let next_scope = self
            .next_scope
            .checked_add(count.try_into().map_err(|_| SessionError::ScopeOverflow)?)
            .ok_or(SessionError::ScopeOverflow)?;
        for id in self.next_scope..next_scope {
            let parent = Arc::clone(&self.scopes.last().expect("base scope").identity);
            self.scopes
                .push(Scope::new(crate::query::ScopeIdentity::new(
                    self.context.identity(),
                    id,
                    Some(parent),
                )));
        }
        self.next_scope = next_scope;
        self.commit_mutation(generation);
        Ok(())
    }

    /// Pops local assertion levels, leaving the base scope intact.
    pub fn pop(&mut self, count: usize) -> Result<(), SessionError> {
        let available = self.scopes.len() - 1;
        if count > available {
            return Err(SessionError::ScopeUnderflow {
                requested: count,
                available,
            });
        }
        if count == 0 {
            return Ok(());
        }
        let generation = self.next_query_generation()?;
        let mut retired_symbols = false;
        for _ in 0..count {
            let scope = self.scopes.pop().expect("validated scope count");
            scope.identity.retire();
            retired_symbols |= !scope.sorts.is_empty() || !scope.declarations.is_empty();
            for name in scope.sort_aliases {
                self.sort_names.remove(&name);
            }
            for (name, sort) in scope.sorts {
                self.sort_names.remove(&name);
                self.active_sorts.remove(&sort);
            }
            let names = SymbolNames {
                context: &self.context,
                definitions: &self.definitions,
            };
            for declaration in scope.declarations {
                let view = self
                    .context
                    .declaration(declaration)
                    .expect("popped declaration");
                self.function_names.remove(view.name, names);
                self.active_declarations.remove(declaration);
            }
            for (name, _) in &scope.definitions {
                self.function_names.remove(name, names);
            }
            for (_, definition) in scope.definitions {
                self.active_definitions.remove(&definition);
                self.definitions.remove(&definition);
            }
            for name in scope
                .assertions
                .iter()
                .filter_map(|assertion| assertion.original_name.as_deref())
            {
                let count = self
                    .assertion_names
                    .get_mut(name)
                    .expect("named live assertion");
                *count -= 1;
                if *count == 0 {
                    self.assertion_names.remove(name);
                }
            }
        }
        #[cfg(not(feature = "certify"))]
        if self
            .unsat_depth
            .is_some_and(|depth| self.scopes.len() <= depth)
        {
            #[cfg(feature = "test-panic-injection")]
            {
                if !crate::panic_injection::retain_unsat_depth("pop-invalid") {
                    self.unsat_depth = None;
                    self.unsat_scope = None;
                }
            }
            #[cfg(not(feature = "test-panic-injection"))]
            {
                self.unsat_depth = None;
                self.unsat_scope = None;
            }
        }
        if retired_symbols {
            self.clear_live_term_cache();
        }
        self.commit_mutation(generation);
        Ok(())
    }

    /// Captures one query without solving it or adding assumptions to the session.
    pub fn prepare_query(
        &mut self,
        assumptions: &[Term],
        limits: CheckLimits,
    ) -> Result<QuerySnapshot, SessionError> {
        let inputs = assumptions
            .iter()
            .copied()
            .map(QueryAssumption::Native)
            .collect::<Vec<_>>();
        self.prepare_query_inputs(&inputs, limits)
    }

    /// Captures native and authenticated textual assumptions in caller order.
    pub fn prepare_query_inputs(
        &mut self,
        assumptions: &[QueryAssumption<'_>],
        limits: CheckLimits,
    ) -> Result<QuerySnapshot, SessionError> {
        let validated = self.validate_query_inputs(assumptions, limits)?;
        if validated.unsupported_assumptions {
            return Err(SessionError::InvalidTextualAssumption);
        }
        let generation = validated.generation;
        let (inputs, quantified) = self
            .collect_capture_inputs(validated, None)
            .expect("uncontrolled collection cannot stop");
        let mut snapshot =
            QuerySnapshot::capture_with_ir(&self.context, inputs, Arc::clone(&self.ir))?
                .with_mutation_epoch(self.mutation_epoch)
                .with_assertion_high_water(self.next_assertion);
        if let Some(quantified) = quantified {
            self.capture_uncontrolled_originals(&mut snapshot, quantified)?;
        }
        self.query_generation = generation;
        self.current_result = None;
        Ok(snapshot)
    }

    /// Admits a native check and captures its query under one control.
    pub fn prepare_controlled_query(
        &mut self,
        assumptions: &[Term],
        limits: CheckLimits,
    ) -> Result<PreparedCheck, SessionError> {
        let control = CheckControl::with_runtime(&limits, self.runtime.clone());
        let inputs = assumptions
            .iter()
            .copied()
            .map(QueryAssumption::Native)
            .collect::<Vec<_>>();
        self.prepare_controlled_query_inputs_with_control(&inputs, limits, control)
    }

    /// Admits validated inputs before controlled snapshot capture.
    pub fn prepare_controlled_query_inputs(
        &mut self,
        assumptions: &[QueryAssumption<'_>],
        limits: CheckLimits,
    ) -> Result<PreparedCheck, SessionError> {
        let control = CheckControl::with_runtime(&limits, self.runtime.clone());
        self.prepare_controlled_query_inputs_with_control(assumptions, limits, control)
    }

    pub(crate) fn prepare_controlled_query_inputs_with_control(
        &mut self,
        assumptions: &[QueryAssumption<'_>],
        limits: CheckLimits,
        control: CheckControl,
    ) -> Result<PreparedCheck, SessionError> {
        let validated = match self.validate_query_inputs(assumptions, limits) {
            Ok(validated) => validated,
            Err(error) => {
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                return Err(error);
            }
        };
        self.capture_admitted(validated, control)
    }

    fn validate_query_inputs(
        &self,
        assumptions: &[QueryAssumption<'_>],
        limits: CheckLimits,
    ) -> Result<ValidatedQueryInputs, SessionError> {
        self.ensure_array_reduction_available()?;
        let generation = self.next_query_generation()?;
        let mut literals = Vec::with_capacity(assumptions.len());
        let mut sources = Vec::with_capacity(assumptions.len());
        let mut unsupported_assumptions = false;
        for &input in assumptions {
            match input {
                QueryAssumption::Native(term) => {
                    self.validate_term(term)?;
                    literals.push(self.assumption(term)?);
                    sources.push(None);
                }
                QueryAssumption::Textual(source) => {
                    if !source.authentic_for(self) {
                        return Err(SessionError::InvalidElaboratedTerm);
                    }
                    self.validate_term(source.term)?;
                    match self.textual_assumption(source) {
                        Ok(literal) => {
                            literals.push(literal);
                            sources.push(Some(source.clone()));
                        }
                        Err(SessionError::InvalidTextualAssumption)
                            if self.config.logic.is_bit_vector()
                                && self.term_sort(source.term)? == self.bool_sort() =>
                        {
                            unsupported_assumptions = true;
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
        }
        Ok(ValidatedQueryInputs {
            generation,
            assumptions: literals,
            assumption_sources: sources,
            unsupported_assumptions,
            limits,
        })
    }

    fn collect_capture_inputs(
        &self,
        validated: ValidatedQueryInputs,
        control: Option<&CheckControl>,
    ) -> Result<(CaptureInputs, Option<QuantifiedAssertions>), StopReason> {
        let mut assertions = Vec::new();
        let mut assertion_depths = Vec::new();
        for scope in &self.scopes {
            for assertion in &scope.assertions {
                if let Some(control) = control {
                    control.poll()?;
                }
                assertions.push(assertion.clone());
                if self.scopes.len() > 1 {
                    assertion_depths.push(scope.identity.depth);
                }
            }
        }
        let mut signature = LiveSignature::default();
        for scope in &self.scopes {
            for &roles in &scope.array_roles {
                if let Some(control) = control {
                    control.poll()?;
                }
                signature.arrays.push(engine::bv_query::CapturedArray {
                    roles,
                    index: self
                        .context
                        .sort_descriptor(roles.index)
                        .expect("live array index")
                        .clone(),
                    element: self
                        .context
                        .sort_descriptor(roles.element)
                        .expect("live array element")
                        .clone(),
                });
            }
            for &(_, sort) in &scope.sorts {
                if let Some(control) = control {
                    control.poll()?;
                }
                signature.sorts.push(sort);
            }
            #[cfg(feature = "proofs")]
            for name in &scope.sort_aliases {
                if let Some(control) = control {
                    control.poll()?;
                }
                signature.sort_aliases.insert(
                    name.clone(),
                    *self.sort_names.get(name).expect("live sort alias"),
                );
            }
            for &declaration in &scope.declarations {
                if let Some(control) = control {
                    control.poll()?;
                }
                signature.declarations.push(declaration);
            }
            for &(_, id) in &scope.definitions {
                if let Some(control) = control {
                    control.poll()?;
                }
                signature.definitions.push(Arc::clone(
                    self.definitions.get(&id).expect("live definition"),
                ));
            }
        }
        let quantified = if self.context.has_quantified_syntax() {
            self.ground_quantified_assertions(&mut assertions, control)?
        } else {
            None
        };
        let inputs = CaptureInputs {
            scope: Some(Arc::clone(
                &self.scopes.last().expect("base scope").identity,
            )),
            assertion_depths,
            generation: validated.generation,
            assertions,
            assumptions: validated.assumptions,
            assumption_sources: validated.assumption_sources,
            config: SessionConfig {
                logic: match self.config.logic {
                    Logic::Bv => Logic::QfBv,
                    Logic::UfBv => Logic::QfUfBv,
                    Logic::Abv => Logic::QfAbv,
                    Logic::Aufbv => Logic::QfAufbv,
                    logic => logic,
                },
                ..self.config
            },
            limits: validated.limits,
            signature,
        };
        Ok((inputs, quantified))
    }

    /// Gives each assertion whose term holds quantified syntax the ground
    /// root `true` and no lowering record, and returns what it took, when any
    /// does: a ground capture holds neither its syntax nor its record's support.
    #[cold]
    #[inline(never)]
    fn ground_quantified_assertions(
        &self,
        assertions: &mut [Assertion],
        control: Option<&CheckControl>,
    ) -> Result<Option<QuantifiedAssertions>, StopReason> {
        let mut quantified = Vec::new();
        let truth = self.context.existing_truth();
        for (slot, assertion) in assertions.iter_mut().enumerate() {
            if let Some(control) = control {
                control.poll()?;
            }
            if self
                .context
                .holds_quantified_syntax(assertion.term)
                .expect("a live assertion's term")
            {
                let truth = truth.expect("a quantified assertion keeps the term true");
                let term = std::mem::replace(&mut assertion.term, truth);
                quantified.push((slot, term, assertion.source.take()));
            }
        }
        Ok((!quantified.is_empty()).then_some(quantified))
    }

    /// Adds to `snapshot`, the ground capture of a query, its `quantified`
    /// assertions back and their originals; nothing when there are none.
    /// Out of line: every capture calls it.
    #[inline(never)]
    fn capture_originals(
        &self,
        snapshot: &mut QuerySnapshot,
        quantified: Option<QuantifiedAssertions>,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<TermError>> {
        let Some(quantified) = quantified else {
            return Ok(());
        };
        snapshot.restore_quantified_assertions(&quantified);
        let terms: Vec<(usize, Term)> = quantified
            .iter()
            .map(|&(slot, term, _)| (slot, term))
            .collect();
        snapshot
            .capture_quantified(&self.context, &terms, control)
            .map_err(|failure| match failure {
                ProducerFailure::Invalid(error) => ProducerFailure::Invalid(capture_error(error)),
                ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            })
    }

    /// [`Self::capture_originals`] under no limit, as the rest of an
    /// uncontrolled capture runs.
    fn capture_uncontrolled_originals(
        &self,
        snapshot: &mut QuerySnapshot,
        quantified: QuantifiedAssertions,
    ) -> Result<(), SessionError> {
        let control = CheckControl::new(&CheckLimits::default());
        self.capture_originals(snapshot, Some(quantified), &control)
            .map_err(|failure| match failure {
                ProducerFailure::Invalid(error) => SessionError::InternalCapture(Box::new(error)),
                ProducerFailure::Stopped(_) => unreachable!("an unlimited capture cannot stop"),
            })
    }

    #[allow(clippy::disallowed_methods, reason = "R B396")]
    fn capture_admitted(
        &mut self,
        validated: ValidatedQueryInputs,
        control: CheckControl,
    ) -> Result<PreparedCheck, SessionError> {
        #[allow(clippy::disallowed_methods, reason = "R B392")]
        let started = Instant::now();
        let admission = CheckAdmission {
            owner: self.context.identity(),
            generation: validated.generation,
            mutation_epoch: self.mutation_epoch,
            produce_unsat_cores: self.produce_unsat_cores,
            has_assumptions: !validated.assumptions.is_empty() || validated.unsupported_assumptions,
        };
        self.query_generation = admission.generation;
        #[allow(clippy::disallowed_methods, reason = "R B393")]
        if validated.unsupported_assumptions {
            return Ok(PreparedCheck {
                admission,
                state: PreparedCheckState::Incomplete,
                prepare_time: started.elapsed(),
            });
        }
        let rebuilding = self.memory_shed;
        if rebuilding {
            self.memory_rebuild_failed = true;
            let recovery = if self
                .runtime
                .as_ref()
                .is_some_and(|runtime| !runtime.can_rebuild())
            {
                control.exhaust(crate::check_control::ResourceKind::Memory)
            } else {
                control.poll()
            };
            #[allow(clippy::disallowed_methods, reason = "R B394")]
            if let Err(reason) = recovery {
                return Ok(PreparedCheck {
                    admission,
                    state: PreparedCheckState::Stopped(reason),
                    prepare_time: started.elapsed(),
                });
            }
            self.ir = Arc::new(RwLock::new(IrArena::try_new(self.bool_sort()).map_err(
                |_| SessionError::Term(TermError::IdentityExhausted(IdentityKind::Context)),
            )?));
        }
        #[allow(clippy::disallowed_methods, reason = "R B395")]
        let (inputs, quantified) = match self.collect_capture_inputs(validated, Some(&control)) {
            Ok(collected) => collected,
            Err(reason) => {
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                return Ok(PreparedCheck {
                    admission,
                    state: PreparedCheckState::Stopped(reason),
                    prepare_time: started.elapsed(),
                });
            }
        };
        let state = match QuerySnapshot::capture_controlled(
            &self.context,
            inputs,
            &control,
            Arc::clone(&self.ir),
        )
        .and_then(|mut snapshot| {
            self.capture_originals(&mut snapshot, quantified, &control)?;
            Ok(snapshot)
        }) {
            Ok(snapshot) => PreparedCheckState::Ready(Box::new(ReadyCheck {
                snapshot: snapshot
                    .with_mutation_epoch(self.mutation_epoch)
                    .with_assertion_high_water(self.next_assertion),
                control,
            })),
            Err(ProducerFailure::Stopped(reason)) => {
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                PreparedCheckState::Stopped(reason)
            }
            Err(ProducerFailure::Invalid(error)) => {
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                self.record_internal_fault(CheckPhase::Capture);
                return Err(SessionError::InternalCapture(Box::new(error)));
            }
        };
        if rebuilding && matches!(state, PreparedCheckState::Ready(_)) {
            self.memory_shed = false;
            self.memory_rebuild_failed = false;
        }
        Ok(PreparedCheck {
            admission,
            state,
            prepare_time: started.elapsed(),
        })
    }

    pub(crate) fn finalize_prepared_check(
        &mut self,
        prepared: PreparedCheck,
        #[cfg(feature = "proofs")] limits: SearchLimits,
    ) -> Result<CheckStatus, FinalizeError> {
        self.finalize_prepared_check_with_hook(
            prepared,
            #[cfg(feature = "proofs")]
            limits,
            |_| {},
        )
    }

    fn finalize_prepared_check_with_hook(
        &mut self,
        prepared: PreparedCheck,
        #[cfg(feature = "proofs")] limits: SearchLimits,
        before_commit: impl FnOnce(&CheckControl),
    ) -> Result<CheckStatus, FinalizeError> {
        self.finalize_prepared_check_with_hooks(
            prepared,
            #[cfg(feature = "proofs")]
            limits,
            #[cfg(feature = "proofs")]
            |_| None,
            before_commit,
        )
    }

    #[cfg(all(test, feature = "proofs"))]
    fn finalize_prepared_check_with_terminal_hook(
        &mut self,
        prepared: PreparedCheck,
        limits: SearchLimits,
        before_terminal: impl FnMut(&OwnedTerminal) -> Option<OwnedTerminal>,
    ) -> Result<CheckStatus, FinalizeError> {
        self.finalize_prepared_check_with_hooks(prepared, limits, before_terminal, |_| {})
    }

    fn finalize_prepared_check_with_hooks(
        &mut self,
        prepared: PreparedCheck,
        #[cfg(feature = "proofs")] limits: SearchLimits,
        #[cfg(feature = "proofs")] before_terminal: impl FnMut(&OwnedTerminal) -> Option<OwnedTerminal>,
        before_commit: impl FnOnce(&CheckControl),
    ) -> Result<CheckStatus, FinalizeError> {
        self.reclaim_check_remains();
        self.ensure_usable()?;
        self.ensure_current_prepared_check(&prepared)
            .map_err(FinalizeError::Session)?;
        #[allow(clippy::disallowed_methods, reason = "R B397")]
        let started = Instant::now();
        let mut stats = CheckStats {
            prepare_time: prepared.prepare_time,
            ..CheckStats::default()
        };
        let tag = prepared.admission.result_tag();
        #[cfg(feature = "proofs")]
        let prior = self.cached_search.take();
        if matches!(prepared.state, PreparedCheckState::Incomplete) {
            #[cfg(feature = "proofs")]
            drop(prior);
            return self.finalize_decision(
                tag,
                None,
                stats,
                started,
                Ok(FinalDecision::Proposed(ProposedResult::new(
                    ResultKind::Unknown(UnknownReason::IncompleteReasoning),
                ))),
                before_commit,
            );
        }
        let (snapshot, control) = match prepared.into_ready() {
            Ok(ready) => ready,
            Err(reason) => {
                #[cfg(feature = "proofs")]
                drop(prior);
                return self.finalize_decision(
                    tag,
                    None,
                    stats,
                    started,
                    Err(ProducerFailure::Stopped(reason)),
                    before_commit,
                );
            }
        };
        if let Some(reason) = self.scopes.iter().find_map(|scope| scope.withheld) {
            #[cfg(feature = "proofs")]
            drop(prior);
            return self.finalize_decision(
                tag,
                Some(&control),
                stats,
                started,
                Ok(FinalDecision::Proposed(ProposedResult::new(
                    ResultKind::Unknown(reason),
                ))),
                before_commit,
            );
        }
        if snapshot.quantified_originals().is_some() {
            #[cfg(feature = "proofs")]
            drop(prior);
            let proposal = self.propose_source_quantified_decision(snapshot, &control);
            #[cfg(any(test, feature = "test-panic-injection"))]
            self.inject_check_panic("check");
            return self.finalize_decision(
                tag,
                Some(&control),
                stats,
                started,
                proposal,
                before_commit,
            );
        }
        if snapshot.config().logic.is_bit_vector() {
            #[cfg(feature = "proofs")]
            drop(prior);
            let proposal = if uf_bit_vector::has_functions(&snapshot) {
                let roles = self.captured_arrays(&snapshot);
                if self.fp_array_lowering {
                    uf_bit_vector::propose_fp_arrays(snapshot, roles, &control, &mut stats)
                } else {
                    uf_bit_vector::propose_arrays(snapshot, roles, &control, &mut stats)
                }
            } else {
                let elimination = self.bit_vector_elimination();
                self.bit_vector_checked = true;
                bit_vector_solve::propose(
                    snapshot,
                    elimination,
                    &control,
                    &mut stats,
                    Some(&self.ir),
                )
            };
            return self.finalize_decision(
                tag,
                Some(&control),
                stats,
                started,
                proposal,
                before_commit,
            );
        }
        #[cfg(any(test, feature = "test-panic-injection"))]
        self.inject_check_panic("check-before-answer");
        if snapshot.config().logic == Logic::QfAx {
            #[cfg(feature = "proofs")]
            drop(prior);
            let proposal = self.propose_array_decision(snapshot, &control, &mut stats);
            return self.finalize_decision(
                tag,
                Some(&control),
                stats,
                started,
                proposal,
                before_commit,
            );
        }
        #[cfg(feature = "proofs")]
        let use_proof_search = snapshot.config().proof_mode == ProofMode::Enabled || {
            #[cfg(test)]
            {
                self.legacy_engine
            }
            #[cfg(not(test))]
            {
                false
            }
        };
        #[cfg(not(feature = "proofs"))]
        let use_proof_search = false;
        #[cfg(not(feature = "certify"))]
        if self.unsat_depth.is_some()
            && !self.unsat_scope.as_ref().is_some_and(|support| {
                support.is_live()
                    && self
                        .scopes
                        .get(support.depth)
                        .is_some_and(|scope| Arc::ptr_eq(&scope.identity, support))
            })
        {
            self.unsat_depth = None;
            self.unsat_scope = None;
        }
        #[cfg(not(feature = "certify"))]
        if !use_proof_search && self.unsat_depth.is_some() {
            #[cfg(feature = "proofs")]
            drop(prior);
            #[cfg(any(test, feature = "test-panic-injection"))]
            self.inject_check_panic("check");
            return self.finalize_decision(
                tag,
                Some(&control),
                stats,
                started,
                Ok(FinalDecision::Proposed(ProposedResult::new(
                    ResultKind::StackUnsat,
                ))),
                before_commit,
            );
        }
        #[cfg(test)]
        {
            self.search_calls += 1;
        }
        let proposal = if use_proof_search {
            #[cfg(feature = "proofs")]
            {
                Self::propose_ready_inner(
                    snapshot,
                    &control,
                    limits,
                    prior.map(|search| (search, &*self)),
                    before_terminal,
                    #[cfg(test)]
                    self.reduction_enabled,
                    #[cfg(test)]
                    self.restart_quota,
                )
                .map(|(kind, search)| {
                    FinalDecision::Proposed(ProposedResult {
                        kind,
                        search: Some(Box::new(search)),
                    })
                })
            }
            #[cfg(not(feature = "proofs"))]
            {
                unreachable!()
            }
        } else {
            #[cfg(feature = "proofs")]
            drop(prior);
            #[cfg(not(feature = "certify"))]
            {
                let (answer, _) = engine::encode::solve_checked(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                Self::propose_engine_decision(snapshot, &control, &mut stats, answer)
            }
            #[cfg(feature = "certify")]
            {
                let (answer, evidence) = engine::encode::solve_checked(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                Self::propose_checked_decision(snapshot, &control, &mut stats, answer, evidence)
            }
        };
        #[cfg(any(test, feature = "test-panic-injection"))]
        self.inject_check_panic("check");
        self.finalize_decision(tag, Some(&control), stats, started, proposal, before_commit)
    }

    fn propose_source_quantified_decision(
        &self,
        snapshot: QuerySnapshot,
        control: &CheckControl,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        #[cfg(feature = "certify")]
        if self.native_uf_source && snapshot.config().logic == Logic::Uf {
            use crate::certify::quantified_eval::{finite, handoff};
            use engine::quantified::finite_model;
            let probe = control.within_work(1 << 17);
            let matched = engine::quantified::QuantifiedSolve::definition_search(&snapshot, &probe);
            control
                .propagate_stop(&probe)
                .map_err(ProducerFailure::Stopped)?;
            if let Some(solve) = matched {
                return self.check_quantified_steps(&snapshot, control, solve.steps_with(control));
            }
            let bounded = control.within_work(finite_model::WORK_LIMIT);
            let receipt = finite_model::find_model(&snapshot, &bounded, |candidate| {
                match handoff::certify_finite(
                    &snapshot,
                    candidate,
                    &bounded,
                    finite::EvaluationBudget::default(),
                ) {
                    Ok(handoff::FiniteCertification::Certified(receipt)) => Ok(Some(receipt)),
                    Err(finite::EvaluationFailure::Stopped(reason)) => Err(reason),
                    _ => Ok(None),
                }
            });
            if let Ok(Some(receipt)) = receipt {
                return Self::propose_finite_model(snapshot, receipt, control);
            }
            control.poll().map_err(ProducerFailure::Stopped)?;
        }
        self.propose_quantified_decision(&snapshot, control)
    }

    #[cfg(feature = "certify")]
    fn propose_finite_model(
        snapshot: QuerySnapshot,
        receipt: crate::certify::quantified_eval::handoff::CertifiedFiniteCandidate,
        control: &CheckControl,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        let model = match FiniteModel::from_quantified(snapshot, receipt, control) {
            Ok(model) => model,
            Err(ProducerFailure::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
            Err(ProducerFailure::Invalid(_)) => return Ok(FinalDecision::CertificateRejected),
        };
        let mut models = Vec::new();
        models.try_reserve_exact(1).map_err(|_| {
            ProducerFailure::Stopped(
                control
                    .exhaust(crate::check_control::ResourceKind::Memory)
                    .unwrap_err(),
            )
        })?;
        if models.capacity() != 1 {
            return Err(ProducerFailure::Stopped(
                control
                    .exhaust(crate::check_control::ResourceKind::Memory)
                    .unwrap_err(),
            ));
        }
        models.push(BuiltModel::built(model));
        let Ok(models): Result<Box<[BuiltModel; 1]>, _> = models.into_boxed_slice().try_into()
        else {
            return Ok(FinalDecision::CertificateRejected);
        };
        Ok(FinalDecision::Proposed(ProposedResult::new(
            ResultKind::QuantifiedSat(models),
        )))
    }

    /// Proposes a quantified decision through checked instances. Bit-vector
    /// SAT additionally requires exact evaluation of the original assertions
    /// against the model's constant interpretations.
    fn propose_quantified_decision(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        if snapshot.config().logic.is_bit_vector() {
            use engine::quantified::bit_vector::{self, Outcome};
            #[cfg(test)]
            let alter = self.quantified_fault;
            #[cfg(not(test))]
            let alter = None;
            let kind = match bit_vector::solve(snapshot, control, alter) {
                Outcome::Unsat(receipt) => {
                    match bit_vector_solve::CheckedUnsat::quantified(snapshot, receipt) {
                        Ok(checked) => ResultKind::BitVectorUnsat(Box::new(checked)),
                        Err(_) => ResultKind::Unknown(UnknownReason::CertificateRejected),
                    }
                }
                Outcome::Candidate {
                    interpretation,
                    witnesses,
                } => match crate::model::certify_quantified_interpretation(
                    snapshot.clone(),
                    &interpretation,
                    &witnesses,
                    control,
                ) {
                    Ok(model) => ResultKind::Sat(Box::new(BuiltModel::built(model))),
                    Err(ProducerFailure::Stopped(reason)) => {
                        return Err(ProducerFailure::Stopped(reason))
                    }
                    Err(_) => ResultKind::Unknown(UnknownReason::IncompleteReasoning),
                },
                Outcome::Unknown => ResultKind::Unknown(UnknownReason::IncompleteReasoning),
            };
            return Ok(FinalDecision::Proposed(ProposedResult::new(kind)));
        }
        #[cfg(any(test, feature = "certify"))]
        {
            use engine::quantified::{LoopBudget, LoopOutcome, QuantifiedSolve};
            let refuted = QuantifiedSolve::new_controlled(snapshot, LoopBudget::default(), control)
                .map_err(LoopOutcome::Unknown)
                .and_then(|mut solve| {
                    solve.search(control)?;
                    solve.steps_with(control)
                });
            self.check_quantified_steps(snapshot, control, refuted)
        }
        #[cfg(not(any(test, feature = "certify")))]
        {
            let _ = (self, snapshot, control);
            Ok(FinalDecision::Proposed(ProposedResult::new(
                ResultKind::Unknown(UnknownReason::IncompleteReasoning),
            )))
        }
    }

    #[cfg(any(test, feature = "certify"))]
    fn check_quantified_steps(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        refuted: Result<
            Vec<crate::certify::quantified::QuantifiedStep>,
            engine::quantified::LoopOutcome,
        >,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        use crate::certify::quantified::Verdict;
        use engine::quantified::{
            check_refutation, check_refutation_with_support, LoopOutcome, LoopUnknown,
        };
        let (outcome, support) = match refuted {
            Ok(steps) => {
                #[cfg(test)]
                let mut steps = steps;
                #[cfg(test)]
                if let Some(plant) = self.quantified_fault {
                    assert!(plant(&mut steps), "the planted fault alters the refutation");
                }
                if self.produce_unsat_cores {
                    check_refutation_with_support(snapshot, steps, control, true)
                } else {
                    (check_refutation(snapshot, steps, control), None)
                }
            }
            Err(outcome) => (outcome, None),
        };
        let kind = match outcome {
            LoopOutcome::Unsat(refutation) => {
                ResultKind::QuantifiedUnsat(Box::new((refutation, support)))
            }
            LoopOutcome::Stopped(reason) => return Err(ProducerFailure::Stopped(reason)),
            LoopOutcome::Unknown(
                LoopUnknown::Unchecked {
                    verdict: Verdict::Refused(_),
                    ..
                }
                | LoopUnknown::Outcome(_),
            ) => return Ok(FinalDecision::CertificateRejected),
            LoopOutcome::Unknown(_) => ResultKind::Unknown(UnknownReason::IncompleteReasoning),
        };
        Ok(FinalDecision::Proposed(ProposedResult::new(kind)))
    }

    /// Proposes the decision of a checked engine answer. An UNSAT answer is certified at the
    /// evidence level its checker accepted, and one without an accepted level is rejected.
    #[cfg(feature = "certify")]
    #[inline(always)]
    fn propose_checked_decision(
        snapshot: QuerySnapshot,
        control: &CheckControl,
        stats: &mut CheckStats,
        answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
        evidence: Option<crate::certify::UnsatEvidenceLevel>,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        Self::propose_engine_decision(snapshot, control, stats, answer).map(|decision| {
            match decision {
                FinalDecision::Proposed(mut proposal) => {
                    if let ResultKind::TrustedUnsat(artifacts) = proposal.kind {
                        let Some(level) = evidence else {
                            return FinalDecision::CertificateRejected;
                        };
                        proposal.kind = ResultKind::CertifiedUnsat(artifacts, level);
                    }
                    FinalDecision::Proposed(proposal)
                }
                rejected => rejected,
            }
        })
    }

    #[cfg(any(test, feature = "test-panic-injection"))]
    fn inject_check_panic(&mut self, site: &str) {
        #[cfg(test)]
        let private_injection = self.check_panic_site == Some(site);
        #[cfg(test)]
        if private_injection {
            self.check_panic_site = None;
        }
        let before_answer = site == "check-before-answer";
        let scratch = before_answer.then(|| self.take_lower_scratch());
        let ir = before_answer.then(|| self.ir.write().expect("IR lock"));
        let live_terms =
            before_answer.then(|| self.live_term_cache.write().expect("live term cache lock"));
        #[cfg(test)]
        if private_injection {
            panic!("injected private check panic");
        }
        #[cfg(feature = "test-panic-injection")]
        crate::panic_injection::inject(site);
        drop(live_terms);
        drop(ir);
        if let Some(scratch) = scratch {
            self.restore_lower_scratch(scratch);
        }
    }

    #[allow(clippy::disallowed_methods, reason = "R B398")]
    fn finalize_decision(
        &mut self,
        tag: ResultTag,
        control: Option<&CheckControl>,
        mut stats: CheckStats,
        started: Instant,
        decision: Result<FinalDecision, ProducerFailure<FinalizeError>>,
        before_commit: impl FnOnce(&CheckControl),
    ) -> Result<CheckStatus, FinalizeError> {
        self.ensure_usable()?;
        let mut proposal = match decision {
            Ok(FinalDecision::Proposed(proposal)) => proposal,
            Ok(FinalDecision::CertificateRejected) => {
                #[cfg(not(feature = "certify"))]
                {
                    self.unsat_depth = None;
                    self.unsat_scope = None;
                }
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                ProposedResult::new(ResultKind::Unknown(UnknownReason::CertificateRejected))
            }
            Err(ProducerFailure::Stopped(reason)) => {
                ProposedResult::new(ResultKind::Unknown(UnknownReason::Stopped(reason)))
            }
            Err(ProducerFailure::Invalid(error)) => {
                self.current_result = None;
                #[cfg(feature = "proofs")]
                {
                    self.cached_search = None;
                }
                if let CheckError::Internal(phase) = CheckError::from(&error) {
                    self.record_internal_fault(phase);
                    if self.config.logic == Logic::QfAx
                        && matches!(
                            &error,
                            FinalizeError::OriginalEvaluation(
                                ModelEvalError::FalseAssertion(_)
                                    | ModelEvalError::FalseAssumption(_)
                            )
                        )
                    {
                        return Ok(self.commit_result(
                            tag,
                            ProposedResult::new(ResultKind::Unknown(UnknownReason::InternalFault(
                                phase,
                            ))),
                            CheckStats::default(),
                        ));
                    }
                } else {
                    self.backend_health = BackendHealth::Ready;
                }
                return Err(error);
            }
        };
        self.backend_health = if matches!(
            proposal.kind,
            ResultKind::Unknown(UnknownReason::CertificateRejected)
        ) {
            BackendHealth::Rebuild
        } else {
            BackendHealth::Ready
        };
        let mut memory_stopped = false;
        if let Some(control) = control {
            before_commit(control);
            #[cfg(feature = "certify")]
            if let ResultKind::QuantifiedSat(models) = &proposal.kind {
                let model = models[0].get();
                if !self.native_uf_source
                    || self.config.logic != Logic::Uf
                    || tag.generation != self.query_generation
                    || tag.mutation_epoch != self.mutation_epoch
                    || !model.is_quantified_finite()
                    || self.ensure_current_query(model.snapshot()).is_err()
                {
                    proposal = ProposedResult::new(ResultKind::Unknown(
                        UnknownReason::CertificateRejected,
                    ));
                }
            }
            if matches!(&proposal.kind, ResultKind::BitVectorUnsat(checked) if !checked.validates())
            {
                proposal =
                    ProposedResult::new(ResultKind::Unknown(UnknownReason::CertificateRejected));
            }
            if let Err(reason) = control.poll() {
                memory_stopped = matches!(
                    reason,
                    StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory)
                );
                if !matches!(proposal.kind, ResultKind::Unknown(_))
                    || (memory_stopped
                        && matches!(
                            proposal.kind,
                            ResultKind::Unknown(UnknownReason::IncompleteReasoning)
                        ))
                {
                    proposal =
                        ProposedResult::new(ResultKind::Unknown(UnknownReason::Stopped(reason)));
                }
            }
        }
        #[cfg(feature = "proofs")]
        if matches!(proposal.kind, ResultKind::Unknown(_)) {
            proposal.search = None;
        }
        if memory_stopped
            || matches!(
                proposal.kind,
                ResultKind::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory
                )))
            )
        {
            self.shed_check_caches();
        }
        stats.total_time = stats.prepare_time + started.elapsed();
        Ok(self.commit_result(tag, proposal, stats))
    }

    #[cfg(test)]
    fn commit_engine_result(
        &mut self,
        tag: ResultTag,
        snapshot: QuerySnapshot,
        control: CheckControl,
        stats: &mut CheckStats,
        answer: EngineAnswer,
        before_commit: impl FnOnce(&CheckControl),
    ) -> Result<CheckStatus, FinalizeError> {
        let started = Instant::now();
        let proposal = Self::propose_engine_decision(snapshot, &control, stats, answer);
        self.finalize_decision(
            tag,
            Some(&control),
            std::mem::take(stats),
            started,
            proposal,
            before_commit,
        )
    }

    #[inline(always)]
    fn propose_engine_decision<F: Into<crate::certify::TransientCertificateFailure>>(
        snapshot: QuerySnapshot,
        control: &CheckControl,
        stats: &mut CheckStats,
        answer: EngineAnswer<F>,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        if let EngineAnswer::CertificateFailure(error) = answer {
            let proposal = FinalDecision::Proposed(ProposedResult::new(ResultKind::Unknown(
                UnknownReason::IncompleteReasoning,
            )));
            #[cfg(feature = "certify")]
            {
                let _ = error;
                return Ok(proposal.veto_certificate());
            }
            #[cfg(not(feature = "certify"))]
            return Ok(if error.into().is_rejected() {
                proposal.veto_certificate()
            } else {
                proposal
            });
        }
        Self::propose_engine_answer(snapshot, control, stats, answer)
            .map(|kind| FinalDecision::Proposed(ProposedResult::new(kind)))
    }

    fn propose_engine_answer<F>(
        snapshot: QuerySnapshot,
        control: &CheckControl,
        stats: &mut CheckStats,
        answer: EngineAnswer<F>,
    ) -> Result<ResultKind, ProducerFailure<FinalizeError>> {
        #[allow(clippy::disallowed_methods, reason = "R B400")]
        match answer {
            EngineAnswer::Stopped(reason) => Err(ProducerFailure::Stopped(reason)),
            EngineAnswer::Incomplete => Ok(ResultKind::Unknown(UnknownReason::IncompleteReasoning)),
            EngineAnswer::CertificateFailure(_) => {
                Ok(ResultKind::Unknown(UnknownReason::IncompleteReasoning))
            }
            EngineAnswer::Rejected(error) => {
                Err(ProducerFailure::Invalid(FinalizeError::Artifact(error)))
            }
            EngineAnswer::Unsat(artifacts) => {
                artifacts
                    .validate_for(&snapshot)
                    .map_err(FinalizeError::Artifact)?;
                Ok(ResultKind::TrustedUnsat(Box::new(artifacts)))
            }
            EngineAnswer::Sat(mut candidate) => {
                #[allow(clippy::disallowed_methods, reason = "R B399")]
                let started = Instant::now();
                candidate
                    .reconstruct(&snapshot)
                    .map_err(FinalizeError::Artifact)?;
                let (values, answer_artifacts) = candidate.into_parts();
                let completed = complete_term_values(&snapshot, &values, control)
                    .map_err(|failure| finalizer_failure(failure, FinalizeError::Model))?;
                let certified = match check_qf_uf(&snapshot, completed, control) {
                    Ok(Certification::Certified(candidate)) => candidate,
                    Ok(Certification::Incomplete(_)) => {
                        return Ok(ResultKind::Unknown(UnknownReason::IncompleteReasoning))
                    }
                    Err(CertifierFailure::Stopped(reason)) => {
                        return Err(ProducerFailure::Stopped(reason))
                    }
                    Err(CertifierFailure::Rejected(error)) => {
                        return Err(FinalizeError::Certification(error).into())
                    }
                };
                let model = FiniteModel::from_certified(snapshot, certified, control)
                    .map_err(|failure| finalizer_failure(failure, FinalizeError::Model))?;
                stats.validate_time = started.elapsed();
                Ok(ResultKind::Sat(Box::new(BuiltModel::with_artifacts(
                    model,
                    answer_artifacts,
                ))))
            }
        }
    }

    #[cfg(all(test, feature = "proofs"))]
    fn propose_ready(
        snapshot: QuerySnapshot,
        control: &CheckControl,
        limits: SearchLimits,
    ) -> Result<ResultKind, ProducerFailure<FinalizeError>> {
        Self::propose_ready_inner(
            snapshot,
            control,
            limits,
            None,
            |_| None,
            #[cfg(test)]
            true,
            #[cfg(test)]
            None,
        )
        .map(|(kind, _)| kind)
    }

    #[cfg(feature = "proofs")]
    fn propose_ready_inner(
        snapshot: QuerySnapshot,
        control: &CheckControl,
        limits: SearchLimits,
        retained: Option<(Search, &Session)>,
        mut before_terminal: impl FnMut(&OwnedTerminal) -> Option<OwnedTerminal>,
        #[cfg(test)] reduction_enabled: bool,
        #[cfg(test)] restart_quota: Option<usize>,
    ) -> Result<(ResultKind, Search), ProducerFailure<FinalizeError>> {
        let encoding = Encoding::from_snapshot_controlled(snapshot.clone(), control)
            .map_err(|failure| finalizer_failure(failure, FinalizeError::Encoding))?;
        let checked = Arc::new(
            check_controlled(encoding, &snapshot, control)
                .map_err(|failure| finalizer_failure(failure, FinalizeError::EncodingCheck))?,
        );
        if !checked.encoding().snapshot().same_capture(&snapshot) {
            return Err(ProducerFailure::Invalid(FinalizeError::WrongCapture));
        }
        let mut search = match retained {
            Some((prior, session)) => match prior
                .into_rebound_controlled(session, &checked, limits, control)
            {
                Ok(search) => search,
                Err(ProducerFailure::Stopped(reason)) => {
                    return Err(ProducerFailure::Stopped(reason))
                }
                Err(ProducerFailure::Invalid(_)) => {
                    Search::new_controlled_after_rebind_rejection(&checked, &[], limits, control)
                        .map_err(|failure| {
                            finalizer_failure(failure, |error| {
                                FinalizeError::Search(TheorySearchError::Search(error))
                            })
                        })?
                }
            },
            None => Search::new_controlled(&checked, &[], limits, control).map_err(|failure| {
                finalizer_failure(failure, |error| {
                    FinalizeError::Search(TheorySearchError::Search(error))
                })
            })?,
        };
        #[cfg(test)]
        {
            search.set_reduction_enabled(reduction_enabled);
            if let Some(quota) = restart_quota {
                search.set_restart_quota(quota);
            }
        }
        let outcome = search
            .run_owned_candidate()
            .map_err(|failure| finalizer_failure(failure, FinalizeError::Search))?;
        let kind = Self::propose_proof_outcome(&snapshot, control, outcome, &mut before_terminal)?;
        Ok((kind, search.into_search().expect("completed worker")))
    }

    #[cfg(feature = "proofs")]
    fn propose_proof_outcome(
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        outcome: SearchOutcome<crate::model_candidate::SmtCandidate>,
        before_terminal: &mut impl FnMut(&OwnedTerminal) -> Option<OwnedTerminal>,
    ) -> Result<ResultKind, ProducerFailure<FinalizeError>> {
        let kind = match outcome {
            SearchOutcome::Candidate(candidate) => {
                let model = FiniteModel::from_candidate_controlled(candidate, control)
                    .map_err(|failure| finalizer_failure(failure, FinalizeError::Model))?;
                if !model.snapshot().same_capture(snapshot) {
                    return Err(ProducerFailure::Invalid(FinalizeError::WrongCapture));
                }
                validate_original_roots_controlled(&model, control).map_err(|failure| {
                    finalizer_failure(failure, FinalizeError::OriginalEvaluation)
                })?;
                ResultKind::Sat(Box::new(BuiltModel::built(model)))
            }
            SearchOutcome::RootRefutation(root) => {
                let replacement = before_terminal(root.owned());
                Self::check_unsat_terminal(
                    replacement.as_ref().unwrap_or(root.owned()),
                    snapshot,
                    control,
                )?;
                ResultKind::RootUnsat(root)
            }
            SearchOutcome::ConditionalConflict(conflict) => {
                let owned = conflict
                    .owned()
                    .ok_or(ProducerFailure::Invalid(FinalizeError::WrongCapture))?;
                let replacement = before_terminal(owned);
                Self::check_unsat_terminal(
                    replacement.as_ref().unwrap_or(owned),
                    snapshot,
                    control,
                )?;
                ResultKind::ConditionalUnsat(conflict)
            }
            SearchOutcome::Incomplete(_) => ResultKind::Unknown(UnknownReason::IncompleteReasoning),
        };
        Ok(kind)
    }

    #[cfg(feature = "proofs")]
    fn check_unsat_terminal(
        owned: &OwnedTerminal,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<FinalizeError>> {
        if !owned.same_capture(snapshot) {
            return Err(ProducerFailure::Invalid(FinalizeError::WrongCapture));
        }
        if snapshot.config().proof_mode == ProofMode::Enabled {
            #[cfg(feature = "proofs")]
            return owned
                .check_original_unsat_controlled(control)
                .map(|_| ())
                .map_err(|failure| finalizer_failure(failure, FinalizeError::Terminal));
            #[cfg(not(feature = "proofs"))]
            return Err(ProducerFailure::Invalid(
                FinalizeError::OriginalProofUnavailable,
            ));
        }
        owned
            .check_controlled(control)
            .map_err(|failure| finalizer_failure(failure, FinalizeError::Terminal))
    }

    fn commit_result(
        &mut self,
        tag: ResultTag,
        proposal: ProposedResult,
        stats: CheckStats,
    ) -> CheckStatus {
        debug_assert_eq!(tag.owner, self.context.identity());
        debug_assert_eq!(tag.generation, self.query_generation);
        debug_assert_eq!(tag.mutation_epoch, self.mutation_epoch);
        let status = proposal.kind.status();
        #[cfg(not(feature = "certify"))]
        if matches!(proposal.kind, ResultKind::TrustedUnsat(_))
            && !tag.has_assumptions
            && self.unsat_depth.is_none()
        {
            self.unsat_depth = self
                .scopes
                .iter()
                .rposition(|scope| !scope.assertions.is_empty());
            self.unsat_scope = self
                .unsat_depth
                .map(|depth| self.scopes[depth].identity.clone());
        }
        #[cfg(test)]
        {
            self.result_commits += 1;
        }
        let result = Some(CommittedResult {
            tag,
            kind: proposal.kind,
            stats,
        });
        #[cfg(feature = "proofs")]
        {
            (self.current_result, self.cached_search) =
                (result, proposal.search.map(|search| *search));
        }
        #[cfg(not(feature = "proofs"))]
        {
            self.current_result = result;
        }
        status
    }

    fn textual_assumption(&self, source: &ElaboratedTerm) -> Result<Assumption, SessionError> {
        let (name, negated) = source
            .assumption_symbol()
            .ok_or(SessionError::InvalidTextualAssumption)?;
        match self.function_symbol(name) {
            Some(FunctionSymbol::Declaration(declaration)) => {
                let view = self.declaration(declaration)?;
                if !view.arguments.is_empty() || view.result != self.bool_sort() {
                    return Err(SessionError::InvalidTextualAssumption);
                }
            }
            Some(FunctionSymbol::Definition(id)) => {
                let definition = self.definition(id)?;
                if !definition.parameters.is_empty() || definition.result != self.bool_sort() {
                    return Err(SessionError::InvalidTextualAssumption);
                }
            }
            None => return Err(SessionError::InvalidTextualAssumption),
        }
        let atom = if negated {
            let view = self.term(source.term)?;
            if view.operator != Operator::Not {
                return Err(SessionError::InvalidTextualAssumption);
            }
            let child = view
                .arguments()
                .next()
                .ok_or(SessionError::InvalidTextualAssumption)?;
            child
        } else {
            source.term
        };
        if self.term_sort(atom)? != self.bool_sort() {
            return Err(SessionError::InvalidTextualAssumption);
        }
        Ok(Assumption {
            term: source.term,
            atom,
            negated,
        })
    }

    /// Rejects a query from another session or a superseded generation.
    pub fn ensure_current_query(&self, query: &QuerySnapshot) -> Result<(), SessionError> {
        if query.owner() != self.context.identity() {
            return Err(SessionError::ForeignQuery);
        }
        if query.generation() != self.query_generation
            || query.mutation_epoch() != self.mutation_epoch
        {
            return Err(SessionError::StaleQuery);
        }
        Ok(())
    }

    pub(crate) fn ensure_current_model_query(
        &self,
        query: &QuerySnapshot,
    ) -> Result<(), SessionError> {
        if self
            .current_model()
            .is_some_and(|model| model.snapshot().same_capture(query))
        {
            Ok(())
        } else {
            self.ensure_current_query(query)
        }
    }

    /// Rejects a prepared check from another session or superseded admission.
    pub fn ensure_current_prepared_check(
        &self,
        prepared: &PreparedCheck,
    ) -> Result<(), SessionError> {
        if prepared.admission.owner != self.context.identity() {
            return Err(SessionError::ForeignQuery);
        }
        if prepared.admission.generation != self.query_generation
            || prepared.admission.mutation_epoch != self.mutation_epoch
        {
            return Err(SessionError::StaleQuery);
        }
        if let Some(snapshot) = prepared.snapshot() {
            if snapshot.owner() != prepared.admission.owner
                || snapshot.generation() != prepared.admission.generation
                || snapshot.mutation_epoch() != prepared.admission.mutation_epoch
            {
                return Err(SessionError::StaleQuery);
            }
        }
        Ok(())
    }

    /// Clears assertions, scopes, and all local declarations without resetting handles.
    pub fn reset_assertions(&mut self) -> Result<(), SessionError> {
        self.next_scope
            .checked_add(1)
            .ok_or(SessionError::ScopeOverflow)?;
        let generation = self.next_query_generation()?;
        self.clear_assertion_environment()?;
        self.clear_live_term_cache();
        self.commit_mutation(generation);
        Ok(())
    }

    /// Resets declarations, terms, assertions, handles, and default configuration.
    pub fn reset(&mut self) -> Result<(), SessionError> {
        self.reset_with_config(SessionConfig::default())
    }

    /// Fully resets a session and selects configuration for its next lifetime.
    pub fn reset_with_config(&mut self, config: SessionConfig) -> Result<(), SessionError> {
        Self::validate_config(config)?;
        self.next_scope
            .checked_add(1)
            .ok_or(SessionError::ScopeOverflow)?;
        let generation = self.next_query_generation()?;
        self.context.reset()?;
        self.array_state = array::ArrayState::default();
        self.ir = Arc::new(RwLock::new(
            IrArena::try_new(self.context.bool_sort()).map_err(|_| {
                SessionError::Term(TermError::IdentityExhausted(IdentityKind::Context))
            })?,
        ));
        self.clear_assertion_environment()?;
        self.clear_live_term_cache();
        self.config = config;
        self.native_uf_source = false;
        self.fp_array_lowering = false;
        self.produce_unsat_cores = false;
        self.backend_health = BackendHealth::Ready;
        self.memory_shed = false;
        self.memory_rebuild_failed = false;
        self.bit_vector_checked = false;
        self.commit_mutation(generation);
        Ok(())
    }

    fn clear_assertion_environment(&mut self) -> Result<(), SessionError> {
        let id = self.next_scope;
        self.next_scope = id.checked_add(1).ok_or(SessionError::ScopeOverflow)?;
        for scope in &self.scopes {
            scope.identity.retire();
        }
        #[cfg(not(feature = "certify"))]
        {
            self.unsat_depth = None;
            self.unsat_scope = None;
        }
        self.scopes.clear();
        self.scopes
            .push(Scope::new(crate::query::ScopeIdentity::new(
                self.context.identity(),
                id,
                None,
            )));
        self.assertion_names.clear();
        self.sort_names.clear();
        self.sort_names
            .insert(String::from("Bool"), self.context.bool_sort());
        self.function_names.clear();
        self.active_sorts.clear();
        self.active_sorts.insert(self.context.bool_sort());
        if self.config.logic.is_bit_vector() {
            self.active_sorts.extend(self.context.bit_vector_sorts());
        }
        self.active_declarations.clear();
        self.active_definitions.clear();
        self.definitions.clear();
        Ok(())
    }

    /// Reports diagnostic counts by scanning retained terms once.
    pub fn stats(&self) -> SessionStats {
        let storage = self.context.storage_stats();
        let active_assertions = self.assertions().count();
        let mut visible_terms = HashSet::new();
        // Context appends a parent only after its children exist.
        for term in self.context.terms() {
            let view = self.context.term(term).expect("enumerated term");
            let symbols_visible = self.active_sorts.contains(&view.sort)
                && match view.operator {
                    Operator::Apply(declaration) => self.active_declarations.contains(declaration),
                    _ => true,
                };
            if symbols_visible
                && view
                    .arguments()
                    .all(|argument| visible_terms.contains(&argument))
            {
                visible_terms.insert(term);
            }
        }
        SessionStats {
            scopes: self.scopes.len(),
            active_sorts: self.active_sorts.len(),
            active_declarations: self.active_declarations.len(),
            active_definitions: self.active_definitions.len(),
            active_assertions,
            visible_terms: visible_terms.len(),
            retired_sorts: storage.live_sorts - self.active_sorts.len(),
            retired_declarations: storage.live_declarations - self.active_declarations.len(),
            retired_definitions: self.next_definition - self.active_definitions.len() as u64,
            retired_assertions: self.next_assertion - active_assertions as u64,
            retired_terms: storage.live_terms - visible_terms.len(),
            storage,
        }
    }

    fn validate_sort(&self, sort: Sort) -> Result<(), SessionError> {
        self.context.sort_name(sort)?;
        if !self.all_symbols_active() && !self.active_sorts.contains(&sort) {
            return Err(SessionError::RetiredSort);
        }
        Ok(())
    }

    #[inline]
    fn validate_declaration(&self, declaration: Declaration) -> Result<(), SessionError> {
        if self.all_symbols_active() {
            return Ok(self.context.check_declaration(declaration)?);
        }
        let view = self.context.declaration(declaration)?;
        if !self.active_declarations.contains(declaration) {
            return Err(SessionError::RetiredDeclaration);
        }
        for &sort in view.arguments {
            self.validate_sort(sort)?;
        }
        self.validate_sort(view.result)
    }

    #[inline]
    fn validate_term(&self, term: Term) -> Result<Sort, SessionError> {
        let sort = self.context.term_sort(term)?;
        if self.all_symbols_active() {
            return Ok(sort);
        }
        let cache = self.live_term_cache.read().expect("live term cache lock");
        let index = term.identity_key().3 as usize;
        if cache.get(index).copied().flatten() == Some(term) {
            return Ok(sort);
        }
        drop(cache);
        self.walk_live_term(term, true, |_, _| {})
    }

    /// Validates a live root once and returns its reachable ground-term graph.
    pub fn live_term_support(
        &self,
        root: Term,
    ) -> Result<HashMap<Term, SnapshotTerm>, SessionError> {
        let mut support = HashMap::new();
        self.walk_live_term(root, false, |term, view| {
            support.insert(
                term,
                SnapshotTerm {
                    operator: view.operator,
                    sort: view.sort,
                    arguments: view.arguments().collect(),
                },
            );
        })?;
        Ok(support)
    }

    fn walk_live_term(
        &self,
        term: Term,
        skip_cached: bool,
        mut visit: impl FnMut(Term, &TermView<'_>),
    ) -> Result<Sort, SessionError> {
        let mut pending = vec![term];
        let mut visited = HashSet::new();
        let mut checked = Vec::new();
        let cache = skip_cached.then(|| self.live_term_cache.read().expect("live term cache lock"));
        while let Some(current) = pending.pop() {
            if !visited.insert(current) {
                continue;
            }
            let view = self.context.term(current)?;
            if cache.as_ref().is_some_and(|cache| {
                cache
                    .get(current.identity_key().3 as usize)
                    .copied()
                    .flatten()
                    == Some(current)
            }) {
                continue;
            }
            #[cfg(test)]
            if skip_cached {
                self.live_term_walk_visits.fetch_add(1, Ordering::Relaxed);
            }
            self.validate_sort(view.sort)?;
            if let Operator::Apply(declaration) = view.operator {
                self.validate_declaration(declaration)?;
            }
            pending.extend(view.arguments());
            visit(current, &view);
            checked.push(current);
        }
        let sort = self.context.term_sort(term)?;
        drop(cache);
        if !self.all_symbols_active() {
            self.cache_live_terms(&checked);
        }
        Ok(sort)
    }

    fn all_symbols_active(&self) -> bool {
        let storage = self.context.storage_stats();
        self.active_sorts.len() == storage.live_sorts
            && self.active_declarations.len() == storage.live_declarations
    }

    fn cache_live_terms(&self, terms: &[Term]) {
        let mut cache = self.live_term_cache.write().expect("live term cache lock");
        for &term in terms {
            let index = term.identity_key().3 as usize;
            if cache.len() <= index {
                cache.resize(index + 1, None);
            }
            cache[index] = Some(term);
        }
    }

    fn truncate_live_term_cache(&self, keep: usize) {
        let mut cache = self.live_term_cache.write().expect("live term cache lock");
        cache.truncate(keep);
        if cache.is_empty() {
            *cache = Vec::new();
        } else if cache.capacity() > cache.len().saturating_mul(4) {
            let target = cache.len().saturating_mul(2);
            cache.shrink_to(target);
        }
    }

    fn clear_live_term_cache(&self) {
        *self.live_term_cache.write().expect("live term cache lock") = Vec::new();
    }

    fn validate_config(config: SessionConfig) -> Result<(), SessionError> {
        if config.proof_mode == ProofMode::Enabled {
            if !matches!(config.logic, Logic::QfUf) {
                return Err(SessionError::UnsupportedProofLogic(config.logic));
            }
            if !cfg!(feature = "proofs") {
                return Err(SessionError::ProofsUnavailable);
            }
        }
        Ok(())
    }

    fn next_query_generation(&self) -> Result<u64, SessionError> {
        self.query_generation
            .checked_add(1)
            .ok_or(SessionError::QueryGenerationExhausted)
    }

    // Inlined into each mutation, the declaration path's grown body included.
    #[inline(always)]
    fn commit_mutation(&mut self, generation: u64) {
        self.query_generation = generation;
        self.mutation_epoch = generation;
        self.current_result = None;
        #[cfg(feature = "proofs")]
        {
            self.cached_search = None;
        }
    }

    fn assumption(&self, term: Term) -> Result<Assumption, SessionError> {
        let view = self.context.term(term)?;
        let (atom, negated) = if view.operator == Operator::Not {
            (view.arguments().next().expect("well-sorted negation"), true)
        } else {
            (term, false)
        };
        let atom_view = self.context.term(atom)?;
        if let Operator::Apply(declaration) = atom_view.operator {
            let symbol = self.context.declaration(declaration)?;
            // A Boolean bound variable is a nullary Boolean application too.
            if symbol.arguments.is_empty()
                && symbol.result == self.bool_sort()
                && self.context.quantified_operator(declaration).is_none()
            {
                return Ok(Assumption {
                    term,
                    atom,
                    negated,
                });
            }
        }
        Err(SessionError::InvalidAssumption(term))
    }
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

struct ModelRenderer<'a> {
    model: &'a FiniteModel,
    handle: ModelHandle,
    #[cfg(test)]
    fault_after: std::cell::Cell<Option<usize>>,
}

impl<'a> ModelRenderer<'a> {
    fn new(model: &'a FiniteModel, handle: ModelHandle) -> Self {
        Self {
            model,
            handle,
            #[cfg(test)]
            fault_after: std::cell::Cell::new(None),
        }
    }

    #[cfg(test)]
    fn render_checkpoint(&self) -> Result<(), ModelAccessError> {
        match self.fault_after.get() {
            Some(0) => Err(ModelAccessError::Internal),
            Some(remaining) => {
                self.fault_after.set(Some(remaining - 1));
                Ok(())
            }
            None => Ok(()),
        }
    }

    fn sort_text(&self, sort: Sort) -> Result<String, ModelAccessError> {
        let description = self
            .model
            .snapshot()
            .sort(sort)
            .ok_or(ModelAccessError::Internal)?;
        if let Some(width) = self.model.snapshot().bit_vector_width(sort) {
            return Ok(format!("(_ BitVec {width})"));
        }
        Ok(description
            .name
            .as_ref()
            .map_or_else(|| String::from("Bool"), |name| format!("|{name}|")))
    }

    fn value_text(&self, value: ModelValue) -> Result<String, ModelAccessError> {
        #[cfg(test)]
        self.render_checkpoint()?;
        if let Some(text) = self
            .model
            .bit_vector_text(value)
            .map_err(|_| ModelAccessError::Internal)?
        {
            return Ok(text);
        }
        for (sort_index, domain) in self.model.domains().iter().enumerate() {
            if let Some(value_index) = domain.values().iter().position(|&item| item == value) {
                if let Some(boolean) = value.as_bool() {
                    return Ok(boolean.to_string());
                }
                return Ok(format!(
                    "(as @m{}_{}_{}_{} {})",
                    self.handle.owner,
                    self.handle.generation,
                    sort_index,
                    value_index,
                    self.sort_text(domain.sort())?
                ));
            }
        }
        Err(ModelAccessError::UnknownAbstractValue)
    }

    fn abstract_value(&self, name: &str, sort: Sort) -> Result<ModelValue, ModelAccessError> {
        for (sort_index, domain) in self.model.domains().iter().enumerate() {
            for (value_index, &value) in domain.values().iter().enumerate() {
                let expected = format!(
                    "@m{}_{}_{}_{}",
                    self.handle.owner, self.handle.generation, sort_index, value_index
                );
                if name == expected {
                    return if domain.sort() == sort {
                        Ok(value)
                    } else {
                        Err(ModelAccessError::WrongValueSort)
                    };
                }
            }
        }
        Err(ModelAccessError::UnknownAbstractValue)
    }

    fn render_model(&self) -> Result<String, ModelAccessError> {
        let mut output = String::from("(");
        if self.model.is_quantified_finite() {
            for domain in self.model.domains() {
                let sort = self.sort_text(domain.sort())?;
                output.push_str(&format!(
                    "\n  ; cardinality of {sort} is {}",
                    domain.values().len()
                ));
                output.push_str("\n  ; representatives:");
                for &value in domain.values() {
                    output.push(' ');
                    output.push_str(&self.value_text(value)?);
                }
            }
        }
        for (declaration, signature) in self.model.snapshot().live_declarations() {
            // Array roles are not printed; an array constant prints its own value.
            if self.model.is_array_role(declaration) {
                continue;
            }
            if let Some((sort, value)) = self
                .model
                .array_constant_text(declaration, signature.result)
                .map_err(|_| ModelAccessError::Internal)?
                .filter(|_| signature.arguments.is_empty())
            {
                output.push_str(&format!(
                    "\n  (define-fun |{}| () {sort} {value})",
                    signature.name
                ));
                continue;
            }
            let table = self
                .model
                .interpretations()
                .iter()
                .find(|table| table.declaration() == declaration)
                .ok_or(ModelAccessError::Internal)?;
            output.push_str("\n  (define-fun ");
            output.push_str(&format!("|{}| (", signature.name));
            for (index, &sort) in table.arguments().iter().enumerate() {
                if index > 0 {
                    output.push(' ');
                }
                output.push_str(&format!("(x!{index} {})", self.sort_text(sort)?));
            }
            output.push_str(") ");
            output.push_str(&self.sort_text(table.result())?);
            output.push(' ');
            if table.arguments().is_empty() {
                output.push_str(
                    &self.value_text(
                        self.model
                            .apply(declaration, &[])
                            .map_err(|_| ModelAccessError::Internal)?,
                    )?,
                );
            } else {
                let mut body = self.value_text(table.default())?;
                for (arguments, result) in table.rows().iter().rev() {
                    let conditions = arguments
                        .iter()
                        .enumerate()
                        .map(|(index, &argument)| {
                            Ok(format!("(= x!{index} {})", self.value_text(argument)?))
                        })
                        .collect::<Result<Vec<String>, ModelAccessError>>()?;
                    let condition = if conditions.len() == 1 {
                        conditions[0].clone()
                    } else {
                        format!("(and {})", conditions.join(" "))
                    };
                    body = format!("(ite {condition} {} {body})", self.value_text(*result)?);
                }
                output.push_str(&body);
            }
            output.push(')');
            #[cfg(test)]
            self.render_checkpoint()?;
        }
        output.push_str("\n)");
        Ok(output)
    }
}

trait ReadbackValue: Copy {
    fn sort(self) -> Sort;
}

impl ReadbackValue for ModelValue {
    fn sort(self) -> Sort {
        self.sort()
    }
}

trait ReadbackBackend {
    type Value: ReadbackValue;
    fn boolean(&self, value: bool) -> Result<Self::Value, ModelAccessError>;
    fn abstract_value(&self, name: &str, sort: Sort) -> Result<Self::Value, ModelAccessError>;
    fn eval_operator(
        &self,
        operator: Operator,
        sort: Sort,
        args: &[Self::Value],
    ) -> Result<Self::Value, ModelAccessError>;
    fn array_symbol(
        &self,
        _name: &str,
        _args: &[Self::Value],
    ) -> Option<Result<Self::Value, ModelAccessError>> {
        None
    }
    fn const_array(
        &self,
        _sort: Sort,
        _value: Self::Value,
    ) -> Result<Self::Value, ModelAccessError> {
        Err(ModelAccessError::InvalidValueTerm)
    }
}

impl ReadbackBackend for ModelRenderer<'_> {
    type Value = ModelValue;
    fn boolean(&self, value: bool) -> Result<Self::Value, ModelAccessError> {
        Ok(self.model.boolean(value))
    }
    fn abstract_value(&self, name: &str, sort: Sort) -> Result<Self::Value, ModelAccessError> {
        self.abstract_value(name, sort)
    }
    fn eval_operator(
        &self,
        operator: Operator,
        sort: Sort,
        args: &[Self::Value],
    ) -> Result<Self::Value, ModelAccessError> {
        evaluate_value_operator(self.model, operator, sort, args, None, None).map_err(|error| {
            match error {
                ProducerFailure::Invalid(ModelEvalError::Model(
                    ModelError::UnknownDeclaration(_),
                )) => ModelAccessError::Internal,
                _ => ModelAccessError::InvalidValueTerm,
            }
        })
    }
}

struct ReadbackEvaluator<'a, R: ReadbackBackend> {
    session: &'a Session,
    renderer: &'a R,
    bindings: Vec<HashMap<String, R::Value>>,
    expanded_nodes: usize,
}

enum ReadbackFrame<'a, V> {
    Visit(&'a SExpr, usize),
    Apply(&'a str, usize),
    ConstArray(Sort),
    Let(ReadbackLet<'a, V>),
    LeaveLet,
}

struct ReadbackLet<'a, V> {
    bindings: &'a [SExpr],
    body: &'a SExpr,
    index: usize,
    scope: HashMap<String, V>,
    depth: usize,
    pending_name: Option<&'a str>,
}

struct DefinitionReadbackFrame<V> {
    definition: Arc<Definition>,
    arguments: Vec<V>,
    values: Vec<V>,
    next: usize,
}

impl<'a, R: ReadbackBackend> ReadbackEvaluator<'a, R> {
    fn new(session: &'a Session, renderer: &'a R) -> Self {
        Self {
            session,
            renderer,
            bindings: Vec::new(),
            expanded_nodes: 0,
        }
    }

    fn evaluate(&mut self, form: &SExpr) -> Result<R::Value, ModelAccessError> {
        let mut pending = vec![ReadbackFrame::Visit(form, 0)];
        let mut values = Vec::new();
        let mut visited = 0;
        while let Some(frame) = pending.pop() {
            match frame {
                ReadbackFrame::Visit(form, depth) => {
                    if depth > crate::elaboration::MAX_EXPANDED_NODES
                        || visited >= crate::elaboration::MAX_EXPANDED_NODES
                    {
                        return Err(ModelAccessError::InvalidValueTerm);
                    }
                    visited += 1;
                    match &form.kind {
                        SExprKind::Atom(token) => {
                            values.push(self.eval_atom(token)?);
                        }
                        SExprKind::List(items) => {
                            if self.queue_const_array(items, depth, &mut pending)? {
                                continue;
                            }
                            let Some(SExpr {
                                kind: SExprKind::Atom(head),
                                ..
                            }) = items.first()
                            else {
                                return Err(ModelAccessError::InvalidValueTerm);
                            };
                            if head.kind == TokenKind::Reserved && head.text == "as" {
                                values.push(self.eval_abstract(items)?);
                            } else if head.kind == TokenKind::Reserved && head.text == "let" {
                                if items.len() != 3 {
                                    return Err(ModelAccessError::InvalidValueTerm);
                                }
                                let SExprKind::List(bindings) = &items[1].kind else {
                                    return Err(ModelAccessError::InvalidValueTerm);
                                };
                                if bindings.is_empty()
                                    || bindings.len() > crate::elaboration::MAX_EXPANDED_NODES
                                {
                                    return Err(ModelAccessError::InvalidValueTerm);
                                }
                                pending.push(ReadbackFrame::Let(ReadbackLet {
                                    bindings,
                                    body: &items[2],
                                    index: 0,
                                    scope: HashMap::new(),
                                    depth,
                                    pending_name: None,
                                }));
                            } else {
                                if !matches!(
                                    head.kind,
                                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                                ) || items.len() < 2
                                    || self
                                        .bindings
                                        .iter()
                                        .rev()
                                        .any(|scope| scope.contains_key(&head.text))
                                {
                                    return Err(ModelAccessError::InvalidValueTerm);
                                }
                                pending.push(ReadbackFrame::Apply(&head.text, items.len() - 1));
                                for item in items[1..].iter().rev() {
                                    pending.push(ReadbackFrame::Visit(item, depth + 1));
                                }
                            }
                        }
                    }
                }
                ReadbackFrame::Apply(name, arity) => {
                    let arguments = values.split_off(values.len() - arity);
                    values.push(self.eval_symbol(name, &arguments)?);
                }
                ReadbackFrame::ConstArray(sort) => {
                    self.apply_const_array(sort, &mut values)?;
                }
                ReadbackFrame::Let(frame) => {
                    self.advance_let(frame, &mut pending, &mut values)?;
                }
                ReadbackFrame::LeaveLet => {
                    self.bindings.pop();
                }
            }
        }
        values
            .pop()
            .filter(|_| values.is_empty())
            .ok_or(ModelAccessError::InvalidValueTerm)
    }

    fn advance_let<'f>(
        &mut self,
        mut frame: ReadbackLet<'f, R::Value>,
        pending: &mut Vec<ReadbackFrame<'f, R::Value>>,
        values: &mut Vec<R::Value>,
    ) -> Result<(), ModelAccessError> {
        if let Some(name) = frame.pending_name {
            let value = values.pop().ok_or(ModelAccessError::InvalidValueTerm)?;
            if frame.scope.insert(name.to_owned(), value).is_some() {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            frame.index += 1;
        }
        if frame.index == frame.bindings.len() {
            self.bindings.push(frame.scope);
            pending.push(ReadbackFrame::LeaveLet);
            pending.push(ReadbackFrame::Visit(frame.body, frame.depth + 1));
        } else {
            let SExprKind::List(pair) = &frame.bindings[frame.index].kind else {
                return Err(ModelAccessError::InvalidValueTerm);
            };
            if pair.len() != 2 {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            let SExprKind::Atom(name) = &pair[0].kind else {
                return Err(ModelAccessError::InvalidValueTerm);
            };
            if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            let depth = frame.depth;
            frame.pending_name = Some(&name.text);
            pending.push(ReadbackFrame::Let(frame));
            pending.push(ReadbackFrame::Visit(&pair[1], depth + 1));
        }
        Ok(())
    }

    fn eval_atom(&mut self, token: &crate::reader::Token) -> Result<R::Value, ModelAccessError> {
        if !matches!(
            token.kind,
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        if let Some(value) = self
            .bindings
            .iter()
            .rev()
            .find_map(|scope| scope.get(&token.text))
        {
            return Ok(*value);
        }
        if token.text == "true" || token.text == "false" {
            return self.renderer.boolean(token.text == "true");
        }
        self.eval_symbol(&token.text, &[])
    }

    fn queue_const_array<'f>(
        &self,
        items: &'f [SExpr],
        depth: usize,
        pending: &mut Vec<ReadbackFrame<'f, R::Value>>,
    ) -> Result<bool, ModelAccessError> {
        if self.session.config.logic != Logic::QfAx
            || !matches!(
                items.first().map(|item| &item.kind),
                Some(SExprKind::List(_))
            )
        {
            return Ok(false);
        }
        if items.len() != 2 {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        let sort = self.const_array_sort(&items[0])?;
        pending.push(ReadbackFrame::ConstArray(sort));
        pending.push(ReadbackFrame::Visit(&items[1], depth + 1));
        Ok(true)
    }

    fn apply_const_array(
        &self,
        sort: Sort,
        values: &mut Vec<R::Value>,
    ) -> Result<(), ModelAccessError> {
        let value = values.pop().ok_or(ModelAccessError::InvalidValueTerm)?;
        values.push(self.renderer.const_array(sort, value)?);
        Ok(())
    }

    fn const_array_sort(&self, head: &SExpr) -> Result<Sort, ModelAccessError> {
        let SExprKind::List(items) = &head.kind else {
            return Err(ModelAccessError::InvalidValueTerm);
        };
        if items.len() != 3
            || !matches!(&items[0].kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "as")
            || !matches!(&items[1].kind, SExprKind::Atom(token) if token.text == "const" && matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol))
        {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        let SExprKind::List(sort) = &items[2].kind else {
            return Err(ModelAccessError::WrongValueSort);
        };
        if sort.len() != 3
            || !matches!(&sort[0].kind, SExprKind::Atom(token) if token.text == "Array" && matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol))
        {
            return Err(ModelAccessError::WrongValueSort);
        }
        let resolve = |form: &SExpr| match &form.kind {
            SExprKind::Atom(token)
                if matches!(
                    token.kind,
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) =>
            {
                self.session
                    .lookup_sort(&token.text)
                    .map_err(|_| ModelAccessError::WrongValueSort)
            }
            _ => Err(ModelAccessError::WrongValueSort),
        };
        let index = resolve(&sort[1])?;
        let element = resolve(&sort[2])?;
        self.session
            .array_roles()
            .find(|role| role.index == index && role.element == element)
            .map(|role| role.array)
            .ok_or(ModelAccessError::WrongValueSort)
    }

    fn eval_abstract(&self, items: &[SExpr]) -> Result<R::Value, ModelAccessError> {
        if items.len() != 3 {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        let (SExprKind::Atom(name), SExprKind::Atom(sort)) = (&items[1].kind, &items[2].kind)
        else {
            return Err(ModelAccessError::InvalidValueTerm);
        };
        if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
            || !name.text.starts_with('@')
            || !matches!(sort.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
        {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        let sort = self
            .session
            .lookup_sort(&sort.text)
            .map_err(|_| ModelAccessError::WrongValueSort)?;
        self.renderer.abstract_value(&name.text, sort)
    }

    fn eval_symbol(
        &mut self,
        name: &str,
        arguments: &[R::Value],
    ) -> Result<R::Value, ModelAccessError> {
        let core = match name {
            "not" => Some(Operator::Not),
            "and" => Some(Operator::And),
            "or" => Some(Operator::Or),
            "xor" => Some(Operator::Xor),
            "=>" => Some(Operator::Implies),
            "=" => Some(Operator::Equal),
            "distinct" => Some(Operator::Distinct),
            "ite" => Some(Operator::Ite),
            _ => None,
        };
        if let Some(operator) = core {
            return self.eval_core(operator, arguments);
        }
        if let Some(value) = self.renderer.array_symbol(name, arguments) {
            return value;
        }
        let symbol = self
            .session
            .function_symbol(name)
            .ok_or(ModelAccessError::InvalidValueTerm)?;
        match symbol {
            FunctionSymbol::Declaration(declaration) => {
                let view = self
                    .session
                    .declaration(declaration)
                    .map_err(ModelAccessError::Input)?;
                self.eval_operator(Operator::Apply(declaration), view.result, arguments)
            }
            FunctionSymbol::Definition(id) => self.eval_definition(id, arguments),
        }
    }

    fn eval_core(
        &self,
        operator: Operator,
        arguments: &[R::Value],
    ) -> Result<R::Value, ModelAccessError> {
        let bool_sort = self.session.bool_sort();
        let name = match operator {
            Operator::BoolConst(_) => return self.eval_operator(operator, bool_sort, arguments),
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Xor => "xor",
            Operator::Implies => "=>",
            Operator::Equal => "=",
            Operator::Distinct => "distinct",
            Operator::Ite => "ite",
            Operator::Apply(_) | Operator::BitVector(_) => {
                return Err(ModelAccessError::InvalidValueTerm)
            }
        };
        {
            let expected = crate::definition::core_arity(name).ok_or(ModelAccessError::Internal)?;
            let valid = match expected {
                crate::term::Arity::Exact(n) => arguments.len() == n,
                crate::term::Arity::AtLeast(n) => arguments.len() >= n,
            };
            if !valid {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            if matches!(
                operator,
                Operator::And | Operator::Or | Operator::Xor | Operator::Equal | Operator::Implies
            ) {
                if operator == Operator::Implies {
                    let mut result = *arguments.last().ok_or(ModelAccessError::InvalidValueTerm)?;
                    for &previous in arguments[..arguments.len() - 1].iter().rev() {
                        result = self.eval_operator(operator, bool_sort, &[previous, result])?;
                    }
                    return Ok(result);
                }
                let operands = if operator == Operator::Equal {
                    arguments
                        .windows(2)
                        .map(|pair| self.eval_operator(operator, bool_sort, pair))
                        .collect::<Result<Vec<_>, _>>()?
                } else {
                    arguments.to_vec()
                };
                let fold_operator = if operator == Operator::Equal {
                    Operator::And
                } else {
                    operator
                };
                let mut iter = operands.into_iter();
                let mut result = iter.next().ok_or(ModelAccessError::InvalidValueTerm)?;
                for next in iter {
                    result = self.eval_operator(fold_operator, bool_sort, &[result, next])?;
                }
                return Ok(result);
            }
            let sort = if operator == Operator::Ite {
                arguments[1].sort()
            } else {
                bool_sort
            };
            self.eval_operator(operator, sort, arguments)
        }
    }

    fn eval_operator(
        &self,
        operator: Operator,
        sort: Sort,
        args: &[R::Value],
    ) -> Result<R::Value, ModelAccessError> {
        self.renderer.eval_operator(operator, sort, args)
    }

    fn eval_definition(
        &mut self,
        id: DefinitionId,
        args: &[R::Value],
    ) -> Result<R::Value, ModelAccessError> {
        let mut frames = vec![self.definition_frame(id, args)?];
        loop {
            let frame = frames.last_mut().ok_or(ModelAccessError::Internal)?;
            if frame.next == frame.definition.template.nodes.len() {
                let value = frame
                    .values
                    .get(frame.definition.template.root)
                    .copied()
                    .ok_or(ModelAccessError::InvalidValueTerm)?;
                frames.pop();
                if let Some(parent) = frames.last_mut() {
                    let node = &parent.definition.template.nodes[parent.next - 1];
                    if value.sort() != node.sort {
                        return Err(ModelAccessError::WrongValueSort);
                    }
                    parent.values.push(value);
                    continue;
                }
                return Ok(value);
            }
            if self.expanded_nodes >= crate::elaboration::MAX_EXPANDED_NODES {
                return Err(ModelAccessError::InvalidValueTerm);
            }
            self.expanded_nodes += 1;
            let node = &frame.definition.template.nodes[frame.next];
            frame.next += 1;
            let inputs = node
                .arguments
                .iter()
                .map(|&index| {
                    frame
                        .values
                        .get(index)
                        .copied()
                        .ok_or(ModelAccessError::InvalidValueTerm)
                })
                .collect::<Result<Vec<R::Value>, _>>()?;
            let value = match node.operator {
                TemplateOperator::Parameter(index) => *frame
                    .arguments
                    .get(index)
                    .ok_or(ModelAccessError::InvalidValueTerm)?,
                TemplateOperator::Binding(_) | TemplateOperator::Alias => {
                    *inputs.first().ok_or(ModelAccessError::InvalidValueTerm)?
                }
                TemplateOperator::Core(operator) => self.eval_core(operator, &inputs)?,
                TemplateOperator::Quantified(_) | TemplateOperator::Shift(_) => {
                    return Err(ModelAccessError::InvalidValueTerm)
                }
                TemplateOperator::Declaration(declaration) => {
                    self.eval_operator(Operator::Apply(declaration), node.sort, &inputs)?
                }
                TemplateOperator::Definition(nested) => {
                    if frames.len() >= crate::elaboration::MAX_EXPANSION_DEPTH {
                        return Err(ModelAccessError::InvalidValueTerm);
                    }
                    frames.push(self.definition_frame(nested, &inputs)?);
                    continue;
                }
            };
            if value.sort() != node.sort {
                return Err(ModelAccessError::WrongValueSort);
            }
            frame.values.push(value);
        }
    }

    fn definition_frame(
        &self,
        id: DefinitionId,
        args: &[R::Value],
    ) -> Result<DefinitionReadbackFrame<R::Value>, ModelAccessError> {
        let definition = self
            .session
            .definition(id)
            .map_err(ModelAccessError::Input)?;
        if definition.parameters.len() != args.len()
            || definition
                .parameters
                .iter()
                .zip(args)
                .any(|(parameter, value)| parameter.sort != value.sort())
        {
            return Err(ModelAccessError::InvalidValueTerm);
        }
        let capacity = definition.template.nodes.len();
        Ok(DefinitionReadbackFrame {
            definition,
            arguments: args.to_vec(),
            values: Vec::with_capacity(capacity),
            next: 0,
        })
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn allocation_quantified_admission_withholds_current_scope() {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::Aufbv,
            ..SessionConfig::default()
        })
        .unwrap();
        session.push(1).unwrap();
        let truth = session.bool_const(true).unwrap();
        let body = session
            .construct(Operator::And, &vec![truth; 4096])
            .unwrap();
        let root = session.forall(session.bool_sort(), body).unwrap();
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            session.assert(root, None)
        });
        assert!(result.is_ok());
        assert_eq!(session.assertions().count(), 0);
        assert_eq!(session.next_assertion, 1);
        let expected = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory,
        )));
        for _ in 0..2 {
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                expected
            );
        }
        session.pop(1).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
    #[path = "certify_tests.rs"]
    mod certify_tests;
    #[path = "finite_model_tests.rs"]
    mod finite_model_tests;
    #[path = "monotone_unsat_sequence_tests.rs"]
    mod monotone_unsat_sequence_tests;
    #[path = "monotone_unsat_tests.rs"]
    mod monotone_unsat_tests;
    #[path = "orbit_clause_verify_tests.rs"]
    mod orbit_clause_verify_tests;
    #[path = "orbit_normal_verify_tests.rs"]
    mod orbit_normal_verify_tests;
    #[path = "quantified_mixed_tests.rs"]
    mod quantified_mixed_tests;
    #[path = "quantified_tests.rs"]
    mod quantified_tests;
    #[path = "unsat_evidence_tests.rs"]
    mod unsat_evidence_tests;

    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::command::execute;
    use crate::query::CancellationToken;
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::term::Arity;

    #[test]
    fn a_core_session_bounds_its_first_bit_vector_elimination_and_skips_later_ones() {
        let mut session = Session::new();
        assert_eq!(session.bit_vector_elimination(), Elimination::Run);
        session.set_produce_unsat_cores(true).unwrap();
        assert_eq!(session.bit_vector_elimination(), Elimination::Bounded);
        session.bit_vector_checked = true;
        assert_eq!(session.bit_vector_elimination(), Elimination::Skip);
    }

    fn named_core_session(config: SessionConfig) -> Session {
        let mut session = Session::try_with_config(config).unwrap();
        session.set_produce_unsat_cores(true).unwrap();
        let falsity = session.bool_const(false).unwrap();
        session
            .assert(falsity, Some("contradiction".to_owned()))
            .unwrap();
        session
    }

    fn named_core_configs() -> Vec<SessionConfig> {
        let configs = vec![SessionConfig::default()];
        #[cfg(feature = "proofs")]
        {
            let mut configs = configs;
            configs.push(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            });
            configs
        }
        #[cfg(not(feature = "proofs"))]
        configs
    }

    fn panic_recovery_originals(config: SessionConfig) -> Session {
        let mut session = Session::try_with_config(config).unwrap();
        session.set_produce_unsat_cores(true).unwrap();
        let script = "(declare-sort U 0)(declare-const a U)(declare-fun f (U) U)\
            (declare-const p Bool)(define-fun q () Bool (not p))\
            (assert (! (= (f a) a) :named equation))\
            (push 1)(declare-const inner U)(assert (! p :named positive))\
            (push 1)(declare-const retired U)(assert (! true :named retired-assertion))(pop 1)\
            (push 1)(assert (! (or q false) :named negative))";
        let mut reader = SExprReader::new("panic-recovery.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            assert!(matches!(
                execute(&mut session, form, CheckLimits::default())
                    .unwrap()
                    .kind,
                crate::command::CommandOutcomeKind::Applied(_)
            ));
        }
        session
    }

    #[test]
    fn memory_stop_sheds_before_commit_and_recaptures_exact_originals() {
        for config in named_core_configs() {
            let mut session = panic_recovery_originals(config);
            let mut fresh = panic_recovery_originals(config);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unsat
            );
            assert_eq!(
                fresh.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unsat
            );
            assert!(session.lower_scratch.retained_capacity() > 0);
            session.live_term_cache.write().unwrap().reserve(4096);
            assert!(session.function_names.cache.slots.capacity() > 0);
            let disposed = Arc::new(std::sync::atomic::AtomicBool::new(false));
            struct Retired(Arc<std::sync::atomic::AtomicBool>);
            impl Drop for Retired {
                fn drop(&mut self) {
                    self.0.store(true, Ordering::Release);
                }
            }
            crate::check_control::defer_drop(Retired(Arc::clone(&disposed)));
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let originals = recovery_durable_state(&session);
            fresh.prepare_query(&[], CheckLimits::default()).unwrap();
            let commits = session.result_commits;
            assert_eq!(
                session
                    .finalize_prepared_check_with_hook(
                        prepared,
                        #[cfg(feature = "proofs")]
                        finalizer_limits(),
                        |control| {
                            let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
                        },
                    )
                    .unwrap(),
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory
                )))
            );
            assert!(disposed.load(Ordering::Acquire));
            assert_eq!(session.result_commits, commits + 1);
            assert_eq!(session.live_term_cache.read().unwrap().capacity(), 0);
            assert_eq!(session.function_names.cache.slots.capacity(), 0);
            assert_eq!(session.lower_scratch.retained_capacity(), 0);
            #[cfg(feature = "proofs")]
            assert!(session.cached_search.is_none());
            assert!(session.memory_shed);
            assert_eq!(recovery_durable_state(&session), originals);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                fresh.check(&[], CheckLimits::default()).unwrap()
            );
            assert!(!session.memory_shed);
            assert!(!session.competition_memory_rebuild_failed());
            session.pop(1).unwrap();
            fresh.pop(1).unwrap();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert_eq!(
                fresh.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert_eq!(
                recovery_durable_state(&session),
                recovery_durable_state(&fresh)
            );
        }
    }

    #[test]
    fn finalizer_sheds_late_memory_for_incomplete_and_certificate_veto() {
        for rejected in [false, true] {
            let mut session = Session::new();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            session.live_term_cache.write().unwrap().reserve(1024);
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let tag = prepared.admission.result_tag();
            drop(prepared);
            let control = CheckControl::new(&CheckLimits::default());
            let decision = if rejected {
                FinalDecision::CertificateRejected
            } else {
                FinalDecision::Proposed(ProposedResult::new(ResultKind::Unknown(
                    UnknownReason::IncompleteReasoning,
                )))
            };
            let status = session
                .finalize_decision(
                    tag,
                    Some(&control),
                    CheckStats::default(),
                    Instant::now(),
                    Ok(decision),
                    |control| {
                        let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
                    },
                )
                .unwrap();
            assert_eq!(
                status,
                CheckStatus::Unknown(if rejected {
                    UnknownReason::CertificateRejected
                } else {
                    UnknownReason::Stopped(StopReason::ResourceExhausted(
                        crate::check_control::ResourceKind::Memory,
                    ))
                })
            );
            assert!(session.memory_shed);
            assert_eq!(session.live_term_cache.read().unwrap().capacity(), 0);
            assert!(session.current_model_handle().is_none());
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
        }
    }

    fn recovery_durable_state(session: &Session) -> Vec<String> {
        let sort_key = |sort| format!("{:?}", session.context.sort_descriptor(sort).unwrap());
        let term_key = |term: Term| {
            let (_, generation, incarnation, index) = term.identity_key();
            (generation, incarnation, index)
        };
        let operator_key = |operator| match operator {
            Operator::Apply(declaration) => format!("Apply({})", declaration.index()),
            other => format!("{other:?}"),
        };
        let assertion_key = |assertion: &Assertion| {
            format!(
                "{:?}",
                (
                    assertion.id.index(),
                    term_key(assertion.term),
                    &assertion.original_name,
                    assertion.source().map(|source| &source.original),
                )
            )
        };
        let mut state = vec![
            format!(
                "options {:?} {}",
                session.config, session.produce_unsat_cores
            ),
            format!(
                "counters {:?}",
                (
                    session.query_generation,
                    session.mutation_epoch,
                    session.next_scope,
                    session.next_assertion,
                    session.next_definition
                )
            ),
            format!("storage {:?}", session.context.storage_stats()),
            format!(
                "declaration liveness {:?} {}",
                session.active_declarations.flags, session.active_declarations.len
            ),
            format!(
                "health {}",
                match session.backend_health {
                    BackendHealth::Ready => "ready",
                    BackendHealth::Rebuild => "rebuild",
                    BackendHealth::Unusable(_) => "unusable",
                }
            ),
        ];
        for (name, &sort) in &session.sort_names {
            state.push(format!("sort {name} {}", sort_key(sort)));
        }
        for &sort in &session.active_sorts {
            state.push(format!("active sort {}", sort_key(sort)));
        }
        for (&id, definition) in &session.definitions {
            let nodes = definition
                .template
                .nodes
                .iter()
                .map(|node| {
                    let operator = match node.operator {
                        TemplateOperator::Declaration(declaration) => {
                            format!("Declaration({})", declaration.index())
                        }
                        TemplateOperator::Definition(id) => format!("Definition({})", id.index),
                        TemplateOperator::Core(operator) => operator_key(operator),
                        other => format!("{other:?}"),
                    };
                    (&node.source, sort_key(node.sort), operator, &node.arguments)
                })
                .collect::<Vec<_>>();
            let parameters = definition
                .parameters
                .iter()
                .map(|parameter| (&parameter.name, &parameter.source, sort_key(parameter.sort)))
                .collect::<Vec<_>>();
            state.push(format!(
                "definition {:?}",
                (
                    id.index,
                    &definition.name,
                    &definition.name_source,
                    &definition.original,
                    parameters,
                    sort_key(definition.result),
                    nodes,
                    &definition.template.bindings,
                    definition.template.root
                )
            ));
        }
        for id in &session.active_definitions {
            state.push(format!("active definition {}", id.index));
        }
        for &symbol in &session.function_names.entries {
            let name = session.symbol_names().name(symbol);
            let binding = match session.function_symbol(name).unwrap() {
                FunctionSymbol::Declaration(declaration) => {
                    format!("declaration {}", declaration.index())
                }
                FunctionSymbol::Definition(id) => format!("definition {}", id.index),
            };
            state.push(format!("function {name} {binding}"));
        }
        for index in 0..session.context.storage_stats().live_declarations {
            let view = session
                .context
                .declaration(session.context.declaration_at(index as u32))
                .unwrap();
            let arguments = view
                .arguments
                .iter()
                .copied()
                .map(&sort_key)
                .collect::<Vec<_>>();
            state.push(format!(
                "declaration {index} {:?}",
                (view.name, arguments, sort_key(view.result))
            ));
        }
        for index in 0..session.context.storage_stats().live_terms {
            let term = session.context.term_at(index as u32);
            let view = session.context.term(term).unwrap();
            let arguments = view.arguments().map(&term_key).collect::<Vec<_>>();
            state.push(format!(
                "term {:?}",
                (
                    term_key(term),
                    operator_key(view.operator),
                    sort_key(view.sort),
                    arguments
                )
            ));
        }
        for (name, count) in &session.assertion_names {
            state.push(format!("assertion name {name} {count}"));
        }
        for (depth, scope) in session.scopes.iter().enumerate() {
            let sorts = scope
                .sorts
                .iter()
                .map(|(name, sort)| (name, sort_key(*sort)))
                .collect::<Vec<_>>();
            let declarations = scope
                .declarations
                .iter()
                .map(|declaration| declaration.index())
                .collect::<Vec<_>>();
            let definitions = scope
                .definitions
                .iter()
                .map(|(name, id)| (name, id.index))
                .collect::<Vec<_>>();
            let assertions = scope
                .assertions
                .iter()
                .map(&assertion_key)
                .collect::<Vec<_>>();
            state.push(format!(
                "scope {depth} {:?}",
                (
                    scope.identity.id,
                    scope.identity.parent.as_ref().map(|parent| parent.id),
                    scope.identity.depth,
                    scope.identity.is_live(),
                    sorts,
                    &scope.sort_aliases,
                    declarations,
                    definitions,
                    assertions
                )
            ));
        }
        state.sort();
        state
    }

    #[test]
    fn competition_panic_recovery_preserves_named_core_state_and_admission_epochs() {
        for config in named_core_configs() {
            for site in ["check", "check-before-answer"] {
                for with_assumptions in [false, true] {
                    let mut session = panic_recovery_originals(config);
                    let mut fresh = panic_recovery_originals(config);
                    let originals = session.assertions().cloned().collect::<Vec<_>>();
                    let scopes = session
                        .scopes
                        .iter()
                        .map(|scope| Arc::clone(&scope.identity))
                        .collect::<Vec<_>>();
                    let definitions = session.definitions.clone();
                    let sort_names = session.sort_names.clone();
                    let active_sorts = session.active_sorts.clone();
                    let function_bindings = session.function_names.entries.clone();
                    let owner = session.identity();
                    let epoch = session.mutation_epoch;
                    for current in [&mut session, &mut fresh] {
                        assert_eq!(
                            current.check(&[], CheckLimits::default()),
                            Ok(CheckStatus::Unsat)
                        );
                    }
                    assert_eq!(
                        recovery_durable_state(&session),
                        recovery_durable_state(&fresh)
                    );
                    let earlier_unsat = session.named_core_check().unwrap();
                    let generation = session.query_generation;
                    let p = session
                        .apply(session.lookup_declaration("p").unwrap(), &[])
                        .unwrap();
                    let fresh_p = fresh
                        .apply(fresh.lookup_declaration("p").unwrap(), &[])
                        .unwrap();
                    let assumptions = if with_assumptions { vec![p, p] } else { vec![] };
                    let fresh_assumptions = if with_assumptions {
                        vec![fresh_p, fresh_p]
                    } else {
                        vec![]
                    };
                    let prepared = session
                        .prepare_controlled_query(&assumptions, CheckLimits::default())
                        .unwrap();
                    let fresh_prepared = fresh
                        .prepare_controlled_query(&fresh_assumptions, CheckLimits::default())
                        .unwrap();
                    assert_eq!(session.query_generation, generation + 1);
                    assert_eq!(session.mutation_epoch, epoch);
                    assert_eq!(session.validate_named_core_check(earlier_unsat), Ok(()));
                    assert!(session
                        .live_term_cache
                        .read()
                        .unwrap()
                        .iter()
                        .any(Option::is_some));
                    let old_ir = Arc::clone(&session.ir);
                    session.check_panic_site = Some(site);
                    let commits = session.result_commits;
                    assert_eq!(
                        session.check_prepared_competition(prepared),
                        (
                            Ok(CheckStatus::Unknown(UnknownReason::IncompleteReasoning)),
                            true
                        )
                    );
                    assert_eq!(session.result_commits, commits + 1);
                    assert_eq!(old_ir.is_poisoned(), site == "check-before-answer");
                    assert_eq!(
                        session.live_term_cache.is_poisoned(),
                        site == "check-before-answer"
                    );
                    assert_eq!(
                        session.named_core_check(),
                        Err(NamedCoreAccessError::NotUnsat)
                    );
                    session.rebuild_after_check_panic().unwrap();
                    assert!(!Arc::ptr_eq(&old_ir, &session.ir));
                    assert!(!session.ir.is_poisoned());
                    assert!(!session.live_term_cache.is_poisoned());
                    assert_eq!(session.identity(), owner);
                    assert_eq!(session.sort_names, sort_names);
                    assert_eq!(session.active_sorts, active_sorts);
                    assert_eq!(session.function_names.entries, function_bindings);
                    assert_eq!(session.query_generation, generation + 1);
                    assert_eq!(session.mutation_epoch, epoch);
                    assert_eq!(session.assertions().cloned().collect::<Vec<_>>(), originals);
                    for (scope, original) in session.scopes.iter().zip(&scopes) {
                        assert!(Arc::ptr_eq(&scope.identity, original));
                    }
                    for (id, original) in &definitions {
                        assert!(Arc::ptr_eq(session.definitions.get(id).unwrap(), original));
                    }
                    assert_eq!(
                        recovery_durable_state(&session),
                        recovery_durable_state(&fresh)
                    );
                    assert!(session.produce_unsat_cores());
                    assert!(session.validate_named_core_check(earlier_unsat).is_err());
                    drop(fresh_prepared);
                    for current in [&mut session, &mut fresh] {
                        assert_eq!(
                            current.check(&[], CheckLimits::default()),
                            Ok(CheckStatus::Unsat)
                        );
                        let token = current.named_core_check().unwrap();
                        assert_eq!(token.0.generation, generation + 2);
                        assert_eq!(token.0.mutation_epoch, epoch);
                        assert!(token.0.produce_unsat_cores);
                        assert!(!token.0.has_assumptions);
                        assert_eq!(current.validate_named_core_check(token), Ok(()));
                    }
                    assert_eq!(
                        session.validate_named_core_check(earlier_unsat),
                        Err(NamedCoreAccessError::StaleCheck)
                    );
                    assert_eq!(
                        recovery_durable_state(&session),
                        recovery_durable_state(&fresh)
                    );
                }
            }
        }
    }

    #[test]
    fn named_core_eligibility_requires_enabled_finalized_unsat() {
        for config in named_core_configs() {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::Disabled)
            );
            session.set_produce_unsat_cores(true).unwrap();
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::NoCurrentCheck)
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Sat)
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::NotUnsat)
            );
            let falsity = session.bool_const(false).unwrap();
            session
                .assert(falsity, Some("contradiction".to_owned()))
                .unwrap();
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::NoCurrentCheck)
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let check = session.named_core_check().unwrap();
            assert_eq!(check.0.generation, session.query_generation());
            assert_eq!(session.validate_named_core_check(check), Ok(()));
            let commits = session.result_commits;
            assert_eq!(session.named_core_check(), Ok(check));
            assert_eq!(session.result_commits, commits);

            assert!(matches!(
                session.check(&[falsity], CheckLimits::default()),
                Err(CheckError::Input(SessionError::InvalidAssumption(_)))
            ));
            assert_eq!(session.named_core_check(), Ok(check));
            let cancellation = CancellationToken::new();
            cancellation.cancel();
            assert_eq!(
                session.check(
                    &[],
                    CheckLimits {
                        cancellation: Some(cancellation),
                        ..CheckLimits::default()
                    }
                ),
                Ok(CheckStatus::Unknown(UnknownReason::Stopped(
                    StopReason::Cancelled
                )))
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::NotUnsat)
            );
            assert!(session.validate_named_core_check(check).is_err());
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_ne!(session.named_core_check().unwrap(), check);
            assert_eq!(
                session.validate_named_core_check(check),
                Err(NamedCoreAccessError::StaleCheck)
            );
        }
    }

    #[test]
    fn named_core_check_rejects_every_nonempty_assumption_query() {
        for config in named_core_configs() {
            let mut session = Session::try_with_config(config).unwrap();
            session.set_produce_unsat_cores(true).unwrap();
            let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
            let p = session.apply(declaration, &[]).unwrap();
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            assert_eq!(
                session.check(&[p, not_p], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::AssumptionsPresent)
            );
            session.assert(not_p, Some("not-p".to_owned())).unwrap();
            assert_eq!(
                session.check(&[p], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::AssumptionsPresent)
            );
            session.assert(p, Some("p".to_owned())).unwrap();
            assert_eq!(
                session.check(&[p], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::AssumptionsPresent)
            );
            for (command, eligible) in [
                ("(check-sat-assuming (p))", false),
                ("(check-sat-assuming ())", true),
                ("(check-sat)", true),
            ] {
                let mut reader = SExprReader::new("named-core.smt2");
                reader.feed(command.as_bytes()).unwrap();
                reader.finish();
                let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                    panic!("expected command")
                };
                let prior = session.named_core_check();
                let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
                let crate::command::CommandOutcomeKind::Request(
                    crate::command::CommandRequest::Check(prepared),
                ) = outcome.kind
                else {
                    panic!("expected check")
                };
                assert_eq!(session.named_core_check(), prior);
                assert_eq!(session.check_prepared(prepared), Ok(CheckStatus::Unsat));
                assert_eq!(session.named_core_check().is_ok(), eligible, "{command}");
            }
        }
    }

    #[test]
    fn named_core_check_invalidates_on_mutation_and_option_changes() {
        for config in named_core_configs() {
            for mutation in 0..6 {
                let mut session = named_core_session(config);
                session.push(1).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Unsat)
                );
                let check = session.named_core_check().unwrap();
                match mutation {
                    0 => session.push(1).unwrap(),
                    1 => session.pop(1).unwrap(),
                    2 => {
                        session.declare("fresh", &[], session.bool_sort()).unwrap();
                    }
                    3 => {
                        let truth = session.bool_const(true).unwrap();
                        session.assert(truth, None).unwrap();
                    }
                    4 => session.reset_assertions().unwrap(),
                    5 => session.reset().unwrap(),
                    _ => unreachable!(),
                }
                assert!(session.named_core_check().is_err());
                assert!(session.validate_named_core_check(check).is_err());
                assert_eq!(session.produce_unsat_cores(), mutation != 5);
            }
            let mut session = named_core_session(config);
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let check = session.named_core_check().unwrap();
            session.set_produce_unsat_cores(true).unwrap();
            assert_eq!(session.named_core_check(), Ok(check));
            session.set_produce_unsat_cores(false).unwrap();
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::Disabled)
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::Disabled)
            );
            session.set_produce_unsat_cores(true).unwrap();
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::NoCurrentCheck)
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                session.validate_named_core_check(check),
                Err(NamedCoreAccessError::StaleCheck)
            );
            session.query_generation = u64::MAX;
            assert_eq!(
                session.set_produce_unsat_cores(false),
                Err(SessionError::QueryGenerationExhausted)
            );
            assert!(session.produce_unsat_cores());
        }
    }

    #[test]
    fn rejected_and_dropped_admissions_preserve_named_core_eligibility() {
        for config in named_core_configs() {
            let mut session = named_core_session(config);
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let check = session.named_core_check().unwrap();
            let stats = session.check_stats().unwrap().to_string();
            let commits = session.result_commits;
            let delayed = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            for command in ["(check-sat)", "(check-sat-assuming ())"] {
                let mut reader = SExprReader::new("rejected-check.smt2");
                reader.feed(command.as_bytes()).unwrap();
                reader.finish();
                let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                    panic!("expected command")
                };
                let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
                let crate::command::CommandOutcomeKind::Request(
                    crate::command::CommandRequest::Check(prepared),
                ) = outcome.kind
                else {
                    panic!("expected check")
                };
                drop(prepared);
                assert_eq!(session.named_core_check(), Ok(check));
                assert_eq!(session.validate_named_core_check(check), Ok(()));
                assert_eq!(session.check_stats().unwrap().to_string(), stats);
                assert_eq!(session.result_commits, commits);
            }
            assert_eq!(
                session.check_prepared(delayed),
                Err(CheckError::Input(SessionError::StaleQuery))
            );
            assert_eq!(session.named_core_check(), Ok(check));
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_ne!(session.named_core_check(), Ok(check));
            assert_eq!(
                session.validate_named_core_check(check),
                Err(NamedCoreAccessError::StaleCheck)
            );
        }
    }

    #[test]
    fn named_core_check_rejects_foreign_and_superseded_admissions() {
        for config in named_core_configs() {
            let mut session = named_core_session(config);
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let first = session.named_core_check().unwrap();
            let mut foreign = named_core_session(config);
            assert_eq!(
                foreign.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(
                foreign.validate_named_core_check(first),
                Err(NamedCoreAccessError::StaleCheck)
            );
            let delayed = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            assert_eq!(session.named_core_check(), Ok(first));
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let current = session.named_core_check().unwrap();
            assert_eq!(
                session.check_prepared(delayed),
                Err(CheckError::Input(SessionError::StaleQuery))
            );
            assert_eq!(session.named_core_check(), Ok(current));
            let delayed = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            session.set_produce_unsat_cores(false).unwrap();
            assert_eq!(
                session.check_prepared(delayed),
                Err(CheckError::Input(SessionError::StaleQuery))
            );
            assert_eq!(
                session.named_core_check(),
                Err(NamedCoreAccessError::Disabled)
            );
        }
    }

    #[test]
    fn named_core_check_uses_finalizer_veto_and_last_stop_poll() {
        let mut session = named_core_session(SessionConfig::default());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        let prior = session.named_core_check().unwrap();
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let tag = prepared.admission.result_tag();
        assert_eq!(
            session
                .finalize_decision(
                    tag,
                    None,
                    CheckStats::default(),
                    Instant::now(),
                    Ok(FinalDecision::CertificateRejected),
                    |_| {}
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::CertificateRejected)
        );
        assert_eq!(
            session.named_core_check(),
            Err(NamedCoreAccessError::NotUnsat)
        );
        assert!(session.validate_named_core_check(prior).is_err());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        let prior = session.named_core_check().unwrap();
        let cancellation = CancellationToken::new();
        let prepared = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation.clone()),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check_with_hook(
                    prepared,
                    #[cfg(feature = "proofs")]
                    finalizer_limits(),
                    |_| cancellation.cancel()
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
        );
        assert_eq!(
            session.named_core_check(),
            Err(NamedCoreAccessError::NotUnsat)
        );
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert!(session.named_core_check().is_ok());
        assert_eq!(
            session.validate_named_core_check(prior),
            Err(NamedCoreAccessError::StaleCheck)
        );
    }

    fn assert_ir_roundtrip(snapshot: &crate::query::QuerySnapshot) {
        let arena = snapshot.ir_arena().unwrap().read().unwrap();
        for index in 0..snapshot.term_table().len() as u32 {
            let node = snapshot.term_table().node(index);
            let id = snapshot.ir_id(node.term).unwrap();
            assert_eq!(snapshot.ir_term(id), Some(node.term));
            let view = arena.view(id).unwrap();
            assert_eq!(view.sort, node.sort);
            assert_eq!(view.kind, crate::engine::ir::IrKind::Ground(node.operator));
            assert_eq!(
                view.arguments().collect::<Vec<_>>(),
                snapshot
                    .term_table()
                    .args(index)
                    .iter()
                    .map(|&child| snapshot
                        .ir_id(snapshot.term_table().node(child).term)
                        .unwrap())
                    .collect::<Vec<_>>(),
            );
        }
    }

    #[test]
    fn rejected_and_unfinished_preprocessing_finalize_as_reasoned_unknown() {
        use crate::engine::encode::{
            solve_with_preprocessing_fault, ClauseSource, PreprocessingFault,
        };

        let body = "(set-logic QF_UF)
            (declare-sort U 0)(declare-const a U)(declare-const b U)
            (declare-const p Bool)(declare-fun f (Bool) U)
            (assert (= (f (not p)) a))
            (assert (= (ite p a b) a))
            (assert (or (= a b) (= b a)))
            (assert (not (= a b)))(assert (not (not p)))";
        let mut faults = Vec::new();
        for source in [
            ClauseSource::LocalTruth,
            ClauseSource::BooleanDefinition,
            ClauseSource::ProxyDefinition,
            ClauseSource::TermIteDefinition,
            ClauseSource::OriginalAssertion,
            ClauseSource::EqualityLearning,
        ] {
            faults.extend([
                PreprocessingFault::Rejected(source),
                PreprocessingFault::Incomplete(source),
            ]);
        }
        faults.extend([
            PreprocessingFault::RewriteRejected,
            PreprocessingFault::RewriteIncomplete,
            PreprocessingFault::Unfinished,
        ]);
        for fault in faults {
            let input = if fault == PreprocessingFault::Unfinished {
                "(set-logic QF_UF)(assert false)"
            } else {
                body
            };
            let mut session = Session::new();
            let mut reader = SExprReader::new("producer-abort.smt2");
            reader.feed(input.as_bytes()).unwrap();
            reader.finish();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                execute(&mut session, form, CheckLimits::default()).unwrap();
            }
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            session.ensure_current_prepared_check(&prepared).unwrap();
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let mut stats = CheckStats::default();
            let answer = solve_with_preprocessing_fault(
                &snapshot,
                &control,
                stats.engine.insert(EngineStats::default()),
                fault,
            );
            assert_eq!(
                session
                    .commit_engine_result(tag, snapshot, control, &mut stats, answer, |_| {})
                    .unwrap(),
                CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
                "{fault:?}"
            );
            assert_eq!(
                session.check_status(),
                Some(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
            );
            assert!(session.current_model_handle().is_none());
            #[cfg(feature = "proofs")]
            {
                assert!(session.current_terminal().is_none());
                assert!(session.cached_search.is_none());
            }
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
        }
    }

    #[test]
    fn incomplete_engine_answer_is_unknown_and_following_qf_uf_check_recovers() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let f_decl = session.declare("f", &[sort], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let fa = session.apply(f_decl, &[a]).unwrap();
        let fb = session.apply(f_decl, &[b]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let fafb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
        session.assert(ab, None).unwrap();
        session.assert(fafb, None).unwrap();

        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        session.ensure_current_prepared_check(&prepared).unwrap();
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let mut stats = CheckStats::default();
        assert_eq!(
            session
                .commit_engine_result(
                    tag,
                    snapshot,
                    control,
                    &mut stats,
                    EngineAnswer::Incomplete,
                    |_| {},
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
        );
        assert_eq!(
            session.check_status(),
            Some(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
        );
        assert!(session.current_model_handle().is_none());
        #[cfg(feature = "proofs")]
        {
            assert!(session.current_terminal().is_none());
            assert!(session.cached_search.is_none());
        }

        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let model = session.current_model_handle().unwrap();
        assert_eq!(session.get_value(model, ab).unwrap().as_bool(), Some(true));
        assert_eq!(
            session.get_value(model, fafb).unwrap().as_bool(),
            Some(true)
        );
    }

    #[test]
    fn completed_candidate_uses_exact_assertions_and_repeated_assumptions_before_sat() {
        for altered in [None, Some(0), Some(1), Some(2)] {
            let mut session = Session::new();
            let boolean = session.bool_sort();
            let p = session.declare("p", &[], boolean).unwrap();
            let q = session.declare("q", &[], boolean).unwrap();
            let r = session.declare("r", &[], boolean).unwrap();
            let p = session.apply(p, &[]).unwrap();
            let q = session.apply(q, &[]).unwrap();
            let r = session.apply(r, &[]).unwrap();
            let not_r = session.construct(Operator::Not, &[r]).unwrap();
            session.assert(p, None).unwrap();
            let prepared = session
                .prepare_controlled_query(&[q, q, not_r, not_r], CheckLimits::default())
                .unwrap();
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            assert_eq!(snapshot.assumptions().len(), 4);
            let mut candidate =
                match engine::encode::solve(&snapshot, &control, &mut EngineStats::default()) {
                    EngineAnswer::Sat(candidate) => candidate,
                    _ => panic!("expected SAT candidate"),
                };
            if let Some(altered) = altered {
                let term = [p, q, r][altered];
                candidate.set_value_for_test(
                    snapshot.term_table().find(term).unwrap() as usize,
                    u32::from(altered == 2),
                );
                if altered == 2 {
                    candidate
                        .set_value_for_test(snapshot.term_table().find(not_r).unwrap() as usize, 0);
                }
            }
            let result = session.commit_engine_result(
                tag,
                snapshot,
                control,
                &mut CheckStats::default(),
                EngineAnswer::Sat(candidate),
                |_| {},
            );
            match altered {
                None => {
                    assert_eq!(result.unwrap(), CheckStatus::Sat);
                    let handle = session.current_model_handle().unwrap();
                    for term in [p, q, not_r] {
                        assert_eq!(
                            session.get_value(handle, term).unwrap().as_bool(),
                            Some(true)
                        );
                    }
                }
                Some(altered) => {
                    let expected = match altered {
                        0 => CandidateError::FalseAssertion(session.scopes[0].assertions[0].id),
                        1 => CandidateError::FalseAssumption(0),
                        2 => CandidateError::FalseAssumption(2),
                        _ => unreachable!(),
                    };
                    let error = result.unwrap_err();
                    assert!(
                        matches!(&error, FinalizeError::Certification(actual) if *actual == expected)
                    );
                    assert_eq!(
                        CheckError::from(error),
                        CheckError::Internal(CheckPhase::OriginalEvaluation)
                    );
                    assert!(session.check_status().is_none());
                    assert!(session.current_model_handle().is_none());
                    assert_eq!(
                        session.check(&[q, q, not_r, not_r], CheckLimits::default()),
                        Ok(CheckStatus::Sat)
                    );
                }
            }
        }
    }

    #[test]
    fn missing_altered_or_inconsistent_reconstruction_never_publishes_sat_and_next_check_recovers()
    {
        for fault in 0..4 {
            let mut session = Session::new();
            let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
            let p = session.apply(declaration, &[]).unwrap();
            session.assert(p, None).unwrap();
            #[cfg(feature = "proofs")]
            {
                session.legacy_engine = true;
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Sat)
                );
                session.legacy_engine = false;
                assert!(session.cached_search.is_some());
            }
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let mut candidate =
                match engine::encode::solve(&snapshot, &control, &mut EngineStats::default()) {
                    EngineAnswer::Sat(candidate) => candidate,
                    _ => panic!("expected SAT candidate"),
                };
            match fault {
                0 => candidate.remove_projection_for_test(),
                1 => candidate.corrupt_answer_slot_for_test(),
                2 => candidate.corrupt_first_value_for_test(),
                3 => candidate.duplicate_conflicting_record_for_test(),
                _ => unreachable!(),
            }
            let commits = session.result_commits;
            let error = session
                .commit_engine_result(
                    tag,
                    snapshot,
                    control,
                    &mut CheckStats::default(),
                    EngineAnswer::Sat(candidate),
                    |_| {},
                )
                .unwrap_err();
            let phase = if fault == 2 {
                CheckPhase::OriginalEvaluation
            } else {
                CheckPhase::Model
            };
            assert_eq!(CheckError::from(error), CheckError::Internal(phase));
            assert_eq!(session.result_commits, commits);
            assert!(session.check_stats().is_none());
            assert!(session.current_result().is_none());
            assert!(session.current_model_handle().is_none());
            #[cfg(feature = "proofs")]
            assert!(session.cached_search.is_none());
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Sat)
            );
            assert_eq!(
                session
                    .get_value(session.current_model_handle().unwrap(), p)
                    .unwrap()
                    .as_bool(),
                Some(true)
            );
        }
    }

    #[test]
    fn model_render_fault_preserves_committed_handle_and_retry() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let b = session.declare("b", &[], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let unused = session
            .declare("unused", &[sort], session.bool_sort())
            .unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let distinct = session.construct(Operator::Distinct, &[a, b]).unwrap();
        let equality = session.construct(Operator::Equal, &[fa, b]).unwrap();
        session.assert(distinct, None).unwrap();
        session.assert(equality, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let expected = session.serialize_model(handle).unwrap();
        let model = session.model_for_handle(handle).unwrap();
        let probe = ModelRenderer::new(model, handle);
        probe.fault_after.set(Some(usize::MAX));
        assert_eq!(probe.render_model().unwrap(), expected);
        let checkpoints = usize::MAX - probe.fault_after.get().unwrap();
        assert!(checkpoints > model.snapshot().live_declarations().len());

        for fault_after in 0..checkpoints {
            let renderer = ModelRenderer::new(model, handle);
            renderer.fault_after.set(Some(fault_after));
            assert_eq!(renderer.render_model(), Err(ModelAccessError::Internal));
            assert_eq!(session.check_status(), Some(CheckStatus::Sat));
            assert_eq!(session.current_model_handle(), Some(handle));
            assert!(std::ptr::eq(
                session.model_for_handle(handle).unwrap(),
                model
            ));
            assert_eq!(session.serialize_model(handle).unwrap(), expected);
            assert_eq!(
                session.get_value(handle, equality).unwrap().as_bool(),
                Some(true)
            );
        }
        let unused = session.apply(unused, &[a]).unwrap();
        assert_eq!(
            session.get_value(handle, unused).unwrap().as_bool(),
            Some(false)
        );
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert!(session
            .serialize_model(session.current_model_handle().unwrap())
            .is_ok());
    }

    #[test]
    fn missing_reconstruction_rejects_candidate_before_original_evaluation() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        session.assert(p, None).unwrap();
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let mut engine_stats = EngineStats::default();
        let mut candidate = match engine::encode::solve(&snapshot, &control, &mut engine_stats) {
            EngineAnswer::Sat(candidate) => candidate,
            _ => panic!("asserted atom should be satisfiable"),
        };
        candidate.corrupt_first_value_for_test();
        candidate.remove_projection_for_test();
        let mut stats = CheckStats::default();
        assert!(matches!(
            Session::propose_engine_answer::<std::convert::Infallible>(
                snapshot,
                &control,
                &mut stats,
                EngineAnswer::Sat(candidate),
            ),
            Err(ProducerFailure::Invalid(FinalizeError::Artifact(
                ArtifactError::MissingReconstruction(_)
            )))
        ));
    }

    #[test]
    fn answer_reconstruction_records_live_until_answer_retirement() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        session.assert(p, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let record_count = match &session.current_result().unwrap().kind {
            ResultKind::Sat(model) => model.reconstruction_record_count(),
            _ => panic!("asserted atom should retain a SAT answer"),
        };
        assert!(record_count > 0);
        assert!(session.current_model().is_some());
        match &session.current_result().unwrap().kind {
            ResultKind::Sat(model) => {
                assert_eq!(model.reconstruction_record_count(), record_count);
            }
            _ => panic!("model construction should retain the SAT answer"),
        }

        session.assert(p, None).unwrap();
        assert!(session.current_result().is_none());
    }

    #[test]
    fn artifact_failure_discards_suspect_answer_and_next_check_recovers() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        session.assert(p, None).unwrap();
        let first = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (first_snapshot, first_control) = first.into_ready().unwrap();
        let mut engine_stats = EngineStats::default();
        let answer = engine::encode::solve(&first_snapshot, &first_control, &mut engine_stats);
        assert!(matches!(&answer, EngineAnswer::Sat(_)));

        let second = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (second_snapshot, second_control) = second.into_ready().unwrap();
        let mut stats = CheckStats::default();
        assert!(matches!(
            Session::propose_engine_answer::<std::convert::Infallible>(
                second_snapshot,
                &second_control,
                &mut stats,
                answer
            ),
            Err(ProducerFailure::Invalid(FinalizeError::Artifact(
                ArtifactError::AnswerContextMismatch
            )))
        ));
        assert!(session.current_result().is_none());
        #[cfg(feature = "proofs")]
        assert!(session.cached_search.is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert!(session.current_model().unwrap().value(p).is_some());
    }

    #[test]
    fn unsat_artifact_context_is_validated_before_publication() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        session.assert(p, None).unwrap();
        session.assert(not_p, None).unwrap();
        let first = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (first_snapshot, first_control) = first.into_ready().unwrap();
        let mut engine_stats = EngineStats::default();
        let answer = engine::encode::solve(&first_snapshot, &first_control, &mut engine_stats);
        assert!(matches!(&answer, EngineAnswer::Unsat(_)));

        let second = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (second_snapshot, second_control) = second.into_ready().unwrap();
        let mut stats = CheckStats::default();
        assert!(matches!(
            Session::propose_engine_answer::<std::convert::Infallible>(
                second_snapshot,
                &second_control,
                &mut stats,
                answer
            ),
            Err(ProducerFailure::Invalid(FinalizeError::Artifact(
                ArtifactError::AnswerContextMismatch
            )))
        ));
        assert!(session.current_result().is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        #[cfg(not(feature = "certify"))]
        assert!(matches!(
            &session.current_result().unwrap().kind,
            ResultKind::TrustedUnsat(_)
        ));
        #[cfg(feature = "certify")]
        assert!(matches!(
            &session.current_result().unwrap().kind,
            ResultKind::CertifiedUnsat(_, crate::certify::UnsatEvidenceLevel::Lemma)
        ));
    }

    #[test]
    fn unsat_artifact_context_mismatch_commits_nothing_on_the_real_path() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        session.assert(p, None).unwrap();
        session.assert(not_p, None).unwrap();
        let first = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (first_snapshot, first_control) = first.into_ready().unwrap();
        let answer =
            engine::encode::solve(&first_snapshot, &first_control, &mut EngineStats::default());
        assert!(matches!(&answer, EngineAnswer::Unsat(_)));

        let second = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let tag = second.admission.result_tag();
        let (second_snapshot, second_control) = second.into_ready().unwrap();
        let commits = session.result_commits;
        assert!(matches!(
            session.commit_engine_result(
                tag,
                second_snapshot,
                second_control,
                &mut CheckStats::default(),
                answer,
                |_| {},
            ),
            Err(FinalizeError::Artifact(
                ArtifactError::AnswerContextMismatch
            ))
        ));
        assert_eq!(session.result_commits, commits);
        assert!(session.current_result().is_none());
    }

    #[test]
    fn ir_capture_reuses_terms_but_retains_input_occurrences() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let declaration = session.declare("p", &[], boolean).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let first_assertion = session.assert(p, None).unwrap();
        let second_assertion = session.assert(p, None).unwrap();
        let first = session
            .prepare_query(&[p, p, not_p], CheckLimits::default())
            .unwrap();
        assert_ir_roundtrip(&first);
        assert_eq!(first.ir_assertions().unwrap().len(), 2);
        assert_eq!(
            first.ir_assertions().unwrap()[0],
            (first_assertion, first.ir_id(p).unwrap())
        );
        assert_eq!(
            first.ir_assertions().unwrap()[1],
            (second_assertion, first.ir_id(p).unwrap())
        );
        assert_eq!(first.ir_assumptions().unwrap().len(), 3);
        assert_eq!(
            first.ir_assumptions().unwrap()[0],
            first.ir_assumptions().unwrap()[1]
        );
        assert_eq!(
            first.ir_assumptions().unwrap()[2].0,
            first.ir_id(not_p).unwrap()
        );
        assert_eq!(
            first.ir_assumptions().unwrap()[2].1,
            first.ir_id(p).unwrap()
        );
        let first_id = first.ir_id(p).unwrap();
        let first_len = first.ir_arena().unwrap().read().unwrap().len();

        assert_eq!(
            session.check(&[p], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let repeated = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&repeated);
        assert_eq!(repeated.ir_id(p), Some(first_id));
        assert_eq!(
            repeated.ir_arena().unwrap().read().unwrap().len(),
            first_len
        );

        session.reset_assertions().unwrap();
        let replacement = session.declare("p", &[], session.bool_sort()).unwrap();
        let new_p = session.apply(replacement, &[]).unwrap();
        session.assert(new_p, None).unwrap();
        let after_reset_assertions = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&after_reset_assertions);
        assert!(Arc::ptr_eq(
            first.ir_arena().unwrap(),
            after_reset_assertions.ir_arena().unwrap()
        ));
        assert_ne!(after_reset_assertions.ir_id(new_p), Some(first_id));
        assert_eq!(after_reset_assertions.ir_id(p), None);
        assert_eq!(first.ir_term(first_id), Some(p));
        assert_eq!(
            first
                .ir_arena()
                .unwrap()
                .read()
                .unwrap()
                .view(first_id)
                .unwrap()
                .sort,
            boolean
        );
    }

    #[test]
    fn ir_capture_preserves_source_only_terms_and_wide_shared_children() {
        let mut session = Session::new();
        run_command(&mut session, "(declare-fun p () Bool)");
        run_command(&mut session, "(define-fun discard ((x Bool)) Bool true)");
        run_command(&mut session, "(assert (discard (not p)))");
        let p_decl = session.lookup_declaration("p").unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let children = vec![p; 128];
        let wide = session.construct(Operator::And, &children).unwrap();
        session.assert(wide, None).unwrap();
        let first = session
            .prepare_query(&[p, p], CheckLimits::default())
            .unwrap();
        assert_ir_roundtrip(&first);
        assert!(first.term_table().len() > first.term_table().query_len());
        let source_id = first.ir_id(not_p).unwrap();
        assert_eq!(first.ir_query_index(source_id), None);
        assert_eq!(first.ir_term(source_id), Some(not_p));
        let arena = first.ir_arena().unwrap().read().unwrap();
        let wide_id = first.ir_id(wide).unwrap();
        let p_id = first.ir_id(p).unwrap();
        assert_eq!(
            arena.view(wide_id).unwrap().arguments().collect::<Vec<_>>(),
            vec![p_id; 128]
        );
        let count = arena.len();
        drop(arena);
        let ready = session
            .prepare_controlled_query(&[p, p], CheckLimits::default())
            .unwrap();
        let next = ready.snapshot().unwrap();
        assert_ir_roundtrip(next);
        assert_eq!(next.ir_id(not_p), Some(source_id));
        assert_eq!(next.ir_id(wide), Some(wide_id));
        assert_eq!(next.ir_arena().unwrap().read().unwrap().len(), count);
    }

    #[test]
    fn solved_query_leaves_ir_tables_to_the_next_capture() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let p = session.declare("p", &[sort], boolean).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let p_fa = session.apply(p, &[fa]).unwrap();
        let equal = session.construct(Operator::Equal, &[fa, a]).unwrap();
        session.assert(p_fa, None).unwrap();
        session.assert(equal, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let arena = Arc::clone(&session.ir);
        let solved = arena.read().unwrap().len();
        assert_eq!(solved, 4);
        assert_eq!(
            (
                arena.read().unwrap().indexed_len(),
                arena.read().unwrap().signature_len()
            ),
            (0, 0)
        );

        let p_a = session.apply(p, &[a]).unwrap();
        let not_p_a = session.construct(Operator::Not, &[p_a]).unwrap();
        session.assert(not_p_a, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert!(Arc::ptr_eq(&arena, &session.ir));
        assert_eq!(arena.read().unwrap().len(), solved + 2);
        assert!(arena.read().unwrap().indexed_len() >= solved);
        let again = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&again);
        let arena = arena.read().unwrap();
        assert_eq!((arena.len(), arena.indexed_len()), (solved + 2, solved + 2));
        assert_eq!(arena.signature_len(), 3);
    }

    #[test]
    fn stopped_ir_admission_recovers_without_duplicate_source_identities() {
        let mut session = Session::new();
        let mut root = session.bool_const(true).unwrap();
        for _ in 0..80 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        let polls = Rc::new(Cell::new(0));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= 100 {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert_eq!(stopped.stop_reason(), Some(StopReason::TimedOut));
        assert!(stopped.snapshot().is_none());
        assert!(session.current_result().is_none());
        let retained = session.ir.read().unwrap().len();
        assert!(retained > 0 && retained < 81);
        let recovered = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&recovered);
        assert_eq!(recovered.ir_arena().unwrap().read().unwrap().len(), 81);
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
    }

    #[test]
    fn ir_capture_preserves_retired_symbols_and_old_epoch_after_session_drop() {
        let mut session = Session::new();
        session.push(1).unwrap();
        let old_declaration = session.declare("scoped", &[], session.bool_sort()).unwrap();
        let old_term = session.apply(old_declaration, &[]).unwrap();
        session.assert(old_term, None).unwrap();
        let old = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&old);
        let old_id = old.ir_id(old_term).unwrap();

        session.pop(1).unwrap();
        session.push(1).unwrap();
        let new_declaration = session.declare("scoped", &[], session.bool_sort()).unwrap();
        let new_term = session.apply(new_declaration, &[]).unwrap();
        session.assert(new_term, None).unwrap();
        let redeclared = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&redeclared);
        assert_ne!(old_declaration, new_declaration);
        assert_ne!(old_id, redeclared.ir_id(new_term).unwrap());
        assert_eq!(redeclared.ir_term(old_id), None);
        assert_eq!(old.ir_term(old_id), Some(old_term));

        session.reset().unwrap();
        let current = session.bool_const(true).unwrap();
        session.assert(current, None).unwrap();
        let fresh = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_ir_roundtrip(&fresh);
        assert!(matches!(
            fresh.ir_arena().unwrap().read().unwrap().view(old_id),
            Err(crate::engine::ir::IrError::ForeignEpoch)
        ));
        drop(session);
        assert_eq!(old.ir_term(old_id), Some(old_term));
        assert_eq!(
            old.ir_arena()
                .unwrap()
                .read()
                .unwrap()
                .view(old_id)
                .unwrap()
                .sort,
            old.bool_sort()
        );
        assert_eq!(
            redeclared.ir_term(redeclared.ir_id(new_term).unwrap()),
            Some(new_term)
        );
    }

    #[test]
    fn assertion_term_capacity_withholds_current_scope() {
        let mut session = Session::new();
        run_command(&mut session, "(declare-const p Bool)");
        session.push(1).unwrap();
        let limit = session
            .context
            .storage_stats()
            .live_terms
            .try_into()
            .unwrap();
        let previous = session.context.set_term_limit(limit);
        run_command(&mut session, "(assert (not p))");
        session.context.set_term_limit(previous);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )))
        );
        session.pop(1).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }

    #[test]
    fn bit_vector_assertion_term_capacity_withholds_current_scope() {
        for logic in [Logic::QfBv, Logic::QfUfBv, Logic::QfAbv] {
            let mut session = Session::try_with_config(SessionConfig {
                logic,
                ..Default::default()
            })
            .unwrap();
            run_command(&mut session, "(declare-const p (_ BitVec 8))");
            session.push(1).unwrap();
            let limit = session
                .context
                .storage_stats()
                .live_terms
                .try_into()
                .unwrap();
            let previous = session.context.set_term_limit(limit);
            run_command(&mut session, "(assert (= p #x00))");
            session.context.set_term_limit(previous);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory
                )))
            );
            session.pop(1).unwrap();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
        }
    }

    fn run_command(session: &mut Session, source: &str) {
        let mut reader = SExprReader::new("controlled.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected command form")
        };
        execute(session, form, CheckLimits::default()).unwrap();
    }

    fn readback_form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("readback.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected readback form")
        };
        form
    }

    #[test]
    fn deep_model_readback_is_stack_safe_and_recovers_after_error() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let declaration = session.declare("a", &[], sort).unwrap();
        let a = session.apply(declaration, &[]).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let session = Box::new(session);
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let depth = 5_000;
                let nested = format!("{}true{}", "(not ".repeat(depth), ")".repeat(depth));
                assert_eq!(
                    session.get_value_readback(handle, &readback_form(&nested)),
                    Ok(String::from("true"))
                );
                let lexical = format!("{}x{}", "(let ((x true)) ".repeat(depth), ")".repeat(depth));
                assert_eq!(
                    session.get_value_readback(handle, &readback_form(&lexical)),
                    Ok(String::from("true"))
                );
                let abstract_value = session
                    .serialize_value(handle, session.get_value(handle, a).unwrap())
                    .unwrap();
                assert!(session
                    .serialize_model(handle)
                    .unwrap()
                    .contains("define-fun |a|"));
                assert_eq!(
                    session.get_value_readback(handle, &readback_form(&abstract_value)),
                    Ok(abstract_value.clone())
                );
                assert_eq!(
                    session.get_value_readback(handle, &readback_form("(as @m0_0_0_0 |U|)")),
                    Err(ModelAccessError::UnknownAbstractValue)
                );
                assert_eq!(
                    session.get_value_readback(
                        handle,
                        &readback_form("(let ((x false)) (let ((x true) (y x)) y))")
                    ),
                    Ok(String::from("false"))
                );
                assert_eq!(
                    session.get_value_readback(handle, &readback_form("(not true true)")),
                    Err(ModelAccessError::InvalidValueTerm)
                );
                assert_eq!(session.current_model_handle(), Some(handle));
                assert_eq!(
                    session.get_value_readback(handle, &readback_form("true")),
                    Ok(String::from("true"))
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn nested_definition_readback_is_stack_safe() {
        let mut session = Session::new();
        for index in 0..128 {
            let body = if index == 0 {
                String::from("true")
            } else {
                format!("f{}", index - 1)
            };
            run_command(
                &mut session,
                &format!("(define-fun f{index} () Bool {body})"),
            );
        }
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let session = Box::new(session);
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                assert_eq!(
                    session.get_value_readback(handle, &readback_form("f127")),
                    Ok(String::from("true"))
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn deep_textual_and_native_prepared_inputs_share_term_identity() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let constant = session.declare("a", &[], sort).unwrap();
        let predicate = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let depth = 5_000;
        let text = format!("{}(p a){}", "(not ".repeat(depth), ")".repeat(depth));
        let original = readback_form(&text);
        let expected_original = original.clone();
        let source = crate::elaboration::elaborate(&mut session, original).unwrap();
        let textual_term = source.term;
        let a = session.apply(constant, &[]).unwrap();
        let mut native_term = session.apply(predicate, &[a]).unwrap();
        for _ in 0..depth {
            native_term = session.construct(Operator::Not, &[native_term]).unwrap();
        }
        assert_eq!(textual_term, native_term);
        let textual_id = session.assert_elaborated(source, None).unwrap();
        let native_id = session.assert(native_term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                assert_eq!(snapshot.assertions().len(), 2);
                assert_eq!(snapshot.assertions()[0].id, textual_id);
                assert_eq!(snapshot.assertions()[1].id, native_id);
                assert_eq!(snapshot.assertions()[0].term, snapshot.assertions()[1].term);
                assert_eq!(
                    snapshot.assertion_source(textual_id).unwrap().original,
                    expected_original
                );
                assert!(snapshot.assertion_source(native_id).is_none());
                assert_eq!(snapshot.live_sorts().count(), 1);
                assert_eq!(snapshot.live_declarations().count(), 2);
                let mut term = textual_term;
                for _ in 0..depth {
                    let node = snapshot.term(term).unwrap();
                    assert_eq!(node.operator, Operator::Not);
                    assert_eq!(node.sort, snapshot.bool_sort());
                    term = node.arguments[0];
                }
                let application = snapshot.term(term).unwrap();
                assert_eq!(application.operator, Operator::Apply(predicate));
                assert_eq!(application.arguments, [a]);
                assert_eq!(
                    snapshot.term(a).unwrap().operator,
                    Operator::Apply(constant)
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn deep_readback_rejects_stale_abstract_value_without_changing_result() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let declaration = session.declare("a", &[], sort).unwrap();
        let term = session.apply(declaration, &[]).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let old_handle = session.current_model_handle().unwrap();
        let old_value = session
            .serialize_value(old_handle, session.get_value(old_handle, term).unwrap())
            .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let current_handle = session.current_model_handle().unwrap();
        let deep = format!(
            "{}{}{}",
            "(let ((x true)) ".repeat(5_000),
            old_value,
            ")".repeat(5_000)
        );
        let session = Box::new(session);
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let form = readback_form(&deep);
                assert_eq!(
                    session.get_value_readback(old_handle, &form),
                    Err(ModelAccessError::StaleModel)
                );
                assert_eq!(
                    session.get_value_readback(current_handle, &form),
                    Err(ModelAccessError::UnknownAbstractValue)
                );
                assert_eq!(session.check_status(), Some(CheckStatus::Sat));
                assert_eq!(session.current_model_handle(), Some(current_handle));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn changed_deep_capture_fails_without_publishing_result() {
        let mut session = Session::new();
        let mut root = session.bool_const(true).unwrap();
        for _ in 0..5_000 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let uncaptured = session.construct(Operator::Not, &[root]).unwrap();
        snapshot.replace_assertion_term_for_test(uncaptured);
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let control = CheckControl::new(&CheckLimits::default());
                assert!(matches!(
                    Encoding::from_snapshot_controlled(snapshot, &control),
                    Err(ProducerFailure::Invalid(EncodingError::InvalidSnapshot(term)))
                        if term == uncaptured
                ));
            })
            .unwrap()
            .join()
            .unwrap();
        assert_eq!(session.check_status(), None);
        assert!(session.current_model_handle().is_none());
        assert_eq!(session.assertions().next().unwrap().term, root);
        let next = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert!(next.snapshot().is_some());
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn stopped_deep_capture_has_no_result_and_recovery_is_available() {
        let mut session = Session::new();
        let mut root = session.bool_const(true).unwrap();
        for _ in 0..5_000 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(64 * 1024)
                .spawn_scoped(scope, || {
                    let polls = Rc::new(Cell::new(0usize));
                    let limits = CheckLimits {
                        timeout: Some(Duration::from_secs(1)),
                        ..CheckLimits::default()
                    };
                    let control = CheckControl::with_test_clock(&limits, {
                        let polls = Rc::clone(&polls);
                        move || {
                            let count = polls.get() + 1;
                            polls.set(count);
                            if count >= 3_000 {
                                Duration::from_secs(1)
                            } else {
                                Duration::ZERO
                            }
                        }
                    });
                    let stopped = session
                        .prepare_controlled_query_inputs_with_control(&[], limits, control)
                        .unwrap();
                    assert_eq!(stopped.stop_reason(), Some(StopReason::TimedOut));
                    assert!(stopped.snapshot().is_none());
                    assert!(polls.get() >= 3_000);
                    assert_eq!(session.check_status(), None);
                    assert!(session.current_model_handle().is_none());
                    assert_eq!(session.assertions().next().unwrap().term, root);
                })
                .unwrap()
                .join()
                .unwrap();
        });
        let next = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert!(next.snapshot().is_some());
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn controlled_capture_polls_inside_transitive_support() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let mut root = session.apply(declaration, &[]).unwrap();
        for _ in 0..80 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        let prior = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let polls = Rc::new(Cell::new(0usize));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        };
        let control = CheckControl::with_test_clock(&limits, {
            let elapsed = Rc::clone(&elapsed);
            let polls = Rc::clone(&polls);
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                if count == 10 {
                    elapsed.set(Duration::from_secs(1));
                }
                elapsed.get()
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert_eq!(stopped.stop_reason(), Some(StopReason::TimedOut));
        assert!(stopped.snapshot().is_none());
        assert_eq!(polls.get(), 10);
        session.ensure_current_prepared_check(&stopped).unwrap();
        assert_eq!(
            session.ensure_current_query(&prior),
            Err(SessionError::StaleQuery)
        );
    }

    #[test]
    fn controlled_capture_polls_inside_source_definition_template() {
        let mut session = Session::new();
        run_command(
            &mut session,
            &format!("(define-fun d () Bool (and {}))", "true ".repeat(96)),
        );
        run_command(&mut session, "(assert d)");
        let template_nodes = session
            .assertions()
            .next()
            .unwrap()
            .source()
            .unwrap()
            .expansions[0]
            .definition
            .template
            .nodes
            .len();
        assert!(template_nodes > 80);
        let polls = Rc::new(Cell::new(0usize));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                Duration::ZERO
            }
        });
        let ready = session
            .prepare_controlled_query_inputs_with_control(&[], limits.clone(), control)
            .unwrap();
        assert!(ready.snapshot().is_some());
        let stop_at = polls.get() - template_nodes / 2;
        polls.set(0);
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                if count >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert_eq!(stopped.stop_reason(), Some(StopReason::TimedOut));
        assert_eq!(polls.get(), stop_at);
        session.ensure_current_prepared_check(&stopped).unwrap();
        assert_eq!(
            session.ensure_current_prepared_check(&ready),
            Err(SessionError::StaleQuery)
        );

        polls.set(0);
        let cancellation = CancellationToken::new();
        let limits = CheckLimits {
            timeout: Some(Duration::MAX),
            cancellation: Some(cancellation.clone()),
        };
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                if count == stop_at {
                    cancellation.cancel();
                }
                Duration::ZERO
            }
        });
        let cancelled = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert_eq!(cancelled.stop_reason(), Some(StopReason::Cancelled));
        assert!(cancelled.snapshot().is_none());
        assert_eq!(polls.get(), stop_at);
        session.ensure_current_prepared_check(&cancelled).unwrap();
        assert_eq!(
            session.ensure_current_prepared_check(&stopped),
            Err(SessionError::StaleQuery)
        );
    }

    #[test]
    fn controlled_capture_polls_live_signature_collection() {
        let mut session = Session::new();
        for index in 0..64 {
            session
                .declare(format!("p{index}"), &[], session.bool_sort())
                .unwrap();
        }
        let prior = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let cancellation = CancellationToken::new();
        let polls = Rc::new(Cell::new(0usize));
        let limits = CheckLimits {
            timeout: Some(Duration::MAX),
            cancellation: Some(cancellation.clone()),
        };
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                if count == 20 {
                    cancellation.cancel();
                }
                Duration::ZERO
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert_eq!(stopped.stop_reason(), Some(StopReason::Cancelled));
        assert!(stopped.snapshot().is_none());
        assert_eq!(polls.get(), 20);
        session.ensure_current_prepared_check(&stopped).unwrap();
        assert_eq!(
            session.ensure_current_query(&prior),
            Err(SessionError::StaleQuery)
        );
    }

    #[test]
    fn validation_error_wins_over_preexisting_stop_and_ready_retains_clock() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let invalid = session.bool_const(true).unwrap();
        let prior = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let cancelled = CancellationToken::new();
        cancelled.cancel();
        let limits = CheckLimits {
            cancellation: Some(cancelled),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, || Duration::ZERO);
        assert_eq!(
            session
                .prepare_controlled_query_inputs_with_control(
                    &[QueryAssumption::Native(invalid)],
                    limits,
                    control,
                )
                .unwrap_err(),
            SessionError::InvalidAssumption(invalid)
        );
        session.ensure_current_query(&prior).unwrap();

        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let elapsed = Rc::clone(&elapsed);
            move || elapsed.get()
        });
        let prepared = session
            .prepare_controlled_query_inputs_with_control(
                &[QueryAssumption::Native(p)],
                limits,
                control,
            )
            .unwrap();
        assert!(prepared.snapshot().is_some());
        session.ensure_current_prepared_check(&prepared).unwrap();
        elapsed.set(Duration::from_secs(1));
        assert_eq!(
            prepared.control().unwrap().poll(),
            Err(StopReason::TimedOut)
        );
        assert_eq!(prepared.snapshot().unwrap().assumptions()[0].term, p);
    }

    #[test]
    fn late_term_errors_leave_session_state_unchanged() {
        let mut session = Session::new();
        let sort = session.declare_sort("S").unwrap();
        let constant = session.declare("c", &[], sort).unwrap();
        let old = session.apply(constant, &[]).unwrap();
        let foreign = Session::new().bool_const(true).unwrap();
        session.push(1).unwrap();
        let retired = session
            .declare("retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();
        let before = session.stats();
        let generation = session.query_generation();

        let arity: Result<Term, SessionError> = session.with_term_batch(|batch| {
            batch.construct(Operator::BoolConst(true), &[])?;
            batch.construct(Operator::Not, &[])
        });
        assert_eq!(
            arity,
            Err(SessionError::Term(TermError::Arity {
                expected: Arity::Exact(1),
                actual: 0,
            }))
        );
        assert_eq!(session.stats(), before);

        let sort_error: Result<Term, SessionError> = session.with_term_batch(|batch| {
            batch.construct(Operator::BoolConst(true), &[])?;
            batch.construct(Operator::Not, &[old])
        });
        assert!(matches!(
            sort_error,
            Err(SessionError::Term(TermError::SortMismatch { .. }))
        ));
        assert_eq!(session.stats(), before);

        let foreign_error: Result<Term, SessionError> = session.with_term_batch(|batch| {
            batch.construct(Operator::BoolConst(true), &[])?;
            batch.construct(Operator::Not, &[foreign])
        });
        assert_eq!(
            foreign_error,
            Err(SessionError::Term(TermError::ForeignContext))
        );
        assert_eq!(session.stats(), before);

        let retired_error: Result<Term, SessionError> = session.with_term_batch(|batch| {
            batch.construct(Operator::BoolConst(true), &[])?;
            batch.construct(Operator::Apply(retired), &[])
        });
        assert_eq!(retired_error, Err(SessionError::RetiredDeclaration));
        assert_eq!(session.stats(), before);
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.apply(constant, &[]), Ok(old));
        assert_eq!(session.lookup_declaration("c"), Ok(constant));
        assert_eq!(session.lookup_sort("S"), Ok(sort));
    }

    #[test]
    fn batch_preserves_intern_hits_and_commits_success() {
        let mut session = Session::new();
        let truth = session.bool_const(true).unwrap();
        let before = session.stats();
        let generation = session.query_generation();
        let mut escaped = None;

        let failure: Result<(), SessionError> = session.with_term_batch(|batch| {
            assert_eq!(batch.construct(Operator::BoolConst(true), &[])?, truth);
            escaped = Some(batch.construct(Operator::BoolConst(false), &[])?);
            batch.construct(Operator::Not, &[])?;
            Ok(())
        });
        assert!(failure.is_err());
        assert_eq!(session.stats(), before);
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.bool_const(true), Ok(truth));

        let result: Result<Term, SessionError> = session.with_term_batch(|batch| {
            let false_term = batch.construct(Operator::BoolConst(false), &[])?;
            batch.construct(Operator::Or, &[truth, false_term])
        });
        let disjunction = result.unwrap();
        let children: Vec<Term> = session.term(disjunction).unwrap().arguments().collect();
        assert_eq!(children[0], truth);
        assert_ne!(children[1], escaped.unwrap());
        assert_eq!(session.bool_const(false), Ok(children[1]));
        assert_eq!(session.construct(Operator::Or, &children), Ok(disjunction));
        assert_eq!(
            session.term(escaped.unwrap()).err(),
            Some(SessionError::Term(TermError::StaleHandle))
        );
        assert_eq!(
            session.stats().storage.live_terms,
            before.storage.live_terms + 2
        );
        assert_eq!(session.query_generation(), generation);
    }

    #[test]
    fn nested_term_batches_use_independent_tail_boundaries() {
        let mut session = Session::new();
        let before = session.stats();
        let mut escaped_inner = None;
        let result: Result<Term, SessionError> = session.with_term_batch(|outer| {
            let truth = outer.construct(Operator::BoolConst(true), &[])?;
            let inner: Result<(), SessionError> = outer.with_term_batch(|inner| {
                escaped_inner = Some(inner.construct(Operator::BoolConst(false), &[])?);
                inner.construct(Operator::Not, &[])?;
                Ok(())
            });
            assert!(inner.is_err());
            assert_eq!(outer.term(truth)?.operator, Operator::BoolConst(true));
            let fresh = outer.construct(Operator::BoolConst(false), &[])?;
            assert_ne!(fresh, escaped_inner.unwrap());
            outer.construct(Operator::And, &[truth, fresh])
        });
        let conjunction = result.unwrap();
        assert_eq!(session.term(conjunction).unwrap().operator, Operator::And);
        assert_eq!(
            session.stats().storage.live_terms,
            before.storage.live_terms + 3
        );

        let committed = session.stats();
        let outer_error: Result<(), SessionError> = session.with_term_batch(|outer| {
            outer.with_term_batch(|inner| {
                inner.construct(Operator::Not, &[conjunction])?;
                Ok::<(), SessionError>(())
            })?;
            outer.construct(Operator::Not, &[])?;
            Ok(())
        });
        assert!(outer_error.is_err());
        assert_eq!(session.stats(), committed);
        assert!(session.term(conjunction).is_ok());
        assert!(session.term(escaped_inner.unwrap()).is_err());
    }

    #[test]
    fn nested_batch_rollback_rejects_warm_cached_handle_after_slot_reuse() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session
            .declare("retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();
        let stable = session.bool_const(true).unwrap();
        let mut escaped = None;

        let replacement = session
            .with_term_batch(|outer| {
                let inner: Result<(), SessionError> = outer.with_term_batch(|inner| {
                    let term = inner.construct(Operator::Not, &[stable])?;
                    assert_eq!(inner.term_sort(term), Ok(inner.bool_sort()));
                    escaped = Some(term);
                    Err(SessionError::InvalidAssumption(term))
                });
                assert!(inner.is_err());

                let replacement = outer.construct(Operator::And, &[stable, stable])?;
                let old = escaped.unwrap();
                assert_eq!(old.identity_key().3, replacement.identity_key().3);
                assert_ne!(old, replacement);
                assert_eq!(
                    outer.term_sort(old),
                    Err(SessionError::Term(TermError::StaleHandle))
                );
                assert_eq!(outer.term_sort(replacement), Ok(outer.bool_sort()));
                Ok::<Term, SessionError>(replacement)
            })
            .unwrap();
        assert_eq!(session.term_sort(replacement), Ok(session.bool_sort()));
        assert_eq!(
            session.construct(Operator::Not, &[escaped.unwrap()]),
            Err(SessionError::Term(TermError::StaleHandle))
        );
    }

    #[test]
    fn escaped_failed_term_is_rejected_after_slot_reuse() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let predicate = session.declare("p", &[], boolean).unwrap();
        session.push(1).unwrap();
        session.declare("retired", &[], boolean).unwrap();
        session.pop(1).unwrap();
        let before = session.stats();
        let generation = session.query_generation();
        let mut escaped = None;
        let failure: Result<(), SessionError> = session.with_term_batch(|batch| {
            escaped = Some(batch.construct(Operator::Apply(predicate), &[])?);
            batch.construct(Operator::Not, &[])?;
            Ok(())
        });
        assert!(failure.is_err());
        assert_eq!(session.stats(), before);
        let old = escaped.unwrap();
        let replacement = session.bool_const(true).unwrap();
        assert_ne!(old, replacement);

        let stale = SessionError::Term(TermError::StaleHandle);
        assert_eq!(session.term(old).err(), Some(stale.clone()));
        assert_eq!(session.construct(Operator::Not, &[old]), Err(stale.clone()));
        assert_eq!(session.assert(old, None), Err(stale.clone()));
        assert_eq!(
            session.prepare_query(&[old], CheckLimits::default()).err(),
            Some(stale)
        );
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.stats().active_assertions, 0);
        let newly_interned = session.apply(predicate, &[]).unwrap();
        assert_ne!(newly_interned, old);
        assert_eq!(session.lookup_declaration("p"), Ok(predicate));
    }

    #[test]
    fn deep_and_shared_terms_reuse_liveness_after_symbol_retirement() {
        fn visits(depth: usize, shared: bool) -> usize {
            let mut session = Session::new();
            let mut term = session.bool_const(true).unwrap();
            for _ in 0..depth {
                term = if shared {
                    session.construct(Operator::And, &[term, term]).unwrap()
                } else {
                    session.construct(Operator::Not, &[term]).unwrap()
                };
            }
            session.push(1).unwrap();
            session
                .declare("retired", &[], session.bool_sort())
                .unwrap();
            session.pop(1).unwrap();

            let before = session.live_term_walk_visits.load(Ordering::Relaxed);
            assert_eq!(session.term_sort(term), Ok(session.bool_sort()));
            for _ in 0..depth {
                term = if shared {
                    session.construct(Operator::And, &[term, term]).unwrap()
                } else {
                    session.construct(Operator::Not, &[term]).unwrap()
                };
                assert_eq!(session.term_sort(term), Ok(session.bool_sort()));
            }
            session.live_term_walk_visits.load(Ordering::Relaxed) - before
        }

        for shared in [false, true] {
            let smaller = visits(256, shared);
            let larger = visits(512, shared);
            assert!(smaller <= 257, "visited {smaller} nodes in smaller DAG");
            assert!(larger <= 513, "visited {larger} nodes in larger DAG");
            assert!(larger <= smaller * 2 + 1);
        }
    }

    #[test]
    fn command_rollback_invalidates_cached_term_after_slot_reuse() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session
            .declare("retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();
        let mut escaped = None;
        let failure: Result<(), SessionError> = session.with_command_terms(|session| {
            escaped = Some(
                session.with_term_batch(|batch| batch.construct(Operator::BoolConst(true), &[]))?,
            );
            Err(SessionError::InvalidAssumption(escaped.unwrap()))
        });
        assert!(failure.is_err());
        let old = escaped.unwrap();
        assert_eq!(
            session.term_sort(old),
            Err(SessionError::Term(TermError::UnknownHandle(
                crate::term::IdentityKind::Term
            )))
        );
        let replacement = session.bool_const(false).unwrap();
        assert_ne!(old, replacement);
        assert_eq!(
            session.term_sort(old),
            Err(SessionError::Term(TermError::StaleHandle))
        );
        assert_eq!(session.term_sort(replacement), Ok(session.bool_sort()));
    }

    #[test]
    fn liveness_cache_rejects_retired_descendants_in_original_walk_order() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session
            .declare("already_retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();

        let stable = session.bool_const(true).unwrap();
        session.push(1).unwrap();
        let sort = session.declare_sort("Scoped").unwrap();
        let scoped_constant = session.declare("scoped_constant", &[], sort).unwrap();
        let scoped_predicate = session
            .declare("scoped_predicate", &[], session.bool_sort())
            .unwrap();
        let element = session.apply(scoped_constant, &[]).unwrap();
        let sort_branch = session
            .construct(Operator::Equal, &[element, element])
            .unwrap();
        let predicate = session.apply(scoped_predicate, &[]).unwrap();
        let declaration_branch = session.construct(Operator::Not, &[predicate]).unwrap();
        let root = session
            .construct(Operator::And, &[sort_branch, declaration_branch])
            .unwrap();
        assert_eq!(session.term_sort(root), Ok(session.bool_sort()));
        session.pop(1).unwrap();

        assert_eq!(
            session.term_sort(root),
            Err(SessionError::RetiredDeclaration)
        );
        assert_eq!(
            session.construct(Operator::Not, &[root]),
            Err(SessionError::RetiredDeclaration)
        );
        assert_eq!(
            session.term_sort(sort_branch),
            Err(SessionError::RetiredSort)
        );
        assert_eq!(session.term_sort(stable), Ok(session.bool_sort()));

        let mut foreign = Session::new();
        let foreign_term = foreign.bool_const(true).unwrap();
        assert_eq!(
            session.construct(Operator::And, &[foreign_term, root]),
            Err(SessionError::Term(TermError::ForeignContext))
        );
        assert_eq!(
            session.construct(Operator::Apply(scoped_predicate), &[foreign_term]),
            Err(SessionError::RetiredDeclaration)
        );
    }

    #[test]
    fn liveness_cache_is_bounded_by_retained_terms_and_cleared_on_reset() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session
            .declare("retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();
        let stable = session.bool_const(true).unwrap();
        let keep = session.stats().storage.live_terms;

        for _ in 0..16 {
            let result: Result<(), SessionError> = session.with_term_batch(|batch| {
                let mut term = stable;
                for _ in 0..128 {
                    term = batch.construct(Operator::Not, &[term])?;
                }
                Err(SessionError::InvalidAssumption(term))
            });
            assert!(result.is_err());
            assert_eq!(session.stats().storage.live_terms, keep);
            let cache = session.live_term_cache.read().unwrap();
            assert!(cache.len() <= keep);
        }

        let live = session.construct(Operator::Not, &[stable]).unwrap();
        assert_eq!(session.term_sort(live), Ok(session.bool_sort()));
        session.reset_assertions().unwrap();
        assert_eq!(session.live_term_cache.read().unwrap().capacity(), 0);
        assert_eq!(session.term_sort(live), Ok(session.bool_sort()));
        session.reset().unwrap();
        assert_eq!(session.live_term_cache.read().unwrap().capacity(), 0);
        assert_eq!(
            session.term_sort(live),
            Err(SessionError::Term(TermError::StaleHandle))
        );
    }

    #[test]
    fn failed_batches_release_empty_liveness_cache_allocation() {
        let mut session = Session::new();
        session.push(1).unwrap();
        session
            .declare("retired", &[], session.bool_sort())
            .unwrap();
        session.pop(1).unwrap();

        for _ in 0..4 {
            let failure: Result<(), SessionError> = session.with_command_terms(|session| {
                session.with_term_batch(|batch| {
                    let mut term = batch.construct(Operator::BoolConst(true), &[])?;
                    for _ in 0..128 {
                        term = batch.construct(Operator::Not, &[term])?;
                    }
                    assert!(batch.session.live_term_cache.read().unwrap().capacity() >= 129);
                    Err(SessionError::InvalidAssumption(term))
                })
            });
            assert!(failure.is_err());
            assert_eq!(session.stats().storage.live_terms, 0);
            let cache = session.live_term_cache.read().unwrap();
            assert_eq!(cache.len(), 0);
            assert_eq!(cache.capacity(), 0);
        }
    }

    #[cfg(feature = "proofs")]
    fn finalizer_limits() -> SearchLimits {
        SearchLimits {
            steps: 1000,
            conflicts: 1000,
        }
    }

    #[cfg(feature = "proofs")]
    fn reusable_theory_query(proof_mode: ProofMode) -> (Session, Term, Term) {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode,
            ..SessionConfig::default()
        })
        .unwrap();
        session.legacy_engine = true;
        let (gate, q) = reusable_theory_terms(&mut session);
        (session, gate, q)
    }

    #[cfg(feature = "proofs")]
    fn reusable_theory_terms(session: &mut Session) -> (Term, Term) {
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let p_decl = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p_decl, &[a]).unwrap();
        let pb = session.apply(p_decl, &[b]).unwrap();
        let q_decl = session.declare("q", &[], session.bool_sort()).unwrap();
        let q = session.apply(q_decl, &[]).unwrap();
        let gate_decl = session.declare("gate", &[], session.bool_sort()).unwrap();
        let gate = session.apply(gate_decl, &[]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_gate = session.construct(Operator::Not, &[gate]).unwrap();
        for left in [pa, ab] {
            let clause = session.construct(Operator::Or, &[left, q]).unwrap();
            session.assert(clause, None).unwrap();
        }
        session.assert(not_pb, None).unwrap();
        let guarded = session.construct(Operator::Or, &[not_gate, not_q]).unwrap();
        session.assert(guarded, None).unwrap();
        (gate, q)
    }

    #[cfg(feature = "proofs")]
    fn assert_public_theory_reuse(proof_mode: ProofMode) {
        use crate::sat::SatClauseId;

        let (mut session, gate, q) = reusable_theory_query(proof_mode);
        assert_eq!(
            session.check(&[gate], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        let first_terminal = session.current_terminal().unwrap().clone();
        let producer = session.cached_search.as_ref().unwrap();
        let old_theory = producer.kernel().retained_theory_clauses();
        assert!(!old_theory.is_empty());
        let old_id = old_theory[0].id();
        let stats = producer.storage_stats();
        let learned_count = stats.active_learned + stats.retired_learned;
        let old_learned = (1..=u64::try_from(learned_count).unwrap())
            .filter_map(|number| {
                let id = SatClauseId::Learned(number);
                producer
                    .kernel()
                    .retain_clause(id)
                    .map(|clause| (id, clause))
            })
            .collect::<HashMap<_, _>>();
        assert!(!old_learned.is_empty());
        assert!(old_learned
            .values()
            .all(|clause| clause.is_checked_learned()));
        let old_occurrences = producer
            .kernel()
            .trail()
            .iter()
            .map(|event| event.occurrence)
            .collect::<HashSet<_>>();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let receiver = session.cached_search.as_ref().unwrap();
        let checked = receiver.checked_arc();
        let imported = receiver.kernel().retain_clause(old_id).unwrap();
        assert!(imported.transported_to(&checked));
        assert!(Arc::ptr_eq(
            imported.checked_theory().unwrap(),
            old_theory[0].checked_theory().unwrap()
        ));
        let receiving_trail = receiver.kernel().trail();
        let reused = receiving_trail.iter().find(|event| {
            event.reason.is_some_and(|id| {
                old_learned.get(&id).is_some_and(|old| {
                    receiver
                        .kernel()
                        .retain_clause(id)
                        .is_some_and(|current| current.same_origin(old))
                })
            }) && !old_occurrences.contains(&event.occurrence)
        });
        let reused = reused.expect("receiving propagation must consume old learned theory work");
        let reason = receiver
            .kernel()
            .reason_for(reused.occurrence)
            .unwrap()
            .unwrap();
        let index = receiving_trail
            .iter()
            .position(|event| event.occurrence == reused.occurrence)
            .unwrap();
        assert!(reason
            .earlier_false
            .iter()
            .all(|cause| receiving_trail[..index]
                .iter()
                .any(|event| event.occurrence == *cause)));
        #[cfg(feature = "proofs")]
        if proof_mode == ProofMode::Enabled {
            let proof = receiver
                .proof_store()
                .unwrap()
                .retain_checked(
                    &receiver.kernel().retain_clause(reason.clause).unwrap(),
                    &checked,
                )
                .unwrap();
            assert!(proof
                .theory_ancestors()
                .iter()
                .any(|theory| { Arc::ptr_eq(theory, old_theory[0].checked_theory().unwrap()) }));
        }
        let handle = session.current_model_handle().unwrap();
        assert_eq!(session.get_value(handle, q).unwrap().as_bool(), Some(true));
        let (mut fresh, _, fresh_q) = reusable_theory_query(proof_mode);
        assert_eq!(
            fresh.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(
            fresh
                .get_value(fresh.current_model_handle().unwrap(), fresh_q)
                .unwrap()
                .as_bool(),
            Some(true)
        );
        assert_eq!(
            session.check(&[gate], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert_eq!(
            session.get_value(handle, q),
            Err(ModelAccessError::StaleModel)
        );
        let third_terminal = session.current_terminal().unwrap().clone();
        assert!(session.cached_search.is_some());
        drop(session);
        drop(old_theory);
        #[cfg(feature = "proofs")]
        if proof_mode == ProofMode::Enabled {
            first_terminal.check_original_unsat().unwrap();
            third_terminal.check_original_unsat().unwrap();
        }
        #[cfg(not(feature = "proofs"))]
        {
            drop(first_terminal);
            drop(third_terminal);
        }
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn public_checks_consume_retained_theory_work() {
        assert_public_theory_reuse(ProofMode::Disabled);
    }

    #[cfg(feature = "proofs")]
    fn assert_compatible_check_retention(proof_mode: ProofMode) {
        use crate::sat::SatClauseId;

        const REBIND_COUNT: usize = 650;
        let (mut session, gate, q) = reusable_theory_query(proof_mode);
        assert_eq!(
            session.check(&[gate], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        let (mut fresh_unsat, fresh_gate, _) = reusable_theory_query(proof_mode);
        assert_eq!(
            fresh_unsat.check(&[fresh_gate], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        #[cfg(feature = "proofs")]
        if proof_mode == ProofMode::Enabled {
            fresh_unsat
                .current_terminal()
                .unwrap()
                .check_original_unsat()
                .unwrap();
        }
        drop(fresh_unsat);
        let original_terminal = session.current_terminal().unwrap().clone();
        let producer = session.cached_search.as_ref().unwrap();
        let original_theory = producer.kernel().retained_theory_clauses();
        let theory_id = original_theory[0].id();
        let old_learned = (1..=u64::try_from(producer.storage_stats().active_learned).unwrap())
            .find_map(|number| {
                producer
                    .kernel()
                    .retain_clause(SatClauseId::Learned(number))
            })
            .expect("producer learned from theory");
        let original_kernel = producer.kernel().identity();
        let mut clauses = Vec::with_capacity(REBIND_COUNT);
        let mut captures = Vec::with_capacity(REBIND_COUNT);
        #[cfg(feature = "proofs")]
        let mut admissions = Vec::with_capacity(REBIND_COUNT);

        for cycle in 0..REBIND_COUNT {
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Sat),
                "cycle {cycle}"
            );
            let receiver = session.cached_search.as_ref().unwrap();
            assert!(original_kernel.same_kernel(&receiver.kernel().identity()));
            let checked = receiver.checked_arc();
            let imported = receiver.kernel().retain_clause(theory_id).unwrap();
            assert!(imported.transported_to(&checked), "cycle {cycle}");
            assert!(Arc::ptr_eq(
                imported.checked_theory().unwrap(),
                original_theory[0].checked_theory().unwrap()
            ));
            clauses.push(imported.ownership_probe());
            captures.push(Arc::downgrade(&checked));
            #[cfg(feature = "proofs")]
            if proof_mode == ProofMode::Enabled {
                admissions.push(receiver.proof_store().unwrap().admission_probe().unwrap());
            }
        }

        let live_origins = clauses.iter().map(|probe| probe.live().0).sum::<usize>();
        let live_transports = clauses.iter().map(|probe| probe.live().1).sum::<usize>();
        let live_captures = captures
            .iter()
            .filter(|capture| capture.strong_count() > 0)
            .count();
        assert_eq!((live_origins, live_transports, live_captures), (1, 1, 1));
        #[cfg(feature = "proofs")]
        if proof_mode == ProofMode::Enabled {
            assert_eq!(
                admissions
                    .iter()
                    .filter(|admission| admission.strong_count() > 0)
                    .count(),
                1
            );
        }

        let receiver = session.cached_search.as_ref().unwrap();
        let late_checked = receiver.checked_arc();
        assert!(receiver
            .kernel()
            .retain_clause(theory_id)
            .unwrap()
            .transported_to(&late_checked));
        let trail = receiver.kernel().trail();
        let event = trail
            .iter()
            .find(|event| event.reason == Some(old_learned.id()))
            .expect("late query consumes the original learned reason");
        assert!(receiver
            .kernel()
            .retain_clause(event.reason.unwrap())
            .unwrap()
            .same_origin(&old_learned));
        let reason = receiver
            .kernel()
            .reason_for(event.occurrence)
            .unwrap()
            .unwrap();
        assert!(reason.earlier_false.iter().all(|cause| receiver
            .kernel()
            .trail()
            .iter()
            .any(|earlier| earlier.occurrence == *cause)));
        #[cfg(feature = "proofs")]
        let late_proof = if proof_mode == ProofMode::Enabled {
            Some(
                receiver
                    .proof_store()
                    .unwrap()
                    .retain_checked(
                        &receiver.kernel().retain_clause(theory_id).unwrap(),
                        &late_checked,
                    )
                    .unwrap(),
            )
        } else {
            None
        };
        let handle = session.current_model_handle().unwrap();
        let value = session.get_value(handle, q).unwrap();
        let (mut fresh, _, fresh_q) = reusable_theory_query(proof_mode);
        assert_eq!(
            fresh.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(
            value.as_bool(),
            fresh
                .get_value(fresh.current_model_handle().unwrap(), fresh_q)
                .unwrap()
                .as_bool()
        );
        drop(session);
        drop(original_theory);
        drop(old_learned);
        #[cfg(feature = "proofs")]
        if let Some(proof) = late_proof {
            proof.check(&late_checked).unwrap();
            original_terminal.check_original_unsat().unwrap();
        }
        #[cfg(not(feature = "proofs"))]
        drop(original_terminal);
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn compatible_public_checks_bound_transport_ownership() {
        assert_compatible_check_retention(ProofMode::Disabled);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn compatible_public_checks_bound_proof_admission_ownership() {
        assert_compatible_check_retention(ProofMode::Enabled);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn public_checks_consume_retained_theory_proof() {
        assert_public_theory_reuse(ProofMode::Enabled);
    }

    #[cfg(feature = "proofs")]
    fn add_scoped_ite(session: &mut Session, q: Term) -> [Term; 2] {
        session.push(1).unwrap();
        let sort = session.lookup_sort("U").unwrap();
        let a = session.declare("scoped_a", &[], sort).unwrap();
        let b = session.declare("scoped_b", &[], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let selected = session.construct(Operator::Ite, &[q, a, b]).unwrap();
        let equality = session.construct(Operator::Equal, &[selected, a]).unwrap();
        session.assert(equality, None).unwrap();
        let ra = session.declare("ra", &[], session.bool_sort()).unwrap();
        let rb = session.declare("rb", &[], session.bool_sort()).unwrap();
        let rc = session.declare("rc", &[], session.bool_sort()).unwrap();
        let ra = session.apply(ra, &[]).unwrap();
        let rb = session.apply(rb, &[]).unwrap();
        let rc = session.apply(rc, &[]).unwrap();
        let not_ra = session.construct(Operator::Not, &[ra]).unwrap();
        let not_rb = session.construct(Operator::Not, &[rb]).unwrap();
        let not_rc = session.construct(Operator::Not, &[rc]).unwrap();
        for terms in [[not_ra, not_rb, rc], [not_ra, not_rb, not_rc]] {
            let clause = session.construct(Operator::Or, &terms).unwrap();
            session.assert(clause, None).unwrap();
        }
        [ra, rb]
    }

    #[cfg(target_os = "linux")]
    #[cfg(feature = "proofs")]
    fn process_rss_kib() -> usize {
        let rollup = std::fs::read_to_string("/proc/self/smaps_rollup").unwrap();
        let line = rollup
            .lines()
            .find(|line| line.starts_with("Rss:"))
            .unwrap();
        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    }

    #[cfg(target_os = "linux")]
    #[cfg(feature = "proofs")]
    fn stateful_churn(proof_mode: ProofMode, reduction_enabled: bool) {
        use crate::sat::SatClauseId;

        const CYCLES: usize = 1_000;
        const EXPECTED_FORCED_RETIREMENTS: usize = 3;
        let (mut session, mut gate, mut q) = reusable_theory_query(proof_mode);
        session.reduction_enabled = reduction_enabled;
        let mut first_learning = None;
        let mut max_retired_learned = 0;
        let mut scoped_pair = None;
        let mut clause_probes = Vec::new();
        let mut capture_probes = Vec::new();
        #[cfg(feature = "proofs")]
        let mut admission_probes = Vec::new();
        for cycle in 0..CYCLES {
            let prior_kernel = session
                .cached_search
                .as_ref()
                .map(|search| search.kernel().identity());
            match cycle {
                600 | 700 => {
                    scoped_pair = Some(add_scoped_ite(&mut session, q));
                    session.restart_quota = Some(1);
                }
                650 | 750 => {
                    session.pop(1).unwrap();
                    scoped_pair = None;
                }
                800 => {
                    session.reset_assertions().unwrap();
                    (gate, q) = reusable_theory_terms(&mut session);
                }
                900 => {
                    session
                        .reset_with_config(SessionConfig {
                            proof_mode,
                            ..SessionConfig::default()
                        })
                        .unwrap();
                    (gate, q) = reusable_theory_terms(&mut session);
                }
                _ => {}
            }
            let (mut fresh, fresh_gate, fresh_q) = reusable_theory_query(proof_mode);
            fresh.reduction_enabled = reduction_enabled;
            fresh.restart_quota = (cycle >= 600).then_some(1);
            let fresh_pair = ((600..650).contains(&cycle) || (700..750).contains(&cycle))
                .then(|| add_scoped_ite(&mut fresh, fresh_q));
            let kind = if cycle >= 600 && cycle % 50 == 47 {
                3
            } else if cycle >= 600 && cycle % 50 == 48 {
                4
            } else if scoped_pair.is_some() && cycle % 13 == 2 {
                5
            } else if cycle == 0 || (cycle >= 600 && cycle % 7 == 0) {
                1
            } else if cycle >= 600 && cycle % 7 == 1 {
                2
            } else {
                0
            };
            let (actual, expected) = match kind {
                1 => (
                    session.check(&[gate], CheckLimits::default()),
                    fresh.check(&[fresh_gate], CheckLimits::default()),
                ),
                2 => {
                    let not_gate = session.construct(Operator::Not, &[gate]).unwrap();
                    let fresh_not_gate = fresh.construct(Operator::Not, &[fresh_gate]).unwrap();
                    (
                        session.check(&[not_gate], CheckLimits::default()),
                        fresh.check(&[fresh_not_gate], CheckLimits::default()),
                    )
                }
                3 => {
                    let invalid = session.bool_const(true).unwrap();
                    let fresh_invalid = fresh.bool_const(true).unwrap();
                    (
                        session.check(&[invalid], CheckLimits::default()),
                        fresh.check(&[fresh_invalid], CheckLimits::default()),
                    )
                }
                4 => {
                    let limits = CheckLimits {
                        timeout: Some(Duration::ZERO),
                        ..CheckLimits::default()
                    };
                    (session.check(&[], limits.clone()), fresh.check(&[], limits))
                }
                5 => (
                    session.check(&scoped_pair.unwrap(), CheckLimits::default()),
                    fresh.check(&fresh_pair.unwrap(), CheckLimits::default()),
                ),
                _ => (
                    session.check(&[], CheckLimits::default()),
                    fresh.check(&[], CheckLimits::default()),
                ),
            };
            match kind {
                3 => assert!(
                    matches!(
                        actual,
                        Err(CheckError::Input(SessionError::InvalidAssumption(_)))
                    ),
                    "cycle {cycle}: {actual:?}"
                ),
                4 => assert_eq!(
                    actual,
                    Ok(CheckStatus::Unknown(UnknownReason::Stopped(
                        StopReason::TimedOut
                    ))),
                    "cycle {cycle}"
                ),
                1 | 5 => assert_eq!(actual, Ok(CheckStatus::Unsat), "cycle {cycle}"),
                _ => assert_eq!(actual, Ok(CheckStatus::Sat), "cycle {cycle}"),
            }
            match (&actual, &expected) {
                (
                    Err(CheckError::Input(SessionError::InvalidAssumption(_))),
                    Err(CheckError::Input(SessionError::InvalidAssumption(_))),
                ) if kind == 3 => {}
                _ => assert_eq!(actual, expected, "cycle {cycle}"),
            }
            if [600, 650, 700, 750, 800, 900].contains(&cycle) {
                let prior = prior_kernel.unwrap();
                let current = session.cached_search.as_ref().unwrap().kernel().identity();
                assert!(!prior.same_kernel(&current), "cycle {cycle}");
            }
            if actual == Ok(CheckStatus::Sat) {
                let model = session.current_model_handle().unwrap();
                let fresh_model = fresh.current_model_handle().unwrap();
                assert_eq!(
                    session.get_value(model, q).unwrap().as_bool(),
                    fresh.get_value(fresh_model, fresh_q).unwrap().as_bool(),
                    "cycle {cycle}"
                );
                for assertion in session.assertions() {
                    assert_eq!(
                        session.get_value(model, assertion.term).unwrap().as_bool(),
                        Some(true),
                        "cycle {cycle}"
                    );
                }
                for assertion in fresh.assertions() {
                    assert_eq!(
                        fresh
                            .get_value(fresh_model, assertion.term)
                            .unwrap()
                            .as_bool(),
                        Some(true),
                        "cycle {cycle}"
                    );
                }
            } else if actual == Ok(CheckStatus::Unsat) && proof_mode == ProofMode::Enabled {
                #[cfg(feature = "proofs")]
                {
                    session
                        .current_terminal()
                        .unwrap()
                        .check_original_unsat()
                        .unwrap();
                    fresh
                        .current_terminal()
                        .unwrap()
                        .check_original_unsat()
                        .unwrap();
                }
            }
            if cycle == 0 {
                let search = session.cached_search.as_ref().unwrap();
                let stats = search.storage_stats();
                let old_learned = (1..=u64::try_from(stats.active_learned + stats.retired_learned)
                    .unwrap())
                    .filter_map(|number| {
                        let id = SatClauseId::Learned(number);
                        search.kernel().retain_clause(id).map(|clause| (id, clause))
                    })
                    .collect::<HashMap<_, _>>();
                assert!(!old_learned.is_empty());
                let occurrences = search
                    .kernel()
                    .trail()
                    .iter()
                    .map(|event| event.occurrence)
                    .collect::<HashSet<_>>();
                first_learning = Some((old_learned, occurrences));
            }
            if cycle == 1 {
                let (old_learned, occurrences) = first_learning.take().unwrap();
                let receiver = session.cached_search.as_ref().unwrap();
                assert!(receiver.kernel().trail().iter().any(|event| {
                    !occurrences.contains(&event.occurrence)
                        && event.reason.is_some_and(|id| {
                            old_learned.get(&id).is_some_and(|old| {
                                receiver
                                    .kernel()
                                    .retain_clause(id)
                                    .is_some_and(|current| current.same_origin(old))
                            })
                        })
                }));
            }
            if let Some(search) = session.cached_search.as_ref() {
                if let Some(clause) = search.kernel().retained_theory_clauses().first() {
                    clause_probes.push(clause.ownership_probe());
                }
                capture_probes.push(Arc::downgrade(&search.checked_arc()));
                #[cfg(feature = "proofs")]
                if let Some(probe) = search
                    .proof_store()
                    .and_then(|store| store.admission_probe())
                {
                    admission_probes.push(probe);
                }
            }
            max_retired_learned = max_retired_learned.max(
                session
                    .cached_search
                    .as_ref()
                    .map_or(0, |search| search.storage_stats().retired_learned),
            );
            if cycle % 100 == 0 || cycle == CYCLES - 1 {
                let stats = session.stats();
                let search = session.cached_search.as_ref().map(Search::storage_stats);
                let (live_origins, live_transports) = clause_probes
                    .iter()
                    .map(|probe| probe.live())
                    .fold((0, 0), |(origins, transports), (origin, transport)| {
                        (origins + origin, transports + transport)
                    });
                let live_captures = capture_probes
                    .iter()
                    .filter(|capture| capture.strong_count() > 0)
                    .count();
                #[cfg(feature = "proofs")]
                let live_admissions = admission_probes
                    .iter()
                    .filter(|admission| admission.strong_count() > 0)
                    .count();
                #[cfg(not(feature = "proofs"))]
                let live_admissions = 0;
                eprintln!("CHURN version=2 mode={proof_mode:?} reduction={reduction_enabled} cycle={cycle} rss_kib={} active_clauses={} active_learned={} retired_learned={} max_retired_learned={max_retired_learned} proof_source={:?} proof_learned={:?} proof_theory={:?} live_probe_origins={live_origins} live_probe_transports={live_transports} live_probe_captures={live_captures} live_probe_admissions={live_admissions} live_terms={} retired_terms={} visible_terms={} hidden_terms={}", process_rss_kib(), search.map_or(0, |s| s.active_clauses), search.map_or(0, |s| s.active_learned), search.map_or(0, |s| s.retired_learned), search.and_then(|s| s.retained_proof_source), search.and_then(|s| s.retained_proof_learned), search.and_then(|s| s.retained_proof_theory), stats.storage.live_terms, stats.storage.retired_terms, stats.visible_terms, stats.retired_terms);
                assert!(live_origins <= 1, "cycle {cycle}");
                assert!(live_transports <= 1, "cycle {cycle}");
                assert!(live_captures <= 2, "cycle {cycle}");
                assert!(live_admissions <= 1, "cycle {cycle}");
                if cycle <= 500 {
                    let expected_transports = usize::from(cycle > 0);
                    assert_eq!(
                        (live_origins, live_transports),
                        (1, expected_transports),
                        "cycle {cycle}"
                    );
                    assert!((1..=2).contains(&live_captures), "cycle {cycle}");
                    if proof_mode == ProofMode::Enabled {
                        if cycle == 0 {
                            assert_eq!(live_admissions, 0);
                        } else {
                            assert!((1..=2).contains(&live_admissions), "cycle {cycle}");
                        }
                    }
                }
            }
        }
        if reduction_enabled {
            assert_eq!(max_retired_learned, EXPECTED_FORCED_RETIREMENTS);
        } else {
            assert_eq!(max_retired_learned, 0);
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[cfg(feature = "proofs")]
    fn stateful_churn_reduction_enabled() {
        stateful_churn(ProofMode::Disabled, true);
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[cfg(feature = "proofs")]
    fn stateful_churn_reduction_disabled() {
        stateful_churn(ProofMode::Disabled, false);
    }

    #[cfg(all(target_os = "linux", feature = "proofs"))]
    #[test]
    fn stateful_churn_proof_reduction_enabled() {
        stateful_churn(ProofMode::Enabled, true);
    }

    #[cfg(all(target_os = "linux", feature = "proofs"))]
    #[test]
    fn stateful_churn_proof_reduction_disabled() {
        stateful_churn(ProofMode::Enabled, false);
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn rejected_cached_backend_rebuilds_once_and_stops_leave_no_cache() {
        let (mut session, p) = asserted_atom();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let old_model = session.current_model_handle().unwrap();
        let (mut alien, _) = asserted_atom();
        assert_eq!(
            alien.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        session.cached_search = alien.cached_search.take();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(
            session.get_value(old_model, p),
            Err(ModelAccessError::StaleModel)
        );
        assert_eq!(
            session
                .cached_search
                .as_ref()
                .unwrap()
                .checked_arc()
                .encoding()
                .snapshot()
                .owner(),
            session.identity()
        );
        let invalid = session.bool_const(true).unwrap();
        assert_eq!(
            session.check(&[invalid], CheckLimits::default()),
            Err(CheckError::Input(SessionError::InvalidAssumption(invalid)))
        );
        assert!(session.cached_search.is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        assert_eq!(
            session.check(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                }
            ),
            Ok(CheckStatus::Unknown(UnknownReason::Stopped(
                StopReason::Cancelled
            )))
        );
        assert!(session.cached_search.is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(
            session
                .get_value(session.current_model_handle().unwrap(), p)
                .unwrap()
                .as_bool(),
            Some(true)
        );
    }

    #[cfg(feature = "proofs")]
    fn asserted_atom() -> (Session, Term) {
        let mut session = Session::new();
        session.legacy_engine = true;
        let predicate = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(predicate, &[]).unwrap();
        session.assert(p, None).unwrap();
        (session, p)
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn finalizer_commits_real_sat_and_default_unsat_once_per_admission() {
        let (mut session, p) = asserted_atom();
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let generation = ready.snapshot().unwrap().generation();
        assert_eq!(session.check_status(), None);
        assert_eq!(
            session
                .finalize_prepared_check(ready, finalizer_limits())
                .unwrap(),
            CheckStatus::Sat
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(session.current_result().unwrap().tag.generation, generation);
        let model = session.current_model().unwrap();
        assert_eq!(model.value(p), Some(model.boolean(true)));
        assert!(session.current_terminal().is_none());

        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        session.assert(not_p, None).unwrap();
        assert_eq!(session.check_status(), None);
        assert!(session.current_model().is_none());
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(ready, finalizer_limits())
                .unwrap(),
            CheckStatus::Unsat
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
        assert!(session.current_model().is_none());
        assert!(session.current_terminal().is_some());
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn finalizer_rejects_foreign_and_stale_owned_terminal_captures() {
        let (mut source, p) = asserted_atom();
        let not_p = source.construct(Operator::Not, &[p]).unwrap();
        source.assert(not_p, None).unwrap();
        let prepared = source
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let proposal =
            Session::propose_ready(snapshot.clone(), &control, finalizer_limits()).unwrap();
        let owned = match &proposal {
            ResultKind::RootUnsat(root) => root.owned(),
            ResultKind::ConditionalUnsat(conflict) => conflict.owned().unwrap(),
            _ => panic!("contradictory checked assertions should have an owned terminal"),
        };
        assert!(owned.same_capture(&snapshot));

        let mut foreign = Session::new();
        let foreign_capture = foreign
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let foreign_snapshot = foreign_capture.snapshot().unwrap();
        assert!(matches!(
            Session::check_unsat_terminal(owned, foreign_snapshot, &control),
            Err(ProducerFailure::Invalid(FinalizeError::WrongCapture))
        ));

        let newer = source
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let newer_snapshot = newer.snapshot().unwrap();
        assert!(matches!(
            Session::check_unsat_terminal(owned, newer_snapshot, &control),
            Err(ProducerFailure::Invalid(FinalizeError::WrongCapture))
        ));
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn stopped_and_stale_prepared_checks_never_publish_an_old_artifact() {
        let (mut session, p) = asserted_atom();
        let first = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(first, finalizer_limits())
                .unwrap(),
            CheckStatus::Sat
        );
        let old_generation = session.query_generation();

        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let stopped = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert!(stopped.snapshot().is_none());
        assert!(session.query_generation() > old_generation);
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        let delayed = stopped;
        let current = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(current, finalizer_limits())
                .unwrap(),
            CheckStatus::Sat
        );
        assert!(matches!(
            session.finalize_prepared_check(delayed, finalizer_limits()),
            Err(FinalizeError::Session(SessionError::StaleQuery))
        ));
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert!(session.current_model().unwrap().value(p).is_some());

        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let stopped = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(stopped, finalizer_limits())
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
        );
        assert_eq!(
            session.check_status(),
            Some(CheckStatus::Unknown(UnknownReason::Stopped(
                StopReason::Cancelled
            )))
        );
        assert!(session.current_model().is_none());
        assert!(session.current_terminal().is_none());
        assert_eq!(session.stats().active_assertions, 1);
    }

    #[test]
    fn final_poll_replaces_validated_sat_with_unknown_and_postcommit_stop_keeps_sat() {
        let modes = [
            ProofMode::Disabled,
            #[cfg(feature = "proofs")]
            ProofMode::Enabled,
        ];
        for mode in modes {
            for outcome in 0..3 {
                let mut session = Session::try_with_config(SessionConfig {
                    proof_mode: mode,
                    ..SessionConfig::default()
                })
                .unwrap();
                let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
                let p = session.apply(declaration, &[]).unwrap();
                session.assert(p, None).unwrap();
                let not_p = session.construct(Operator::Not, &[p]).unwrap();
                if outcome == 1 {
                    session.assert(not_p, None).unwrap();
                }
                let assumptions = if outcome == 2 { vec![not_p] } else { vec![] };
                let expected = if outcome == 0 {
                    CheckStatus::Sat
                } else {
                    CheckStatus::Unsat
                };
                for stop_before_commit in [true, false] {
                    let prior_status = session.check_status();
                    let prior_stats = session.check_stats().map(ToString::to_string);
                    let cancellation = CancellationToken::new();
                    let ready = session
                        .prepare_controlled_query(
                            &assumptions,
                            CheckLimits {
                                cancellation: Some(cancellation.clone()),
                                ..CheckLimits::default()
                            },
                        )
                        .unwrap();
                    assert_eq!(session.check_status(), prior_status);
                    assert_eq!(session.check_stats().map(ToString::to_string), prior_stats);
                    let commits = session.result_commits;
                    let barrier = std::sync::Barrier::new(2);
                    let status = std::thread::scope(|scope| {
                        let worker = scope.spawn(|| {
                            barrier.wait();
                            cancellation.cancel();
                            barrier.wait();
                        });
                        let status = session
                            .finalize_prepared_check_with_hook(
                                ready,
                                #[cfg(feature = "proofs")]
                                finalizer_limits(),
                                |_| {
                                    if stop_before_commit {
                                        barrier.wait();
                                        barrier.wait();
                                    }
                                },
                            )
                            .unwrap();
                        if !stop_before_commit {
                            barrier.wait();
                            barrier.wait();
                        }
                        worker.join().unwrap();
                        status
                    });
                    let expected = if stop_before_commit {
                        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
                    } else {
                        expected
                    };
                    assert_eq!(status, expected);
                    assert_eq!(session.check_status(), Some(expected));
                    assert_eq!(session.result_commits, commits + 1);
                    assert!(session.check_stats().is_some());
                    if stop_before_commit {
                        assert!(session.current_model_handle().is_none());
                        #[cfg(feature = "proofs")]
                        {
                            assert!(session.current_terminal().is_none());
                            assert!(session.cached_search.is_none());
                        }
                    } else if outcome == 0 {
                        let handle = session.current_model_handle().unwrap();
                        assert_eq!(session.get_value(handle, p).unwrap().as_bool(), Some(true));
                        #[cfg(feature = "proofs")]
                        assert_eq!(session.cached_search.is_some(), mode == ProofMode::Enabled);
                    } else {
                        assert!(session.current_model_handle().is_none());
                        #[cfg(feature = "proofs")]
                        {
                            assert_eq!(session.cached_search.is_some(), mode == ProofMode::Enabled);
                            if mode == ProofMode::Enabled {
                                assert!(session
                                    .current_terminal()
                                    .unwrap()
                                    .check_original_unsat()
                                    .is_ok());
                            }
                        }
                    }
                }
                assert_eq!(
                    session.check(&assumptions, CheckLimits::default()),
                    Ok(expected)
                );
            }
        }
    }

    #[test]
    fn certificate_veto_discards_conclusive_proposals_without_publishing_artifacts() {
        let modes = [
            ProofMode::Disabled,
            #[cfg(feature = "proofs")]
            ProofMode::Enabled,
        ];
        for mode in modes {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let falsity = session.bool_const(false).unwrap();
            session.assert(falsity, None).unwrap();
            let cancellation = CancellationToken::new();
            let prepared = session
                .prepare_controlled_query(
                    &[],
                    CheckLimits {
                        cancellation: Some(cancellation.clone()),
                        ..CheckLimits::default()
                    },
                )
                .unwrap();
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let mut stats = CheckStats::default();
            let proposal = if mode == ProofMode::Enabled {
                #[cfg(feature = "proofs")]
                {
                    let (kind, search) = Session::propose_ready_inner(
                        snapshot,
                        &control,
                        finalizer_limits(),
                        None,
                        |_| None,
                        true,
                        None,
                    )
                    .unwrap();
                    ProposedResult {
                        kind,
                        search: Some(Box::new(search)),
                    }
                }
                #[cfg(not(feature = "proofs"))]
                {
                    unreachable!()
                }
            } else {
                let answer = engine::encode::solve(
                    &snapshot,
                    &control,
                    stats.engine.insert(EngineStats::default()),
                );
                ProposedResult::new(
                    Session::propose_engine_answer::<std::convert::Infallible>(
                        snapshot, &control, &mut stats, answer,
                    )
                    .unwrap(),
                )
            };
            assert_eq!(proposal.kind.status(), CheckStatus::Unsat);
            #[cfg(feature = "proofs")]
            assert_eq!(proposal.search.is_some(), mode == ProofMode::Enabled);
            let decision = FinalDecision::Proposed(proposal).veto_certificate();
            let commits = session.result_commits;
            assert_eq!(
                session
                    .finalize_decision(
                        tag,
                        Some(&control),
                        stats,
                        Instant::now(),
                        Ok(decision),
                        |_| cancellation.cancel()
                    )
                    .map_err(CheckError::from),
                Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
            );
            assert_eq!(
                session.check_status(),
                Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
            );
            assert_eq!(session.result_commits, commits + 1);
            assert!(session.current_model_handle().is_none());
            assert!(session.check_stats().is_some());
            assert!(!session.is_unusable());
            assert!(matches!(session.backend_health, BackendHealth::Rebuild));
            #[cfg(feature = "proofs")]
            {
                assert!(session.current_terminal().is_none());
                assert!(session.cached_search.is_none());
            }
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert!(matches!(session.backend_health, BackendHealth::Ready));
            #[cfg(feature = "proofs")]
            assert_eq!(session.cached_search.is_some(), mode == ProofMode::Enabled);
        }
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn proof_incomplete_keeps_reason_under_late_stop_and_discards_search() {
        let (mut session, _) = asserted_atom();
        let cancellation = CancellationToken::new();
        let prepared = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation.clone()),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let checked = Arc::new(
            crate::encoding_check::check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let mut search = Search::new(
            &checked,
            &[],
            SearchLimits {
                steps: 0,
                conflicts: 0,
            },
        )
        .unwrap();
        let outcome = search.run_owned_candidate().unwrap();
        assert!(matches!(outcome, SearchOutcome::Incomplete(_)));
        let kind =
            Session::propose_proof_outcome(&snapshot, &control, outcome, &mut |_| None).unwrap();
        let commits = session.result_commits;
        assert_eq!(
            session
                .finalize_decision(
                    tag,
                    Some(&control),
                    CheckStats::default(),
                    Instant::now(),
                    Ok(FinalDecision::Proposed(ProposedResult {
                        kind,
                        search: Some(Box::new(search)),
                    })),
                    |_| cancellation.cancel()
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
        );
        assert_eq!(session.result_commits, commits + 1);
        assert!(session.cached_search.is_none());
        assert!(session.current_terminal().is_none());
        assert!(session.current_model_handle().is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
    }

    fn inject_check_fault(session: &mut Session, error: FinalizeError) -> CheckError {
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let tag = prepared.admission.result_tag();
        let (_, control) = prepared.into_ready().unwrap();
        let commits = session.result_commits;
        let error = session
            .finalize_decision(
                tag,
                Some(&control),
                CheckStats::default(),
                Instant::now(),
                Err(ProducerFailure::Invalid(error)),
                |_| panic!("fault reached precommit"),
            )
            .map_err(CheckError::from)
            .unwrap_err();
        assert_eq!(session.result_commits, commits);
        assert!(session.check_status().is_none());
        assert!(session.check_stats().is_none());
        assert!(session.current_model_handle().is_none());
        #[cfg(feature = "proofs")]
        {
            assert!(session.cached_search.is_none());
            assert!(session.current_terminal().is_none());
        }
        error
    }

    #[test]
    fn internal_finalize_fault_invalidates_prior_model_and_named_core_for_rebuild() {
        for config in named_core_configs() {
            let mut sat = Session::try_with_config(config).unwrap();
            let truth = sat.bool_const(true).unwrap();
            assert_eq!(sat.check(&[], CheckLimits::default()), Ok(CheckStatus::Sat));
            let handle = sat.current_model_handle().unwrap();
            inject_check_fault(&mut sat, FinalizeError::Model(ModelError::WrongCapture));
            assert!(matches!(sat.backend_health, BackendHealth::Rebuild));
            assert_eq!(
                sat.get_value(handle, truth),
                Err(ModelAccessError::StaleModel)
            );
            let mut unsat = named_core_session(config);
            assert_eq!(
                unsat.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            let core = unsat.named_core_check().unwrap();
            inject_check_fault(&mut unsat, FinalizeError::Model(ModelError::WrongCapture));
            assert!(matches!(unsat.backend_health, BackendHealth::Rebuild));
            assert_eq!(
                unsat.validate_named_core_check(core),
                Err(NamedCoreAccessError::NoCurrentCheck)
            );
        }
    }

    #[test]
    fn failed_rebuild_latches_unusable_session_until_full_reset() {
        for reset_config in [false, true] {
            for phase in [
                CheckPhase::Model,
                CheckPhase::OriginalEvaluation,
                CheckPhase::EncodingCheck,
            ] {
                let mut session = Session::new();
                let falsity = session.bool_const(false).unwrap();
                session.assert(falsity, None).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Unsat)
                );
                assert_eq!(
                    inject_check_fault(
                        &mut session,
                        FinalizeError::Model(ModelError::WrongCapture)
                    ),
                    CheckError::Internal(CheckPhase::Model)
                );
                assert!(!session.is_unusable());
                let fault = match phase {
                    CheckPhase::Model => FinalizeError::Model(ModelError::WrongCapture),
                    CheckPhase::OriginalEvaluation => {
                        FinalizeError::OriginalEvaluation(ModelEvalError::FalseAssumption(0))
                    }
                    CheckPhase::EncodingCheck => {
                        FinalizeError::Artifact(ArtifactError::AnswerContextMismatch)
                    }
                    _ => unreachable!(),
                };
                assert_eq!(
                    inject_check_fault(&mut session, fault),
                    CheckError::Internal(phase)
                );
                assert!(session.is_unusable());
                let generation = session.query_generation();
                let cancellation = CancellationToken::new();
                cancellation.cancel();
                for limits in [
                    CheckLimits::default(),
                    CheckLimits {
                        cancellation: Some(cancellation),
                        ..CheckLimits::default()
                    },
                ] {
                    assert_eq!(
                        session.check(&[falsity], limits),
                        Err(CheckError::Unusable(phase))
                    );
                    assert_eq!(session.query_generation(), generation);
                }
                let prepared = session
                    .prepare_controlled_query(&[], CheckLimits::default())
                    .unwrap();
                assert_eq!(
                    session.check_prepared(prepared),
                    Err(CheckError::Unusable(phase))
                );
                session.push(1).unwrap();
                session.pop(1).unwrap();
                assert!(session.is_unusable());
                session.reset_assertions().unwrap();
                assert!(session.is_unusable());
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Err(CheckError::Unusable(phase))
                );
                if reset_config {
                    session.reset_with_config(SessionConfig::default()).unwrap();
                } else {
                    session.reset().unwrap();
                }
                assert!(!session.is_unusable());
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Sat)
                );
            }
        }
    }

    #[test]
    fn cold_capture_fault_invalidates_prior_model_and_latches_capture_phase() {
        let mut session = Session::new();
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let mut alien = Session::new();
        let foreign = alien.bool_const(false).unwrap();
        session.scopes[0].assertions[0].term = foreign;
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Internal(CheckPhase::Capture))
        );
        assert!(!session.is_unusable());
        assert!(matches!(session.backend_health, BackendHealth::Rebuild));
        assert!(session.check_status().is_none());
        assert_eq!(
            session.get_value(handle, truth),
            Err(ModelAccessError::StaleModel)
        );
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Internal(CheckPhase::Capture))
        );
        assert!(session.is_unusable());
        let generation = session.query_generation();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Unusable(CheckPhase::Capture))
        );
        assert_eq!(session.query_generation(), generation);
        session.reset().unwrap();
        assert!(!session.is_unusable());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
    }

    #[test]
    fn certificate_veto_failed_cold_rebuild_latches_actual_fault() {
        let mut session = Session::new();
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let tag = prepared.admission.result_tag();
        let (_, control) = prepared.into_ready().unwrap();
        assert_eq!(
            session
                .finalize_decision(
                    tag,
                    Some(&control),
                    CheckStats::default(),
                    Instant::now(),
                    Ok(FinalDecision::CertificateRejected),
                    |_| {}
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::CertificateRejected)
        );
        assert_eq!(
            inject_check_fault(
                &mut session,
                FinalizeError::OriginalEvaluation(ModelEvalError::FalseAssumption(0))
            ),
            CheckError::Internal(CheckPhase::OriginalEvaluation)
        );
        assert!(session.is_unusable());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Unusable(CheckPhase::OriginalEvaluation))
        );
    }

    #[test]
    fn stops_and_input_errors_do_not_latch_failed_rebuild() {
        let reasons = [
            StopReason::Cancelled,
            StopReason::TimedOut,
            StopReason::ResourceExhausted(crate::check_control::ResourceKind::IdentityCapacity),
        ];
        for reason in reasons {
            let mut session = Session::new();
            assert_eq!(
                inject_check_fault(&mut session, FinalizeError::Model(ModelError::WrongCapture)),
                CheckError::Internal(CheckPhase::Model)
            );
            let invalid = session.bool_const(true).unwrap();
            assert_eq!(
                session.check(&[invalid], CheckLimits::default()),
                Err(CheckError::Input(SessionError::InvalidAssumption(invalid)))
            );
            assert!(!session.is_unusable());
            assert!(matches!(session.backend_health, BackendHealth::Rebuild));
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let tag = prepared.admission.result_tag();
            let (_, control) = prepared.into_ready().unwrap();
            assert_eq!(
                session
                    .finalize_decision(
                        tag,
                        Some(&control),
                        CheckStats::default(),
                        Instant::now(),
                        Err(ProducerFailure::Stopped(reason)),
                        |_| {}
                    )
                    .unwrap(),
                CheckStatus::Unknown(UnknownReason::Stopped(reason))
            );
            assert!(!session.is_unusable());
            assert_eq!(
                inject_check_fault(&mut session, FinalizeError::Model(ModelError::WrongCapture)),
                CheckError::Internal(CheckPhase::Model)
            );
            assert!(!session.is_unusable());
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Sat)
            );
        }
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn finalizer_discards_invalid_encoding_and_recovers_with_real_next_check() {
        let (mut session, p) = asserted_atom();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert!(session.cached_search.is_some());
        let mut ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let uncaptured_term = session.construct(Operator::Not, &[p]).unwrap();
        match &mut ready.state {
            PreparedCheckState::Ready(ready) => ready
                .snapshot
                .replace_assertion_term_for_test(uncaptured_term),
            PreparedCheckState::Stopped(_) | PreparedCheckState::Incomplete => {
                panic!("unlimited capture stopped")
            }
        }
        assert!(
            matches!(session.finalize_prepared_check(ready, finalizer_limits()),
            Err(FinalizeError::Encoding(EncodingError::InvalidSnapshot(term))) if term == uncaptured_term)
        );
        assert_eq!(session.check_status(), None);
        assert!(session.check_stats().is_none());
        assert!(session.cached_search.is_none());
        assert!(session.current_model().is_none());
        assert_eq!(session.stats().active_assertions, 1);
        assert_eq!(session.assertions().next().unwrap().term, p);
        let mut ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        match &mut ready.state {
            PreparedCheckState::Ready(ready) => ready
                .snapshot
                .replace_assertion_term_for_test(uncaptured_term),
            PreparedCheckState::Stopped(_) | PreparedCheckState::Incomplete => {
                panic!("unlimited capture stopped")
            }
        }
        assert_eq!(
            session.check_prepared(ready),
            Err(CheckError::Internal(CheckPhase::Encoding))
        );
        assert_eq!(session.check_status(), None);
        assert!(session.is_unusable());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Err(CheckError::Unusable(CheckPhase::Encoding))
        );
        session.reset().unwrap();
        assert!(!session.is_unusable());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn encoding_stop_is_unknown_and_following_public_check_recovers() {
        let (mut session, p) = asserted_atom();
        let polls = Rc::new(Cell::new(0usize));
        let stop_at = Rc::new(Cell::new(usize::MAX));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let polls = Rc::clone(&polls);
            let stop_at = Rc::clone(&stop_at);
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= stop_at.get() {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        let prepared = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert!(prepared.snapshot().is_some());
        stop_at.set(polls.get() + 2);
        assert_eq!(
            session
                .finalize_prepared_check(prepared, finalizer_limits())
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
        );
        assert!(session.current_model_handle().is_none());
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(
            session
                .get_value(session.current_model_handle().unwrap(), p)
                .unwrap()
                .as_bool(),
            Some(true)
        );
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn finalizer_maps_exact_search_resource_stops_to_unknown_without_artifacts() {
        let (mut session, _) = asserted_atom();
        for steps in [0, 1] {
            let ready = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            assert_eq!(
                session
                    .finalize_prepared_check(
                        ready,
                        SearchLimits {
                            steps,
                            conflicts: 100
                        },
                    )
                    .unwrap(),
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Steps
                )))
            );
            assert!(session.current_model().is_none());
            assert!(session.current_terminal().is_none());
        }
    }

    #[test]
    #[cfg(feature = "proofs")]
    fn rejected_input_foreign_check_and_mutations_preserve_or_clear_current_result() {
        let (mut session, p) = asserted_atom();
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(ready, finalizer_limits())
                .unwrap(),
            CheckStatus::Sat
        );
        let generation = session.query_generation();
        let _not_p = session.construct(Operator::Not, &[p]).unwrap();
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        let invalid = session.bool_const(true).unwrap();
        assert!(matches!(
            session.prepare_controlled_query(&[invalid], CheckLimits::default()),
            Err(SessionError::InvalidAssumption(_))
        ));
        assert_eq!(session.query_generation(), generation);
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));

        let mut foreign = Session::new();
        let foreign_ready = foreign
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert!(matches!(
            session.finalize_prepared_check(foreign_ready, finalizer_limits()),
            Err(FinalizeError::Session(SessionError::ForeignQuery))
        ));
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));

        session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(session.check_status(), None);
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        session
            .finalize_prepared_check(ready, finalizer_limits())
            .unwrap();
        session.push(1).unwrap();
        assert_eq!(session.check_status(), None);
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        session
            .finalize_prepared_check(ready, finalizer_limits())
            .unwrap();
        session.pop(1).unwrap();
        assert_eq!(session.check_status(), None);
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        session
            .finalize_prepared_check(ready, finalizer_limits())
            .unwrap();
        session.reset().unwrap();
        assert_eq!(session.check_status(), None);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn enabled_unsat_commits_only_after_original_theorem() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let positive = session.assert(p, None).unwrap();
        let negative = session.assert(not_p, None).unwrap();
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(ready, finalizer_limits())
                .unwrap(),
            CheckStatus::Unsat
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
        let theorem = session
            .current_terminal()
            .unwrap()
            .check_original_unsat()
            .unwrap();
        assert_eq!(theorem.used_assertions(), &[positive, negative]);
        assert!(theorem.used_assumptions().is_empty());
        assert_eq!(session.stats().active_assertions, 2);
        session.reset_assertions().unwrap();
        let declaration = session.declare("q", &[], session.bool_sort()).unwrap();
        let q = session.apply(declaration, &[]).unwrap();
        session.assert(q, None).unwrap();
        let ready = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check(ready, finalizer_limits())
                .unwrap(),
            CheckStatus::Sat
        );
        assert!(session.current_model().is_some());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn enabled_original_replay_stop_is_unknown_and_postcommit_answer_wins() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        run_command(&mut session, "(declare-const p Bool)");
        run_command(
            &mut session,
            "(define-fun contradiction () Bool (and p (not p)))",
        );
        run_command(&mut session, "(assert contradiction)");
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let snapshot = prepared.snapshot().unwrap().clone();
        let proposal_calls = Rc::new(Cell::new(0usize));
        let complete = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&proposal_calls);
                move || {
                    calls.set(calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        let proposal =
            Session::propose_ready(snapshot.clone(), &complete, finalizer_limits()).unwrap();
        let owned = match &proposal {
            ResultKind::RootUnsat(root) => root.owned(),
            ResultKind::ConditionalUnsat(conflict) => conflict.owned().unwrap(),
            _ => panic!("contradictory definition must produce UNSAT"),
        };
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert!(session.cached_search.is_some());
        let injected = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let replacement_term = session.bool_const(true).unwrap();
        assert!(matches!(
            session.finalize_prepared_check_with_terminal_hook(
                injected,
                finalizer_limits(),
                |owned| {
                    let mut altered = owned.clone();
                    altered.replace_capture_assertion_term_for_test(replacement_term);
                    Some(altered)
                },
            ),
            Err(FinalizeError::Terminal(ConflictError::InvalidProof))
        ));
        assert_eq!(session.check_status(), None);
        assert!(session.cached_search.is_none());
        assert!(session.current_terminal().is_none());
        let theorem_calls = Rc::new(Cell::new(0usize));
        let theorem_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&theorem_calls);
                move || {
                    calls.set(calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        let theorem = owned
            .check_original_unsat_controlled(&theorem_control)
            .unwrap();
        let source_calls = Rc::new(Cell::new(0usize));
        let source_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&source_calls);
                move || {
                    calls.set(calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        crate::original_proof_check::check_assertion_controlled(
            theorem.snapshot(),
            theorem.used_assertions()[0],
            &source_control,
        )
        .unwrap();
        assert!(source_calls.get() > 6);
        assert!(proposal_calls.get() > theorem_calls.get() + 6);
        let construction_stop_at = proposal_calls.get() - theorem_calls.get() - 2;
        let construction_calls = Rc::new(Cell::new(0usize));
        let construction_limits = CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        };
        let construction_control = CheckControl::with_test_clock(&construction_limits, {
            let calls = Rc::clone(&construction_calls);
            move || {
                let next = calls.get() + 1;
                calls.set(next);
                if next >= construction_stop_at {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(
                &[],
                construction_limits,
                construction_control,
            )
            .unwrap();
        assert!(stopped.snapshot().is_some());
        construction_calls.set(0);
        assert_eq!(
            session
                .finalize_prepared_check(stopped, finalizer_limits())
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
        );
        assert_eq!(construction_calls.get(), construction_stop_at);
        assert!(session.current_terminal().is_none());

        let stop_at = proposal_calls.get() - source_calls.get() / 2;
        assert!(stop_at > proposal_calls.get() - theorem_calls.get());
        let calls = Rc::new(Cell::new(0usize));
        let limits = CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                let next = calls.get() + 1;
                calls.set(next);
                if next >= stop_at {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert!(stopped.snapshot().is_some());
        calls.set(0);
        assert_eq!(
            session
                .finalize_prepared_check(stopped, finalizer_limits())
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), stop_at);
        assert!(session.current_terminal().is_none());

        let inside = CancellationToken::new();
        let cancel_at = Rc::new(Cell::new(usize::MAX));
        let calls = Rc::new(Cell::new(0usize));
        let limits = CheckLimits {
            timeout: Some(Duration::MAX),
            cancellation: Some(inside.clone()),
        };
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            let cancel_at = Rc::clone(&cancel_at);
            let inside = inside.clone();
            move || {
                let next = calls.get() + 1;
                calls.set(next);
                if next == cancel_at.get() - 1 {
                    inside.cancel();
                }
                Duration::ZERO
            }
        });
        let stopped = session
            .prepare_controlled_query_inputs_with_control(&[], limits, control)
            .unwrap();
        assert!(stopped.snapshot().is_some());
        calls.set(0);
        cancel_at.set(stop_at);
        assert_eq!(
            session
                .finalize_prepared_check(stopped, finalizer_limits())
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
        );
        assert_eq!(calls.get(), stop_at - 1);
        assert!(session.current_terminal().is_none());

        let cancellation = CancellationToken::new();
        let prepared = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation.clone()),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert_eq!(
            session
                .finalize_prepared_check_with_hook(prepared, finalizer_limits(), |_| {
                    cancellation.cancel()
                })
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
        );
        assert!(session.current_terminal().is_none());

        let later = CancellationToken::new();
        assert_eq!(
            session
                .check(
                    &[],
                    CheckLimits {
                        cancellation: Some(later.clone()),
                        ..CheckLimits::default()
                    }
                )
                .unwrap(),
            CheckStatus::Unsat
        );
        later.cancel();
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
        assert!(session
            .current_terminal()
            .unwrap()
            .check_original_unsat()
            .is_ok());
    }

    #[test]
    fn check_stats_display_one_truncated_attribute_per_statistic() {
        let legacy = CheckStats {
            prepare_time: Duration::from_micros(1_500),
            total_time: Duration::new(2, 30_000_999),
            ..CheckStats::default()
        };
        assert_eq!(
            legacy.to_string(),
            "(:time 2.030000 :prepare-time 0.001500)"
        );
        let engine = CheckStats {
            validate_time: Duration::from_nanos(999),
            engine: Some(EngineStats {
                search_time: Duration::from_millis(12),
                dag_nodes: 9,
                sat: SolverStats {
                    conflicts: 7,
                    ..SolverStats::default()
                },
                euf: EufStats {
                    explanations: 3,
                    ..EufStats::default()
                },
                ..EngineStats::default()
            }),
            ..legacy
        }
        .to_string();
        assert!(
            engine.starts_with("(:time 2.030000 :prepare-time 0.001500 :dag-time 0.000000 "),
            "{engine}"
        );
        for pair in [
            " :search-time 0.012000 ",
            " :validate-time 0.000000 ",
            " :dag-nodes 9 ",
            " :conflicts 7 ",
        ] {
            assert!(engine.contains(pair), "{pair}: {engine}");
        }
        assert!(engine.ends_with(" :euf-explanations 3)"), "{engine}");
    }

    #[test]
    fn sat_check_parks_remains_in_arena() {
        let mut session = Session::new();
        session.check(&[], CheckLimits::default()).unwrap();
        assert!(
            session.parked_remains(),
            "the sat check's remains must be parked in the arena"
        );
    }

    #[test]
    fn unsat_check_parks_remains_in_arena() {
        let mut session = Session::new();
        let falsity = session.bool_const(false).unwrap();
        session.assert(falsity, None).unwrap();
        session.check(&[], CheckLimits::default()).unwrap();
        assert!(
            session.parked_remains(),
            "the unsat check's remains must be parked in the arena"
        );
    }

    #[test]
    fn parked_remains_hold_exactly_the_small_fields() {
        let mut session = Session::new();
        session.check(&[], CheckLimits::default()).unwrap();
        let arena = session.ir.read().expect("IR arena lock poisoned");
        let remains = arena
            .parked_remains_for_test()
            .expect("the check parks its remains");
        assert!(
            crate::engine::sat::Solver::<
                crate::engine::theory::NoTheory,
                crate::certify::DisabledCertificateSink,
            >::park_holds_small_fields_only(remains),
            "the park must hold exactly the six small engine fields, including the binary watch lists"
        );
    }

    fn park_two_check_statuses(session: &mut Session) -> Vec<CheckStatus> {
        let mut statuses = vec![session.check(&[], CheckLimits::default()).unwrap()];
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        statuses.push(session.check(&[], CheckLimits::default()).unwrap());
        statuses
    }

    #[test]
    fn second_check_after_park_matches_fresh_sessions() {
        let mut parked = Session::new();
        let statuses = park_two_check_statuses(&mut parked);
        assert!(statuses.iter().all(|&status| status == CheckStatus::Sat));
        let seen = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        assert!(
            !seen.is_empty() && seen.iter().all(|&slot_empty| slot_empty),
            "each engine search must start with the arena slot empty; saw {seen:?}"
        );
        let stats = parked.stats();

        let mut fresh = Session::new();
        let fresh_statuses = park_two_check_statuses(&mut fresh);
        assert_eq!(statuses, fresh_statuses);
        assert_eq!(stats, fresh.stats());
    }

    #[test]
    fn previous_check_remains_freed_before_next_engine_search() {
        let mut session = Session::new();
        session.check(&[], CheckLimits::default()).unwrap();
        assert!(
            session.parked_remains(),
            "the first check parks its remains"
        );
        let _ = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        session.check(&[], CheckLimits::default()).unwrap();
        let seen = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        assert!(
            !seen.is_empty() && seen.iter().all(|&slot_empty| slot_empty),
            "the slot must be empty when each engine search of the second check starts; saw {seen:?}"
        );
        assert!(
            session.parked_remains(),
            "the second check parks its own remains"
        );
    }

    #[test]
    fn many_checks_hold_at_most_one_parked_remain() {
        let before =
            crate::check_control::PARK_DROP_COUNT.load(std::sync::atomic::Ordering::SeqCst);
        let mut session = Session::new();
        for _ in 0..100 {
            session.check(&[], CheckLimits::default()).unwrap();
            assert!(
                session.parked_remains(),
                "the arena slot holds the check's remains after each check"
            );
        }
        drop(session);
        let dropped = crate::check_control::PARK_DROP_COUNT
            .load(std::sync::atomic::Ordering::SeqCst)
            - before;
        assert!(
            dropped >= 100,
            "the slot's remains must be freed by the session's ordinary drop; saw {dropped}"
        );
    }

    fn park_child_drops(output: &std::process::Output) -> usize {
        output
            .stderr
            .windows(b"park-dropped".len())
            .filter(|window| *window == b"park-dropped")
            .count()
    }

    fn run_park_child(test: &str, mode: &str) -> std::process::Output {
        std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("AXIOM_PARK_TEST_CHILD", mode)
            .env("AXIOM_PARK_DROP_PROBE", "1")
            .output()
            .unwrap()
    }

    #[test]
    fn parked_remains_not_freed_before_process_exit_sat() {
        if std::env::var_os("AXIOM_PARK_TEST_CHILD").is_some() {
            let mut session = Session::new();
            let status = session.check(&[], CheckLimits::default()).unwrap();
            assert_eq!(status, CheckStatus::Sat);
            assert!(session.parked_remains(), "the check must park its remains");
            // The binary's exit path skips the session's drop; skip it here too.
            std::mem::forget(session);
            std::process::exit(0);
        }
        let output = run_park_child(
            "session::tests::parked_remains_not_freed_before_process_exit_sat",
            "exit-sat",
        );
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(
            park_child_drops(&output),
            0,
            "the remains must not be freed on the exit path: {output:?}"
        );
    }

    #[test]
    fn parked_remains_not_freed_before_process_exit_unsat() {
        if std::env::var_os("AXIOM_PARK_TEST_CHILD").is_some() {
            let mut session = Session::new();
            let falsity = session.bool_const(false).unwrap();
            session.assert(falsity, None).unwrap();
            let status = session.check(&[], CheckLimits::default()).unwrap();
            assert_eq!(status, CheckStatus::Unsat);
            assert!(session.parked_remains(), "the check must park its remains");
            // The binary's exit path skips the session's drop; skip it here too.
            std::mem::forget(session);
            std::process::exit(0);
        }
        let output = run_park_child(
            "session::tests::parked_remains_not_freed_before_process_exit_unsat",
            "exit-unsat",
        );
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(
            park_child_drops(&output),
            0,
            "the remains must not be freed on the exit path: {output:?}"
        );
    }

    #[test]
    fn previous_check_remains_freed_exactly_once_between_checks() {
        if std::env::var_os("AXIOM_PARK_TEST_CHILD").is_some() {
            let mut session = Session::new();
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert!(
                session.parked_remains(),
                "the second check must park its remains"
            );
            std::process::exit(0);
        }
        let output = run_park_child(
            "session::tests::previous_check_remains_freed_exactly_once_between_checks",
            "reclaim",
        );
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(
            park_child_drops(&output),
            1,
            "the first check's remains must be freed exactly once, before the second check: {output:?}"
        );
    }

    #[test]
    fn timed_out_check_parks_nothing() {
        let mut session = Session::new();
        let falsity = session.bool_const(false).unwrap();
        session.assert(falsity, None).unwrap();
        let limits = CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        };
        let status = session.check(&[], limits).unwrap();
        assert!(
            matches!(
                status,
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
            ),
            "a check cut off by its time limit must report unknown; got {status:?}"
        );
        assert!(
            !session.parked_remains(),
            "a stopped check must dispose its solver without parking"
        );
    }

    #[test]
    fn cancelled_check_parks_nothing() {
        let mut session = Session::new();
        let falsity = session.bool_const(false).unwrap();
        session.assert(falsity, None).unwrap();
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let limits = CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        };
        let status = session.check(&[], limits).unwrap();
        assert!(
            matches!(
                status,
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
            ),
            "a cancelled check must report unknown; got {status:?}"
        );
        assert!(
            !session.parked_remains(),
            "a cancelled check must dispose its solver without parking"
        );
    }

    #[test]
    fn memory_refused_check_parks_until_the_next_check() {
        // The memory hook fires at commit, after the engine already answered, so the
        // refused check parks its remains; the next check's reclaim frees them before
        // that search.
        let mut session = Session::new();
        let first = session.check(&[], CheckLimits::default()).unwrap();
        assert_eq!(first, CheckStatus::Sat, "the first check answers sat");
        let before = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        assert!(
            before.iter().all(|&empty| empty),
            "the sat search must start while the arena slot is empty"
        );
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let status = session
            .finalize_prepared_check_with_hook(
                prepared,
                #[cfg(feature = "proofs")]
                finalizer_limits(),
                |control| {
                    let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
                },
            )
            .unwrap();
        assert!(
            matches!(
                status,
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Memory
                )))
            ),
            "a memory-refused check must report unknown; got {status:?}"
        );
        assert!(
            session.parked_remains(),
            "the answered engine must park its remains even when commit refuses the answer"
        );
        let after = crate::engine::encode::take_engine_search_slot_empty_observations_for_test();
        assert!(
            after.iter().all(|&empty| empty) && !after.is_empty(),
            "the refused check's search must start only after the previous remains were freed"
        );
    }
}

#[cfg(feature = "certify")]
mod named_core;
#[cfg(feature = "certify")]
pub use named_core::{core_command, CoreCommand, NamedCoreRefusal};

mod array;
mod array_model;
pub use array::ArrayUnknownReason;

#[allow(
    dead_code,
    reason = "Array syntax elaboration has only an internal test entry."
)]
mod array_syntax;

#[cfg(test)]
pub(crate) use array_syntax::InternalArrayElaborationError;

mod bit_vector;

mod bit_vector_solve;

mod quantified_bv_ground;
pub(crate) use quantified_bv_ground::{
    decide as decide_quantified_bv_ground, CheckedGround as CheckedQuantifiedBvGround,
    Outcome as QuantifiedBvGroundOutcome,
};

mod uf_bit_vector;
