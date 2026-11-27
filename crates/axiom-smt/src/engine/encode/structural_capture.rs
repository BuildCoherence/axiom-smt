use super::*;
use crate::certify::{CheckBinding, FreshTermId, QfUfOrbitBlockId, ScopeId};
use crate::engine::retained::ReplayIncompatibility;
use crate::engine::sat;

pub(super) enum SubmissionDisposition {
    Committed,
    Search(Box<[Lit]>),
}

pub(super) trait CaptureStorage: Default + Send + 'static {
    #[cfg(test)]
    fn enable_observation(&mut self) {}
    #[allow(dead_code, reason = "Current readiness is fenced.")]
    fn mutation_epoch(&self) -> u64 {
        0
    }
    #[allow(dead_code, reason = "Retained checking hooks compile without certify.")]
    fn record_storage_mutation(&mut self) {}
    #[allow(dead_code, reason = "The retained store census is fenced.")]
    fn has_transient_store(&self, _body: &[Lit], _artifact: ArtifactId) -> bool {
        false
    }

    #[allow(dead_code, reason = "The retained terminal is fenced.")]
    fn record_search_terminal(&mut self, _event: sat::certificate::SearchTerminal) {}
    #[allow(dead_code, reason = "The retained terminal is fenced.")]
    fn search_terminal(&self) -> Option<&sat::certificate::SearchTerminal> {
        None
    }

    fn record(
        &mut self,
        rule: &CertificateRule,
        handle: AcceptedStepId,
        recipe: IntroductionRecipe,
        binding: &CheckBinding,
        disposition: SubmissionDisposition,
    );
    fn reject(&mut self, reason: ReplayIncompatibility);
    fn failure(&self) -> Option<ReplayIncompatibility>;
    fn record_metadata(
        &mut self,
        _: AcceptedStepId,
        _: &ArtifactMeta,
    ) -> Result<(), ReplayIncompatibility> {
        Ok(())
    }
    fn record_clause(
        &mut self,
        _: AcceptedClauseId,
        _: ClauseSource,
        _: ArtifactId,
    ) -> Result<(), ReplayIncompatibility> {
        Ok(())
    }
    /// Drop submissions that will not be linked to a store.
    fn clear_transient_pending(&mut self) {}
    /// At the end of solve, append the surviving search-time records to the introductions in
    /// creation order and assign the record each of their links names.
    fn promote_transient(&mut self) {}
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Retire the oldest live store of a body: a stored transient clause left the database.
    fn transient_clause_deleted(&mut self, _body: &[Lit], _artifact: ArtifactId) {}
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_recorded(&mut self, _literal: Lit, _body: &[Lit], _artifact: ArtifactId) {}
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_retired(&mut self, _literal: Lit) {}
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Link every pending submission whose raw literals match the stored body to the stored artifact.
    fn store_transient_link(
        &mut self,
        _store: super::super::sat::certificate::TransientStore,
        _artifact: ArtifactId,
        _registry: &super::super::artifact::ArtifactRegistry,
        _poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), TransientLinkError> {
        Ok(())
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn capture_artifact(
        &mut self,
        _: ArtifactId,
        _: &super::super::artifact::ArtifactRegistry,
        _: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), super::super::artifact::ArtifactInspectionError> {
        Ok(())
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn record_normalization(&mut self, _: super::super::sat::certificate::RootNormalization) {}
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Record the local context id under which this check's clauses are inserted.
    fn record_local_context(&mut self, _id: ArtifactId) {}
    fn audit_structure(
        &self,
        _snapshot: &QuerySnapshot,
        _control: &crate::check_control::CheckControl,
    ) -> Result<(), super::super::retained::RetainedPreparationError> {
        Ok(())
    }
    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    fn graph(&self) -> Option<&StructuralCapture> {
        None
    }
    fn seal(&mut self) -> Option<StructuralCapture> {
        None
    }
    fn introductions(&self) -> &[IntroductionRecipe];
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
    fn search<P: sat::certificate::ProofPolicy, R: CapturePolicy<Storage = Self>>(
        solver: &mut Solver<TheoryHub<UfOnly>, CheckingCertificate<'_, P, R>>,
        assumptions: &[Lit],
        stop: &mut dyn FnMut() -> bool,
    ) -> SolveResult
    where
        Self: Sized,
    {
        solver.solve(assumptions, stop)
    }
    /// The order in which the owner's check takes the members of an orbit.
    fn member_order(&self) -> symmetry::MemberOrder {
        symmetry::MemberOrder::Ascending
    }
}

// The retention type selects capture storage and source at monomorphization.
// Fresh owners use `()`, so neither field nor either capture branch costs them work.
pub(super) trait CapturePolicy {
    const RETAIN: bool;
    type Source<'a>;
    type Storage: CaptureStorage;
    fn source(snapshot: &QuerySnapshot) -> Self::Source<'_>;
    fn prepare(
        storage: &Self::Storage,
        source: &Self::Source<'_>,
        rule: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility>;
}

impl CaptureStorage for () {
    fn record(
        &mut self,
        _: &CertificateRule,
        _: AcceptedStepId,
        _: IntroductionRecipe,
        _: &CheckBinding,
        _: SubmissionDisposition,
    ) {
    }
    fn reject(&mut self, _: ReplayIncompatibility) {}
    fn failure(&self) -> Option<ReplayIncompatibility> {
        None
    }
    fn introductions(&self) -> &[IntroductionRecipe] {
        &[]
    }
}

impl CapturePolicy for () {
    const RETAIN: bool = false;
    type Source<'a> = ();
    type Storage = ();
    fn source(_: &QuerySnapshot) -> Self::Source<'_> {}
    fn prepare(
        _: &(),
        _: &(),
        _: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
        Ok(None)
    }
}

impl CapturePolicy for crate::engine::retained::RetainedTables {
    const RETAIN: bool = true;
    type Source<'a> = &'a QuerySnapshot;
    type Storage = StructuralCapture;
    fn source(snapshot: &QuerySnapshot) -> Self::Source<'_> {
        snapshot
    }
    fn prepare(
        storage: &StructuralCapture,
        source: &Self::Source<'_>,
        rule: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
        storage.prepare(source, rule)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum CapturedTerm {
    Original(IrId),
    Derived(usize),
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(super) enum IntroductionRecipe {
    Root {
        occurrence: InputOccurrence,
        clauses: Box<[Box<[Lit]>]>,
        lowered: bool,
    },
    OriginalRoot {
        occurrence: InputOccurrence,
        term: CapturedTerm,
    },
    Rewrite {
        rule: RewriteRuleId,
        from: CapturedTerm,
        to: CapturedTerm,
        premises: Box<[usize]>,
        scope: usize,
    },
    Conjunct {
        premise: usize,
        path: Box<[u32]>,
        term: CapturedTerm,
    },
    TermIte {
        term: CapturedTerm,
        clauses: Box<[Box<[Lit]>]>,
        scope: usize,
    },
    Proxy {
        variable: Var,
        term: CapturedTerm,
        source: Lit,
        clauses: Box<[Box<[Lit]>]>,
        scope: usize,
    },
    ImpliedEquality {
        source: InputOccurrence,
        clause: Box<[Lit]>,
        scope: usize,
    },
    Orbit(Box<CapturedOrbit>),
    Theory(Box<CapturedTheory>),
    TrustedLearned {
        clause: Box<[CapturedLiteral]>,
        scope: Option<usize>,
    },
    Delete {
        clauses: Box<[(usize, u32)]>,
    },
    Final {
        premise: usize,
        requested: UnsatEvidenceLevel,
    },
    Scope {
        support: Box<[crate::session::AssertionId]>,
        assumptions: Box<[CapturedAssumption]>,
    },
    Definition {
        variable: Var,
        term: CapturedTerm,
        direction: DefinitionDirection,
        auxiliaries: Box<[(Var, CapturedTerm)]>,
        clauses: Box<[Box<[Lit]>]>,
        scope: usize,
    },
    DefaultEncoding {
        term: CapturedTerm,
        literal: Lit,
        direction: DefinitionDirection,
        auxiliaries: Box<[(Var, CapturedTerm)]>,
        clauses: Box<[Box<[Lit]>]>,
        scope: usize,
    },
    Term {
        sort: crate::term::Sort,
        operator: Operator,
        arguments: Box<[CapturedTerm]>,
    },
    Atom {
        variable: Var,
        term: CapturedTerm,
    },
    EqualityAtom {
        variable: Var,
        left: CapturedTerm,
        right: CapturedTerm,
    },
    Alias {
        term: CapturedTerm,
        literal: Lit,
    },
    EqualityAlias {
        left: CapturedTerm,
        right: CapturedTerm,
        literal: Lit,
    },
    ReflexiveEquality {
        left: CapturedTerm,
        right: CapturedTerm,
        literal: Lit,
    },
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(super) struct CapturedAssumption {
    pub(super) ordinal: u32,
    pub(super) term: CapturedTerm,
    pub(super) atom: CapturedTerm,
    pub(super) negated: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CapturedAtom {
    Term(CapturedTerm),
    SatVariable(Var),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CapturedLiteral {
    pub(super) atom: CapturedAtom,
    pub(super) positive: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CapturedUfTerm {
    Term(CapturedTerm),
    Bool(bool),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CapturedUfNode {
    Term(CapturedTerm),
    Bool(bool),
    Equality([CapturedUfTerm; 2]),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CapturedUfStep {
    Congruence {
        left: CapturedUfNode,
        right: CapturedUfNode,
        swapped: bool,
    },
    EqualityTrue {
        node: CapturedUfNode,
    },
    EqualityFalse {
        node: CapturedUfNode,
    },
    EqualityArguments {
        node: CapturedUfNode,
    },
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(super) struct CapturedTheory {
    pub(super) clause: Box<[CapturedLiteral]>,
    pub(super) literals: Box<[CapturedUfNode]>,
    pub(super) steps: Box<[CapturedUfStep]>,
    pub(super) scope: Option<usize>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(super) struct CapturedOrbit {
    pub(super) rule: crate::certify::OrbitRuleId,
    pub(super) block: usize,
    pub(super) position: u32,
    pub(super) members: Box<[CapturedTerm]>,
    pub(super) transposition: Box<[CapturedTerm]>,
    pub(super) cycle: Box<[CapturedTerm]>,
    pub(super) range_premise: usize,
    pub(super) candidate: CapturedTerm,
    pub(super) fresh: CapturedTerm,
    pub(super) clause: Box<[CapturedLiteral]>,
}

/// The key of a live store: the body's raw literals sorted (duplicates kept) and the artifact.
type LiveStoreKey = (Box<[Lit]>, ArtifactId);

impl StructuralCapture {
    pub(super) fn input_revision(&self) -> Option<CaptureRevision> {
        let revisions = [
            self.introductions.revision,
            self.fresh.revision,
            self.scopes.revision,
            self.steps.revision,
            self.blocks.revision,
            self.binding.revision,
            self.metadata.revision,
            self.clauses.revision,
            self.links.revision,
            self.pending.revision,
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            self.artifacts.revision,
            #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
            0,
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            self.artifact_indices.revision,
            #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
            0,
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            self.normalizations.revision,
            #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
            0,
        ];
        if revisions.contains(&u64::MAX) {
            return None;
        }
        Some(CaptureRevision {
            identity: self.input_identity.clone(),
            revisions,
            local_context: self.local_context,
        })
    }
    #[cfg(test)]
    pub(super) fn damage_audited_owner_for_test(&mut self) {
        self.audited.get_mut().unwrap().as_mut().unwrap().owner += 1;
    }

    #[cfg(test)]
    pub(super) fn damage_audited_arena_for_test(&mut self) {
        self.audited.get_mut().unwrap().as_mut().unwrap().arena += 1;
    }

    #[cfg(test)]
    pub(super) fn damage_introduction_without_revision_for_test(&mut self) {
        self.introductions.value[0] = IntroductionRecipe::Alias {
            term: CapturedTerm::Derived(usize::MAX),
            literal: Lit(0),
        };
    }

    #[cfg(test)]
    pub(in crate::engine) fn add_same_producer_store_for_test(
        &mut self,
        body: &[Lit],
        artifact: ArtifactId,
    ) {
        let link = self.links.iter().find(|link| link.artifact == artifact && matches!(&link.target, TransientLinkTarget::Clause(raw) if Self::same_raw_literals(raw, body))).unwrap();
        self.add_store_event(body, artifact, vec![link.handle]);
    }
}

/// A search-time record waiting for its store: the recipe, the step handle that accepted it,
/// the creation order, and the raw body supplied at the recording boundary. It takes
/// no introductions index and no steps entry until the epilogue appends it.
#[derive(Clone, Debug)]
pub(super) struct PendingTransient {
    pub(super) handle: AcceptedStepId,
    pub(super) recipe: IntroductionRecipe,
    pub(super) seq: u64,
    #[cfg_attr(
        not(any(test, feature = "certify", feature = "proofs")),
        allow(
            dead_code,
            reason = "The default certificate does not retain transient bodies."
        )
    )]
    pub(super) raw: Option<Box<[Lit]>>,
}

/// An unpromoted recipe shared by physical stores, roots, and retained dependencies.
#[derive(Clone, Debug)]
pub(super) struct LiveStoreRecipe {
    pub(super) handle: AcceptedStepId,
    pub(super) recipe: IntroductionRecipe,
    pub(super) seq: u64,
}
#[derive(Default)]
struct CaptureInput<T> {
    value: T,
    revision: u64,
}

impl<T> std::ops::Deref for CaptureInput<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T> std::ops::DerefMut for CaptureInput<T> {
    fn deref_mut(&mut self) -> &mut T {
        // Mutable access revokes prior evidence before exposing the stored value.
        self.revision = self.revision.saturating_add(1);
        &mut self.value
    }
}

#[derive(Clone)]
pub(super) struct CaptureRevision {
    identity: std::sync::Arc<()>,
    revisions: [u64; 13],
    local_context: Option<ArtifactId>,
}

impl CaptureRevision {
    pub(super) fn same_state(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.identity, &other.identity)
            && self.revisions == other.revisions
            && self.local_context == other.local_context
    }
}

struct AuditedCapture {
    revision: CaptureRevision,
    owner: u64,
    arena: u64,
}

#[derive(Default)]
pub(crate) struct StructuralCapture {
    #[allow(dead_code, reason = "The retained terminal is fenced.")]
    terminal_arm: Option<(sat::retained::RetainedCheckId, Vec<Lit>)>,
    #[allow(dead_code, reason = "The retained terminal is fenced.")]
    terminal: Option<sat::certificate::SearchTerminal>,
    mutation_epoch: u64,
    input_identity: std::sync::Arc<()>,
    audited: std::sync::Mutex<Option<AuditedCapture>>,
    introductions: CaptureInput<Vec<IntroductionRecipe>>,
    fresh: CaptureInput<FxHashMap<FreshTermId, usize>>,
    scopes: CaptureInput<FxHashMap<ScopeId, usize>>,
    steps: CaptureInput<FxHashMap<AcceptedStepId, usize>>,
    blocks: CaptureInput<FxHashMap<QfUfOrbitBlockId, usize>>,
    binding: CaptureInput<Option<CheckBinding>>,
    metadata: CaptureInput<FxHashMap<usize, ArtifactMeta>>,
    clauses: CaptureInput<Vec<CapturedClause>>,
    links: CaptureInput<Vec<CapturedTransientLink>>,
    pending: CaptureInput<Vec<PendingTransient>>,
    next_seq: u64,
    local_context: Option<ArtifactId>,
    /// Physical stores queue accepted handles by sorted body and artifact. Deletion retires
    /// the oldest matching event; root and closure consumers keep their handles alive.
    live_stores: FxHashMap<LiveStoreKey, std::collections::VecDeque<Vec<AcceptedStepId>>>,
    /// Recipes awaiting their single promotion into the indexed capture.
    unpromoted: FxHashMap<AcceptedStepId, LiveStoreRecipe>,
    consumers: FxHashMap<AcceptedStepId, usize>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    root_pins: FxHashMap<Lit, Vec<AcceptedStepId>>,
    closure_pins: crate::engine::hash::FxHashSet<AcceptedStepId>,
    link_slots: FxHashMap<AcceptedStepId, Vec<usize>>,
    #[allow(
        dead_code,
        reason = "Retention bookkeeping; read only through the test observer."
    )]
    dead_records: usize,
    #[allow(
        dead_code,
        reason = "Retention bookkeeping; read only through the test observer."
    )]
    never_stored_submissions: usize,
    #[allow(
        dead_code,
        reason = "Retention bookkeeping; read only through the test observer."
    )]
    signals: usize,
    #[cfg(test)]
    dead_recipes: Vec<LiveStoreRecipe>,
    #[cfg(test)]
    observe_releases: bool,
    #[cfg(test)]
    never_stored_theories: usize,
    #[cfg(test)]
    observed: Vec<(AcceptedStepId, IntroductionRecipe)>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    artifacts: CaptureInput<Vec<CapturedArtifact>>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    artifact_indices: CaptureInput<FxHashMap<ArtifactId, usize>>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    ancestry_store: std::sync::Arc<super::super::artifact::AncestryStore>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    normalizations: CaptureInput<Vec<super::super::sat::certificate::RootNormalization>>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    normalization_indices: FxHashMap<u64, Vec<usize>>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    normalization_index_revision: u64,
    failure: Option<ReplayIncompatibility>,
}

#[allow(
    dead_code,
    reason = "Owned ancestry is consumed by the forthcoming retained graph audit."
)]
pub(super) struct CapturedArtifact {
    pub(super) id: ArtifactId,
    pub(super) metadata: ArtifactMeta,
    pub(super) ancestry: super::super::artifact::ArtifactAncestry,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct CapturedClause {
    pub(super) record: usize,
    pub(super) ordinal: u32,
    pub(super) source: ClauseSource,
    pub(super) artifact: ArtifactId,
}

/// The stored body a transient link names: the stored clause's raw literals, or the root unit's literal.
#[derive(Debug, Eq, PartialEq)]
#[allow(
    dead_code,
    reason = "The link hook that constructs these runs only in the retaining certificate."
)]
pub(super) enum TransientLinkTarget {
    Clause(Box<[Lit]>),
    RootUnit(Lit),
}

/// A link from a stored transient clause to the submission that recorded it. The record is
/// assigned at the solve epilogue, when the owned recipe is appended to the introductions.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct CapturedTransientLink {
    pub(super) artifact: ArtifactId,
    pub(super) handle: AcceptedStepId,
    pub(super) record: usize,
    pub(super) target: TransientLinkTarget,
}

/// A store-time link failure: a stop while inspecting, an unreadable ledger, or no recorded introduction for the stored body.
#[derive(Debug)]
#[allow(
    dead_code,
    reason = "The link hook that produces these runs only in the retaining certificate."
)]
pub(super) enum TransientLinkError {
    Stopped(StopReason),
    Artifact(super::super::artifact::ArtifactError),
    MissingLink,
}

impl From<super::super::artifact::ArtifactInspectionError> for TransientLinkError {
    fn from(error: super::super::artifact::ArtifactInspectionError) -> Self {
        match error {
            super::super::artifact::ArtifactInspectionError::Stopped(reason) => {
                Self::Stopped(reason)
            }
            super::super::artifact::ArtifactInspectionError::Artifact(error) => {
                Self::Artifact(error)
            }
        }
    }
}

// Geometric shrinking bounds allocation capacity while avoiding per-deletion reallocations.
#[cfg(any(test, feature = "certify", feature = "proofs"))]
const RETAINED_CAPACITY_LIMIT: usize = 4;
#[cfg(any(test, feature = "certify", feature = "proofs"))]
const RETAINED_CAPACITY_TARGET: usize = 2;

impl StructuralCapture {
    #[cfg(test)]
    pub(super) fn exhaust_mutation_epoch_for_test(&mut self) {
        self.mutation_epoch = u64::MAX;
    }
    #[cfg(test)]
    pub(super) fn restore_mutation_epoch_for_test(&mut self, epoch: u64) {
        self.mutation_epoch = epoch;
    }
    #[cfg(any(test, feature = "certify"))]
    pub(super) fn bind_recapture(
        &mut self,
        binding: &CheckBinding,
    ) -> Result<(), ReplayIncompatibility> {
        if !self.introductions.is_empty() || self.binding.is_some() {
            return Err(ReplayIncompatibility::InvalidRecipe);
        }
        *self.binding = Some(binding.clone());
        Ok(())
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn omit_local_context(&mut self) {
        self.local_context = None;
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn record_approved_link(
        &mut self,
        handle: AcceptedStepId,
        artifact: ArtifactId,
        target: TransientLinkTarget,
        stored: bool,
    ) -> Result<bool, ReplayIncompatibility> {
        let record = self.premise(handle)?;
        if !matches!(
            self.introductions[record],
            IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
        ) {
            return Ok(false);
        }
        let link = CapturedTransientLink {
            artifact,
            handle,
            record,
            target,
        };
        if let TransientLinkTarget::Clause(body) = &link.target {
            if stored {
                self.add_store_event(body, artifact, vec![handle]);
            }
        }
        if !self.links.contains(&link) {
            self.push_link(link);
        }
        Ok(true)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn pin_replayed_root(&mut self, literal: Lit, handle: AcceptedStepId) {
        *self.consumers.entry(handle).or_default() += 1;
        if let Some(previous) = self.root_pins.insert(literal, vec![handle]) {
            for handle in previous {
                self.release_consumer(handle);
            }
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Queue one store event: the recipes a store of `body` under `artifact` linked, keyed by the
    /// body's raw literals sorted (duplicates kept, mirroring `same_raw_literals`) and the artifact.
    fn record_store_event(
        &mut self,
        body: &[Lit],
        artifact: ArtifactId,
        recipes: Vec<LiveStoreRecipe>,
    ) {
        let handles = recipes.iter().map(|recipe| recipe.handle).collect();
        for recipe in recipes {
            self.unpromoted.insert(recipe.handle, recipe);
        }
        self.add_store_event(body, artifact, handles);
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn add_store_event(
        &mut self,
        body: &[Lit],
        artifact: ArtifactId,
        handles: Vec<AcceptedStepId>,
    ) {
        for &handle in &handles {
            *self.consumers.entry(handle).or_default() += 1;
        }
        let mut sorted = body.to_vec();
        sorted.sort_unstable();
        let key = (Box::from(sorted), artifact);
        self.live_stores.entry(key).or_default().push_back(handles);
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn push_link(&mut self, link: CapturedTransientLink) {
        self.link_slots
            .entry(link.handle)
            .or_default()
            .push(self.links.len());
        self.links.push(link);
    }

    fn pin_retained_references(&mut self, recipe: &IntroductionRecipe) {
        let references: Vec<usize> = match recipe {
            IntroductionRecipe::Rewrite { premises, .. } => premises.to_vec(),
            IntroductionRecipe::Conjunct { premise, .. }
            | IntroductionRecipe::Final { premise, .. } => vec![*premise],
            IntroductionRecipe::Orbit(orbit) => vec![orbit.range_premise],
            IntroductionRecipe::Delete { clauses } => {
                clauses.iter().map(|(record, _)| *record).collect()
            }
            _ => Vec::new(),
        };
        for index in references {
            if matches!(
                self.introductions[index],
                IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
            ) {
                if let Some(handle) = self
                    .steps
                    .iter()
                    .find_map(|(&handle, &record)| (record == index).then_some(handle))
                {
                    if self.closure_pins.insert(handle) {
                        *self.consumers.entry(handle).or_default() += 1;
                    }
                }
            }
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn release_consumer(&mut self, handle: AcceptedStepId) {
        let Some(count) = self.consumers.get_mut(&handle) else {
            return;
        };
        *count -= 1;
        if *count != 0 {
            return;
        }
        self.consumers.remove(&handle);
        self.dead_records += 1;
        #[cfg(test)]
        if self.observe_releases {
            let recipe = self.unpromoted.get(&handle).cloned().or_else(|| {
                self.steps.get(&handle).map(|&record| LiveStoreRecipe {
                    handle,
                    recipe: self.introductions[record].clone(),
                    seq: 0,
                })
            });
            if let Some(recipe) = recipe {
                self.dead_recipes.push(recipe);
            }
        }
        self.unpromoted.remove(&handle);
        while let Some(slot) = self.link_slots.get_mut(&handle).and_then(Vec::pop) {
            self.links.swap_remove(slot);
            if let Some(moved) = self.links.get(slot) {
                let slots = self.link_slots.get_mut(&moved.handle).unwrap();
                let old = slots
                    .iter_mut()
                    .find(|index| **index == self.links.len())
                    .unwrap();
                *old = slot;
            }
        }
        self.link_slots.remove(&handle);
        Self::shrink_map(&mut self.consumers);
        Self::shrink_map(&mut self.unpromoted);
        Self::shrink_map(&mut self.link_slots);
        if self.links.capacity() > self.links.len().saturating_mul(RETAINED_CAPACITY_LIMIT) {
            let capacity = self.links.len().saturating_mul(RETAINED_CAPACITY_TARGET);
            self.links.shrink_to(capacity);
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn shrink_map<K: Eq + std::hash::Hash, V>(map: &mut FxHashMap<K, V>) {
        if map.capacity() > map.len().saturating_mul(RETAINED_CAPACITY_LIMIT) {
            map.shrink_to(map.len().saturating_mul(RETAINED_CAPACITY_TARGET));
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn retire_store(&mut self, body: &[Lit], artifact: ArtifactId) {
        self.signals += 1;
        #[cfg(test)]
        if release_disabled() {
            return;
        }
        let mut sorted = body.to_vec();
        sorted.sort_unstable();
        let key = (Box::from(sorted), artifact);
        let oldest = self
            .live_stores
            .get_mut(&key)
            .and_then(std::collections::VecDeque::pop_front);
        if self
            .live_stores
            .get(&key)
            .is_some_and(std::collections::VecDeque::is_empty)
        {
            self.live_stores.remove(&key);
        } else if let Some(queue) = self.live_stores.get_mut(&key) {
            if queue.capacity() > queue.len().saturating_mul(RETAINED_CAPACITY_LIMIT) {
                queue.shrink_to(queue.len().saturating_mul(RETAINED_CAPACITY_TARGET));
            }
        }
        Self::shrink_map(&mut self.live_stores);
        let Some(event) = oldest else {
            return;
        };
        for handle in event {
            self.release_consumer(handle);
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn pin_root(&mut self, literal: Lit, body: &[Lit], artifact: ArtifactId) {
        let mut sorted = body.to_vec();
        sorted.sort_unstable();
        let handles = self
            .live_stores
            .get(&(Box::from(sorted), artifact))
            .and_then(|events| events.front())
            .cloned()
            .unwrap_or_else(|| {
                self.pending
                    .iter()
                    .filter(|entry| {
                        entry
                            .raw
                            .as_deref()
                            .is_some_and(|raw| Self::same_raw_literals(raw, body))
                    })
                    .map(|entry| entry.handle)
                    .collect()
            });
        for &handle in &handles {
            *self.consumers.entry(handle).or_default() += 1;
        }
        for &handle in &handles {
            if !self.link_slots.contains_key(&handle) {
                self.push_link(CapturedTransientLink {
                    artifact,
                    handle,
                    record: self.steps.get(&handle).copied().unwrap_or(0),
                    target: TransientLinkTarget::Clause(body.into()),
                });
            }
        }
        if let Some(previous) = self.root_pins.insert(literal, handles) {
            for handle in previous {
                self.release_consumer(handle);
            }
        }
    }

    #[cfg(test)]
    pub(super) fn observe_releases_for_test(&mut self) {
        self.observe_releases = true;
    }

    #[cfg(test)]
    pub(super) fn live_store_events(&self) -> usize {
        self.live_stores.values().map(|queue| queue.len()).sum()
    }

    /// The number of live store events for one key: the body's raw literals sorted (duplicates
    /// kept) and the artifact, or `None` when no live store of that body and artifact remains.
    #[cfg(test)]
    pub(super) fn live_store_events_for_test(
        &self,
        body: &[Lit],
        artifact: ArtifactId,
    ) -> Option<usize> {
        let mut sorted = body.to_vec();
        sorted.sort_unstable();
        self.live_stores
            .get(&(Box::from(sorted), artifact))
            .map(|queue| queue.len())
    }

    #[cfg(test)]
    pub(super) fn dead_records(&self) -> usize {
        self.dead_records
    }

    #[cfg(test)]
    pub(super) fn never_stored_theories(&self) -> usize {
        self.never_stored_theories
    }

    #[cfg(test)]
    pub(super) fn never_stored_submissions(&self) -> usize {
        self.never_stored_submissions
    }

    #[cfg(test)]
    pub(super) fn signals(&self) -> usize {
        self.signals
    }

    #[cfg(test)]
    pub(super) fn dead_recipes(&self) -> &[LiveStoreRecipe] {
        self.observe_or(&self.dead_recipes)
    }

    #[cfg(test)]
    pub(super) fn dead_record_indices(&self) -> Vec<usize> {
        self.observe_or(&self.dead_recipes)
            .iter()
            .filter_map(|recipe| self.steps.get(&recipe.handle).copied())
            .collect()
    }

    #[cfg(test)]
    /// The keys holding two or more live store events, each with the recipe kinds of its events.
    pub(super) fn multi_event_keys(&self) -> Vec<(Vec<Lit>, Vec<&'static str>)> {
        self.live_stores
            .iter()
            .filter(|(_, queue)| queue.len() >= 2)
            .map(|(key, queue)| {
                let kinds = queue
                    .iter()
                    .flat_map(|recipes| {
                        recipes.iter().map(|handle| {
                            let recipe = self
                                .unpromoted
                                .get(handle)
                                .map(|entry| &entry.recipe)
                                .or_else(|| {
                                    self.steps
                                        .get(handle)
                                        .map(|&index| &self.introductions[index])
                                });
                            if matches!(recipe, Some(IntroductionRecipe::TrustedLearned { .. })) {
                                "TrustedLearned"
                            } else if matches!(recipe, Some(IntroductionRecipe::Theory(_))) {
                                "Theory"
                            } else {
                                "other"
                            }
                        })
                    })
                    .collect();
                (key.0.to_vec(), kinds)
            })
            .collect()
    }
    #[cfg(test)]
    pub(super) fn replace_handle_for_test(
        &mut self,
        current: AcceptedStepId,
        replacement: AcceptedStepId,
    ) {
        let record = self.steps.remove(&current).unwrap();
        self.steps.insert(replacement, record);
    }

    #[cfg(test)]
    pub(super) fn swap_handles_for_test(&mut self, left: usize, right: usize) {
        let a = self.step_of_record(left).unwrap();
        let b = self.step_of_record(right).unwrap();
        self.steps.insert(a, right);
        self.steps.insert(b, left);
    }

    #[cfg(test)]
    pub(super) fn recapture_labels_for_test(
        &self,
    ) -> (
        Vec<AcceptedStepId>,
        Vec<ScopeId>,
        Vec<FreshTermId>,
        Vec<QfUfOrbitBlockId>,
    ) {
        (
            self.steps.keys().copied().collect(),
            self.scopes.keys().copied().collect(),
            self.fresh.keys().copied().collect(),
            self.blocks.keys().copied().collect(),
        )
    }

    #[cfg(test)]
    pub(super) fn recapture_orbit_label_for_test(&self, block: usize) -> Option<QfUfOrbitBlockId> {
        self.blocks
            .iter()
            .find_map(|(&id, &record)| (record == block).then_some(id))
    }

    #[cfg(test)]
    pub(super) fn binding(&self) -> &CheckBinding {
        self.binding.as_ref().expect("owned source authority")
    }
    pub(in crate::engine) fn capture_binding(&self) -> Option<&CheckBinding> {
        self.binding.as_ref()
    }
    pub(super) fn metadata(&self) -> &FxHashMap<usize, ArtifactMeta> {
        &self.metadata
    }
    pub(super) fn clauses(&self) -> &[CapturedClause] {
        &self.clauses
    }
    #[cfg(test)]
    pub(super) fn ancestry_store_for_test(&self) -> &super::super::artifact::AncestryStore {
        &self.ancestry_store
    }

    #[cfg(test)]
    pub(super) fn live_store_records(&self) -> usize {
        self.live_stores
            .values()
            .flat_map(|queue| queue.iter())
            .map(Vec::len)
            .sum()
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(super) fn artifacts(&self) -> &[CapturedArtifact] {
        &self.artifacts
    }
    #[cfg(any(test, feature = "certify"))]
    pub(super) fn owned_artifact(&self, id: ArtifactId) -> Option<&CapturedArtifact> {
        if let Some(&index) = self.artifact_indices.get(&id) {
            if let Some(owned) = self.artifacts.get(index).filter(|owned| owned.id == id) {
                #[cfg(test)]
                if crate::engine::recompute_switch::gate_artifact_lookup() {
                    let reference = self.artifacts.iter().position(|owned| owned.id == id);
                    assert_eq!(
                        reference,
                        Some(index),
                        "indexed artifact differs from its first occurrence"
                    );
                }
                return Some(owned);
            }
        }
        self.artifacts.iter().find(|owned| owned.id == id)
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(super) fn normalizations(&self) -> &[super::super::sat::certificate::RootNormalization] {
        &self.normalizations
    }
    #[cfg(any(test, feature = "certify"))]
    pub(super) fn contains_normalization(
        &self,
        record: &super::super::sat::certificate::RootNormalization,
    ) -> bool {
        let present = if self.normalization_index_revision == self.normalizations.revision
            && self.normalizations.revision != u64::MAX
        {
            self.normalization_indices
                .get(&normalization_hash(record))
                .is_some_and(|positions| {
                    positions
                        .iter()
                        .any(|&position| self.normalizations.get(position) == Some(record))
                })
        } else {
            self.normalizations.contains(record)
        };
        #[cfg(test)]
        if crate::engine::recompute_switch::gate_normalization_membership() {
            assert_eq!(
                present,
                self.normalizations.contains(record),
                "indexed normalization membership differs from full comparison"
            );
        }
        present
    }
    /// The stored transient links: the audit walks them beside the clauses in every build,
    /// so the reader is ungated like `clauses()`.
    pub(super) fn links(&self) -> &[CapturedTransientLink] {
        &self.links
    }
    /// The pending window: the search-time records waiting for a store (or the epilogue),
    /// in submission order. The reader is ungated like `links()`: the audit checks it in every
    /// build.
    pub(super) fn pending_links(&self) -> &[PendingTransient] {
        &self.pending
    }
    #[cfg(any(test, feature = "certify"))]
    pub(super) fn local_context(&self) -> Option<crate::engine::artifact::ArtifactId> {
        self.local_context
    }
    #[cfg(test)]
    pub(super) fn original_term(&self, snapshot: &QuerySnapshot, t: TermRef) -> CapturedTerm {
        match t {
            TermRef::Original(t) => CapturedTerm::Original(snapshot.ir_id(t).unwrap()),
            TermRef::Fresh(t) => CapturedTerm::Derived(self.fresh[&t]),
        }
    }
    fn premise(&self, handle: AcceptedStepId) -> Result<usize, ReplayIncompatibility> {
        self.steps
            .get(&handle)
            .copied()
            .ok_or(ReplayIncompatibility::MissingRecipe)
    }
    #[cfg(test)]
    pub(super) fn accepted_step(&self, record: usize) -> Option<AcceptedStepId> {
        self.steps
            .iter()
            .find_map(|(&step, &index)| (index == record).then_some(step))
    }
    #[cfg(any(test, feature = "certify"))]
    pub(super) fn accepted_steps_by_record(&self) -> FxHashMap<usize, AcceptedStepId> {
        let mut inverse = FxHashMap::default();
        for (&handle, &record) in self.steps.iter() {
            inverse.entry(record).or_insert(handle);
        }
        inverse
    }
    fn scope(&self, scope: ScopeId) -> Result<usize, ReplayIncompatibility> {
        self.scopes
            .get(&scope)
            .copied()
            .ok_or(ReplayIncompatibility::MissingRecipe)
    }
    fn scoped(&self, scope: ScopeId) -> Result<Option<usize>, ReplayIncompatibility> {
        if scope == ScopeId::FULL {
            Ok(None)
        } else {
            self.scope(scope).map(Some)
        }
    }
    fn logical_literal(
        &self,
        snapshot: &QuerySnapshot,
        literal: crate::certify::Literal,
    ) -> Result<CapturedLiteral, ReplayIncompatibility> {
        use crate::certify::AtomRef;
        Ok(CapturedLiteral {
            positive: literal.positive,
            atom: match literal.atom {
                AtomRef::Term(t) => CapturedAtom::Term(self.term(snapshot, t)?),
                AtomRef::SatVariable(v) => CapturedAtom::SatVariable(Var(v)),
                AtomRef::Fresh(_) => return Err(ReplayIncompatibility::MissingRecipe),
            },
        })
    }
    fn uf_node(
        &self,
        snapshot: &QuerySnapshot,
        node: crate::certify::QfUfNode,
    ) -> Result<CapturedUfNode, ReplayIncompatibility> {
        use crate::certify::{QfUfNode, QfUfTerm};
        let t = |term| match term {
            QfUfTerm::Term(t) => self.term(snapshot, t).map(CapturedUfTerm::Term),
            QfUfTerm::Bool(b) => Ok(CapturedUfTerm::Bool(b)),
        };
        Ok(match node {
            QfUfNode::Term(t) => CapturedUfNode::Term(self.term(snapshot, t)?),
            QfUfNode::Bool(b) => CapturedUfNode::Bool(b),
            QfUfNode::Equality([a, b]) => CapturedUfNode::Equality([t(a)?, t(b)?]),
        })
    }
    pub(super) fn term(
        &self,
        snapshot: &QuerySnapshot,
        term: TermRef,
    ) -> Result<CapturedTerm, ReplayIncompatibility> {
        match term {
            TermRef::Original(term) => snapshot
                .ir_id(term)
                .map(CapturedTerm::Original)
                .ok_or(ReplayIncompatibility::AlienRecipe),
            TermRef::Fresh(term) => self
                .fresh
                .get(&term)
                .copied()
                .map(CapturedTerm::Derived)
                .ok_or(ReplayIncompatibility::MissingRecipe),
        }
    }

    pub(super) fn prepare(
        &self,
        snapshot: &QuerySnapshot,
        rule: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
        let literal = |literal: SatLiteral| Var(literal.variable).lit(!literal.positive);
        let term = |term| self.term(snapshot, term);
        let clauses = |clauses: &[Box<[SatLiteral]>]| {
            clauses
                .iter()
                .map(|c| c.iter().copied().map(literal).collect())
                .collect()
        };
        Ok(Some(match rule {
            CertificateRule::SatRoot { occurrence, clause } => IntroductionRecipe::Root {
                occurrence: *occurrence,
                clauses: Box::new([clause.iter().copied().map(literal).collect()]),
                lowered: false,
            },
            CertificateRule::SatRootLowering {
                occurrence,
                clauses: body,
            } => IntroductionRecipe::Root {
                occurrence: *occurrence,
                clauses: clauses(body),
                lowered: true,
            },
            CertificateRule::OriginalRoot {
                occurrence,
                term: t,
            } => IntroductionRecipe::OriginalRoot {
                occurrence: *occurrence,
                term: term(*t)?,
            },
            CertificateRule::Rewrite {
                rule,
                from,
                to,
                premises,
                scope,
            } => IntroductionRecipe::Rewrite {
                rule: *rule,
                from: term(*from)?,
                to: term(*to)?,
                premises: premises
                    .iter()
                    .map(|&p| self.premise(p))
                    .collect::<Result<_, _>>()?,
                scope: self.scope(*scope)?,
            },
            CertificateRule::ConjunctElimination {
                premise,
                path,
                term: t,
            } => IntroductionRecipe::Conjunct {
                premise: self.premise(*premise)?,
                path: path.clone(),
                term: term(*t)?,
            },
            CertificateRule::SatTermIte {
                term: t,
                clauses: body,
                scope,
            } => IntroductionRecipe::TermIte {
                term: term(*t)?,
                clauses: clauses(body),
                scope: self.scope(*scope)?,
            },
            CertificateRule::SatProxy {
                variable,
                term: t,
                source,
                clauses: body,
                scope,
            } => IntroductionRecipe::Proxy {
                variable: Var(*variable),
                term: term(*t)?,
                source: literal(*source),
                clauses: clauses(body),
                scope: self.scope(*scope)?,
            },
            CertificateRule::SatImpliedEquality {
                source,
                clause,
                scope,
            } => IntroductionRecipe::ImpliedEquality {
                source: *source,
                clause: clause.iter().copied().map(literal).collect(),
                scope: self.scope(*scope)?,
            },
            CertificateRule::QfUfOrbitRestrictionV1 {
                rule,
                restriction: r,
            } => IntroductionRecipe::Orbit(Box::new(CapturedOrbit {
                rule: *rule,
                block: if r.position == 0 {
                    self.blocks.len()
                } else {
                    *self
                        .blocks
                        .get(&r.block)
                        .ok_or(ReplayIncompatibility::MissingRecipe)?
                },
                position: r.position,
                members: r
                    .permutation
                    .members
                    .iter()
                    .map(|&t| term(t))
                    .collect::<Result<_, _>>()?,
                transposition: r
                    .permutation
                    .transposition
                    .iter()
                    .map(|&t| term(t))
                    .collect::<Result<_, _>>()?,
                cycle: r
                    .permutation
                    .cycle
                    .iter()
                    .map(|&t| term(t))
                    .collect::<Result<_, _>>()?,
                range_premise: self.premise(r.range_premise)?,
                candidate: term(r.candidate)?,
                fresh: term(r.fresh)?,
                clause: r
                    .clause
                    .iter()
                    .map(|&l| self.logical_literal(snapshot, l))
                    .collect::<Result<_, _>>()?,
            })),
            CertificateRule::TheoryLemma {
                clause,
                payload,
                scope,
            } => {
                let crate::certify::TheoryPayload::QfUfOrderedConflict { literals, steps } =
                    payload;
                use crate::certify::QfUfOrderedStep as S;
                IntroductionRecipe::Theory(Box::new(CapturedTheory {
                    clause: clause
                        .iter()
                        .map(|&l| self.logical_literal(snapshot, l))
                        .collect::<Result<_, _>>()?,
                    literals: literals
                        .iter()
                        .map(|&n| self.uf_node(snapshot, n))
                        .collect::<Result<_, _>>()?,
                    steps: steps
                        .iter()
                        .map(|s| {
                            Ok(match *s {
                                S::Congruence {
                                    left,
                                    right,
                                    swapped,
                                } => CapturedUfStep::Congruence {
                                    left: self.uf_node(snapshot, left)?,
                                    right: self.uf_node(snapshot, right)?,
                                    swapped,
                                },
                                S::EqualityTrue { node } => CapturedUfStep::EqualityTrue {
                                    node: self.uf_node(snapshot, node)?,
                                },
                                S::EqualityFalse { node } => CapturedUfStep::EqualityFalse {
                                    node: self.uf_node(snapshot, node)?,
                                },
                                S::EqualityArguments { node } => {
                                    CapturedUfStep::EqualityArguments {
                                        node: self.uf_node(snapshot, node)?,
                                    }
                                }
                            })
                        })
                        .collect::<Result<_, ReplayIncompatibility>>()?,
                    scope: self.scoped(*scope)?,
                }))
            }
            CertificateRule::TrustedLearnedClause { clause, scope } => {
                IntroductionRecipe::TrustedLearned {
                    clause: clause
                        .iter()
                        .map(|&l| self.logical_literal(snapshot, l))
                        .collect::<Result<_, _>>()?,
                    scope: self.scoped(*scope)?,
                }
            }
            // The engine deletes only through DeleteClauses, whose clauses a replay re-emits;
            // a step deletion admits no record the replay could rebuild.
            CertificateRule::Delete { .. } => {
                return Err(ReplayIncompatibility::UnsupportedPolicy);
            }
            CertificateRule::DeleteClauses { clauses } => IntroductionRecipe::Delete {
                clauses: clauses
                    .iter()
                    .map(|h| self.premise(h.premise).map(|p| (p, h.index)))
                    .collect::<Result<_, _>>()?,
            },
            CertificateRule::FinalConflict { premise, requested } => IntroductionRecipe::Final {
                premise: self.premise(*premise)?,
                requested: *requested,
            },
            CertificateRule::SatDefaultEncoding {
                term: defined,
                literal: output,
                direction,
                auxiliaries,
                clauses,
                scope,
            } => IntroductionRecipe::DefaultEncoding {
                term: term(*defined)?,
                literal: literal(*output),
                direction: *direction,
                auxiliaries: auxiliaries
                    .iter()
                    .map(|&(v, t)| Ok((Var(v), term(t)?)))
                    .collect::<Result<_, ReplayIncompatibility>>()?,
                clauses: clauses
                    .iter()
                    .map(|clause| clause.iter().copied().map(literal).collect())
                    .collect(),
                scope: *self
                    .scopes
                    .get(scope)
                    .ok_or(ReplayIncompatibility::MissingRecipe)?,
            },
            CertificateRule::GuardedScope {
                support,
                assumptions,
                ..
            } => IntroductionRecipe::Scope {
                support: support.clone(),
                assumptions: assumptions
                    .iter()
                    .map(|assumption| {
                        Ok(CapturedAssumption {
                            ordinal: assumption.ordinal,
                            term: term(TermRef::Original(assumption.term))?,
                            atom: term(TermRef::Original(assumption.atom))?,
                            negated: assumption.negated,
                        })
                    })
                    .collect::<Result<_, ReplayIncompatibility>>()?,
            },
            CertificateRule::SatDefinition {
                variable,
                term: defined,
                direction,
                auxiliaries,
                clauses,
                scope,
            } => IntroductionRecipe::Definition {
                variable: Var(*variable),
                term: term(*defined)?,
                direction: *direction,
                auxiliaries: auxiliaries
                    .iter()
                    .map(|&(variable, t)| Ok((Var(variable), term(t)?)))
                    .collect::<Result<_, ReplayIncompatibility>>()?,
                clauses: clauses
                    .iter()
                    .map(|clause| clause.iter().copied().map(literal).collect())
                    .collect(),
                scope: *self
                    .scopes
                    .get(scope)
                    .ok_or(ReplayIncompatibility::MissingRecipe)?,
            },
            CertificateRule::FreshTerm {
                sort,
                operator,
                arguments,
                ..
            } => IntroductionRecipe::Term {
                sort: *sort,
                operator: *operator,
                arguments: arguments
                    .iter()
                    .copied()
                    .map(term)
                    .collect::<Result<_, _>>()?,
            },
            CertificateRule::SatAtom { variable, term: t } => IntroductionRecipe::Atom {
                variable: Var(*variable),
                term: term(*t)?,
            },
            CertificateRule::SatEqualityAtom {
                variable,
                left,
                right,
            } => IntroductionRecipe::EqualityAtom {
                variable: Var(*variable),
                left: term(*left)?,
                right: term(*right)?,
            },
            CertificateRule::SatLiteralAlias {
                term: t,
                literal: l,
            } => IntroductionRecipe::Alias {
                term: term(*t)?,
                literal: literal(*l),
            },
            CertificateRule::SatEqualityAlias {
                left,
                right,
                literal: l,
            } => IntroductionRecipe::EqualityAlias {
                left: term(*left)?,
                right: term(*right)?,
                literal: literal(*l),
            },
            CertificateRule::SatReflexiveEquality {
                left,
                right,
                literal: l,
            } => IntroductionRecipe::ReflexiveEquality {
                left: term(*left)?,
                right: term(*right)?,
                literal: literal(*l),
            },
            CertificateRule::DefinitionalCnf { .. }
            | CertificateRule::QfUfImpliedEquality { .. }
            | CertificateRule::Rup { .. } => return Ok(None),
            #[cfg(test)]
            CertificateRule::LearnedLrat { .. } => return Ok(None),
        }))
    }
    /// Record counts sealed with the carrier; gated tables count only in the builds that own them.
    pub(super) fn record_counts(&self) -> super::structural_transfer::RecordCounts {
        let counts =
            |artifacts: usize, normalizations: usize| super::structural_transfer::RecordCounts {
                introductions: self.introductions.len(),
                clauses: self.clauses.len(),
                metadata: self.metadata.len(),
                links: self.links.len(),
                local_context: self.local_context,
                artifacts,
                normalizations,
            };
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            counts(self.artifacts.len(), self.normalizations.len())
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            counts(0, 0)
        }
    }
    /// Raw bodies are equal as sets: same length and same literals, order-insensitive, exact.
    #[allow(
        dead_code,
        reason = "The link hook that compares bodies runs only in the retaining certificate."
    )]
    fn same_raw_literals(a: &[Lit], b: &[Lit]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut a = a.to_vec();
        let mut b = b.to_vec();
        a.sort_unstable();
        b.sort_unstable();
        a == b
    }
}

#[allow(dead_code, reason = "The retained terminal is fenced.")]
impl StructuralCapture {
    pub(super) fn arm_search_terminal(
        &mut self,
        issuer: sat::retained::RetainedCheckId,
        assumptions: Vec<Lit>,
    ) {
        self.terminal = None;
        self.terminal_arm = Some((issuer, assumptions));
    }
    #[cfg(test)]
    pub(super) fn corrupt_terminal_arm_for_test(&mut self, case: u8) {
        let (issuer, assumptions) = self.terminal_arm.as_mut().unwrap();
        if case == 7 {
            issuer.ordinal += 1;
        } else {
            assert!(assumptions.len() > 1);
            assumptions.reverse();
        }
    }
    #[cfg(test)]
    pub(super) fn corrupt_search_terminal_for_test(&mut self, case: u8) {
        assert!(self.terminal.is_some(), "real current terminal reached");
        if case == 0 {
            self.terminal = None;
        } else {
            self.terminal
                .as_mut()
                .unwrap()
                .corrupt_for_test(case, self.local_context.unwrap());
        }
    }
    #[cfg(test)]
    pub(super) fn pin_terminal_reset_for_test(&mut self, clear: bool) {
        let event = self
            .terminal
            .take()
            .expect("native terminal report reached");
        let issuer = event.issuer().clone();
        let assumptions = event.assumptions().to_vec();
        if clear {
            self.clear_search_terminal();
            self.record_search_terminal(event);
            assert!(
                self.search_terminal().is_none(),
                "cleared arm cannot record its old report"
            );
        } else {
            self.record_search_terminal(event);
            assert!(
                self.search_terminal().is_some(),
                "unconsumed native report held"
            );
            self.arm_search_terminal(issuer, assumptions);
        }
    }
    pub(super) fn clear_search_terminal(&mut self) {
        self.terminal = None;
        self.terminal_arm = None;
    }
}

impl CaptureStorage for StructuralCapture {
    #[cfg(test)]
    fn enable_observation(&mut self) {
        self.observe_releases = true;
    }
    fn has_transient_store(&self, body: &[Lit], artifact: ArtifactId) -> bool {
        self.live_stores
            .get(&(Box::from(body), artifact))
            .is_some_and(|events| !events.is_empty())
    }

    fn record_search_terminal(&mut self, event: sat::certificate::SearchTerminal) {
        if self
            .terminal_arm
            .as_ref()
            .is_some_and(|(issuer, assumptions)| {
                issuer.matches_consuming_issuer(event.issuer())
                    && assumptions == event.assumptions()
            })
        {
            self.terminal = Some(event);
        }
    }
    fn search_terminal(&self) -> Option<&sat::certificate::SearchTerminal> {
        self.terminal.as_ref()
    }

    fn mutation_epoch(&self) -> u64 {
        self.mutation_epoch
    }
    fn record_storage_mutation(&mut self) {
        if let Some(next) = self.mutation_epoch.checked_add(1) {
            self.mutation_epoch = next;
        } else {
            self.reject(ReplayIncompatibility::InvalidRecipe);
        }
    }
    fn graph(&self) -> Option<&StructuralCapture> {
        Some(self)
    }

    fn record_metadata(
        &mut self,
        handle: AcceptedStepId,
        metadata: &ArtifactMeta,
    ) -> Result<(), ReplayIncompatibility> {
        let index = self.premise(handle)?;
        if self.metadata.contains_key(&index) {
            return Err(ReplayIncompatibility::InvalidRecipe);
        }
        self.metadata.insert(index, metadata.clone());
        Ok(())
    }
    fn record_clause(
        &mut self,
        handle: AcceptedClauseId,
        source: ClauseSource,
        artifact: ArtifactId,
    ) -> Result<(), ReplayIncompatibility> {
        let record = self.premise(handle.premise)?;
        self.clauses.push(CapturedClause {
            record,
            ordinal: handle.index,
            source,
            artifact,
        });
        Ok(())
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn capture_artifact(
        &mut self,
        id: ArtifactId,
        registry: &super::super::artifact::ArtifactRegistry,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), super::super::artifact::ArtifactInspectionError> {
        if id.is_local() {
            // The intrinsic local id names clauses and normalization events
            // without a registry entry, so owning it copies nothing.
            return Ok(());
        }
        poll()?;
        if self.artifact_indices.contains_key(&id) {
            return Ok(());
        }
        let (ancestry, metadata) = self
            .ancestry_store
            .capture_with_metadata(registry, id, poll)?;
        poll()?;
        self.artifact_indices.insert(id, self.artifacts.len());
        self.artifacts.push(CapturedArtifact {
            id,
            metadata,
            ancestry,
        });
        Ok(())
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn record_normalization(&mut self, record: super::super::sat::certificate::RootNormalization) {
        if self.normalization_index_revision == self.normalizations.revision
            && self.normalizations.revision != u64::MAX
        {
            self.normalization_indices
                .entry(normalization_hash(&record))
                .or_default()
                .push(self.normalizations.len());
            self.normalizations.push(record);
            self.normalization_index_revision = self.normalizations.revision;
        } else {
            self.normalizations.push(record);
        }
    }
    fn clear_transient_pending(&mut self) {
        #[cfg(test)]
        if release_disabled() {
            return;
        }
        for entry in self.pending.drain(..) {
            if self.consumers.contains_key(&entry.handle) {
                self.unpromoted.insert(
                    entry.handle,
                    LiveStoreRecipe {
                        handle: entry.handle,
                        recipe: entry.recipe,
                        seq: entry.seq,
                    },
                );
            } else {
                self.never_stored_submissions += 1;
                #[cfg(test)]
                if matches!(entry.recipe, IntroductionRecipe::Theory(_)) {
                    self.never_stored_theories += 1;
                }
            }
        }
    }
    fn promote_transient(&mut self) {
        #[cfg(test)]
        let disabled = release_disabled();
        #[cfg(not(test))]
        let disabled = false;
        if disabled {
            for entry in self.pending.drain(..) {
                self.unpromoted.insert(
                    entry.handle,
                    LiveStoreRecipe {
                        handle: entry.handle,
                        recipe: entry.recipe,
                        seq: entry.seq,
                    },
                );
            }
        } else {
            self.clear_transient_pending();
        }
        let mut survivors: Vec<LiveStoreRecipe> =
            self.unpromoted.drain().map(|(_, recipe)| recipe).collect();
        survivors.sort_by_key(|recipe| recipe.seq);
        for recipe in survivors {
            let index = self.introductions.len();
            self.introductions.push(recipe.recipe);
            self.steps.insert(recipe.handle, index);
            if let Some(slots) = self.link_slots.get(&recipe.handle) {
                for &slot in slots {
                    self.links[slot].record = index;
                }
            }
        }
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn transient_clause_deleted(&mut self, body: &[Lit], artifact: ArtifactId) {
        self.retire_store(body, artifact);
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_recorded(&mut self, literal: Lit, body: &[Lit], artifact: ArtifactId) {
        self.pin_root(literal, body, artifact);
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn root_source_retired(&mut self, literal: Lit) {
        if let Some(handles) = self.root_pins.remove(&literal) {
            for handle in handles {
                self.release_consumer(handle);
            }
        }
        Self::shrink_map(&mut self.root_pins);
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn record_local_context(&mut self, id: ArtifactId) {
        self.local_context = Some(id);
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn store_transient_link(
        &mut self,
        store: super::super::sat::certificate::TransientStore,
        artifact: ArtifactId,
        registry: &super::super::artifact::ArtifactRegistry,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), TransientLinkError> {
        let body = match &store {
            super::super::sat::certificate::TransientStore::Clause(body) => body.as_ref(),
            super::super::sat::certificate::TransientStore::RootUnit { clause, .. } => {
                clause.as_ref()
            }
        };
        let matched: Vec<usize> = self
            .pending
            .iter()
            .enumerate()
            .filter(|(_, entry)| {
                entry
                    .raw
                    .as_deref()
                    .is_some_and(|raw| Self::same_raw_literals(raw, body))
            })
            .map(|(index, _)| index)
            .collect();
        let mut entries: Vec<PendingTransient> = Vec::with_capacity(matched.len());
        for &index in matched.iter().rev() {
            entries.push(self.pending.remove(index));
        }
        if entries.is_empty() {
            return Err(TransientLinkError::MissingLink);
        }
        // The submissions unmatched at this store are never stored: drop them at once.
        #[cfg(test)]
        let dropped = !release_disabled();
        #[cfg(not(test))]
        let dropped = true;
        if dropped {
            self.clear_transient_pending();
        }
        for entry in entries.iter().rev() {
            let target = match &store {
                super::super::sat::certificate::TransientStore::Clause(body) => {
                    TransientLinkTarget::Clause(body.to_vec().into_boxed_slice())
                }
                super::super::sat::certificate::TransientStore::RootUnit { unit, .. } => {
                    TransientLinkTarget::RootUnit(*unit)
                }
            };
            if !self.link_slots.get(&entry.handle).is_some_and(|slots| {
                slots.iter().any(|&slot| {
                    self.links[slot].artifact == artifact && self.links[slot].target == target
                })
            }) {
                self.push_link(CapturedTransientLink {
                    artifact,
                    handle: entry.handle,
                    record: 0,
                    target,
                });
            }
            self.capture_artifact(artifact, registry, poll)?;
        }
        match &store {
            super::super::sat::certificate::TransientStore::Clause(body) => {
                let event: Vec<LiveStoreRecipe> = entries
                    .into_iter()
                    .map(|entry| LiveStoreRecipe {
                        handle: entry.handle,
                        recipe: entry.recipe,
                        seq: entry.seq,
                    })
                    .collect();
                self.record_store_event(body, artifact, event);
            }
            super::super::sat::certificate::TransientStore::RootUnit { .. } => {
                let super::super::sat::certificate::TransientStore::RootUnit { unit, .. } = store
                else {
                    unreachable!()
                };
                let handles: Vec<_> = entries.iter().map(|entry| entry.handle).collect();
                for &handle in &handles {
                    *self.consumers.entry(handle).or_default() += 1;
                }
                if let Some(previous) = self.root_pins.insert(unit, handles) {
                    for handle in previous {
                        self.release_consumer(handle);
                    }
                }
                for entry in entries {
                    self.unpromoted.insert(
                        entry.handle,
                        LiveStoreRecipe {
                            handle: entry.handle,
                            recipe: entry.recipe,
                            seq: entry.seq,
                        },
                    );
                }
            }
        }
        Ok(())
    }
    fn seal(&mut self) -> Option<StructuralCapture> {
        Some(std::mem::take(self))
    }
    fn record(
        &mut self,
        rule: &CertificateRule,
        handle: AcceptedStepId,
        recipe: IntroductionRecipe,
        binding: &CheckBinding,
        disposition: SubmissionDisposition,
    ) {
        #[cfg(test)]
        if self.observe_releases {
            self.observed.push((handle, recipe.clone()));
        }
        self.binding.get_or_insert_with(|| binding.clone());
        if let SubmissionDisposition::Search(raw) = disposition {
            self.pending.push(PendingTransient {
                handle,
                recipe,
                seq: self.next_seq,
                raw: Some(raw),
            });
            self.next_seq += 1;
            return;
        }
        self.pin_retained_references(&recipe);
        let key = self.introductions.len();
        self.steps.insert(handle, key);
        if let CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } = rule {
            if restriction.position == 0 {
                let index = self.blocks.len();
                self.blocks.insert(restriction.block, index);
            }
        }
        if let CertificateRule::FreshTerm { id, .. } = rule {
            self.fresh.insert(*id, key);
        }
        if let CertificateRule::GuardedScope { id, .. } = rule {
            self.scopes.insert(*id, key);
        }
        self.introductions.push(recipe);
        #[cfg(test)]
        if matches!(rule, CertificateRule::SatAtom { .. })
            && super::retained_continuation::hit_fault(
                super::retained_continuation::Fault::CaptureFailure,
            )
        {
            self.reject(ReplayIncompatibility::InvalidRecipe);
        }
    }

    fn reject(&mut self, reason: ReplayIncompatibility) {
        self.failure.get_or_insert(reason);
    }

    fn failure(&self) -> Option<ReplayIncompatibility> {
        self.failure
    }

    fn introductions(&self) -> &[IntroductionRecipe] {
        &self.introductions
    }

    fn audit_structure(
        &self,
        snapshot: &QuerySnapshot,
        control: &crate::check_control::CheckControl,
    ) -> Result<(), super::super::retained::RetainedPreparationError> {
        let arena = snapshot
            .ir_arena()
            .map(|arena| arena.read().unwrap().epoch());
        let revision = self.input_revision();
        let unchanged = match (&revision, arena, &*self.audited.lock().unwrap()) {
            (Some(revision), Some(arena), Some(audited)) => {
                audited.owner == snapshot.owner()
                    && audited.arena == arena
                    && audited.revision.same_state(revision)
            }
            _ => false,
        };
        if unchanged {
            #[cfg(test)]
            if crate::engine::recompute_switch::gate_structural_audit() {
                let reference = super::structural_audit::audit(self, snapshot, control);
                if !matches!(
                    reference,
                    Err(super::super::retained::RetainedPreparationError::Aborted(
                        super::super::retained::RetainedAbort::Stopped(_)
                    ))
                ) {
                    assert_eq!(
                        reference,
                        Ok(()),
                        "cached structural audit differs from full audit"
                    );
                }
                return reference;
            }
            return control.poll().map_err(|reason| {
                super::super::retained::RetainedPreparationError::Aborted(
                    super::super::retained::RetainedAbort::Stopped(reason),
                )
            });
        }
        super::structural_audit::audit(self, snapshot, control)?;
        *self.audited.lock().unwrap() =
            revision.zip(arena).map(|(revision, arena)| AuditedCapture {
                revision,
                owner: snapshot.owner(),
                arena,
            });
        Ok(())
    }
}

#[cfg(test)]
impl StructuralCapture {
    pub(super) fn observed_introductions(&self) -> impl Iterator<Item = &IntroductionRecipe> {
        self.observe_or(&self.observed)
            .iter()
            .map(|(_, recipe)| recipe)
    }
    pub(super) fn observed_records(&self) -> &[(AcceptedStepId, IntroductionRecipe)] {
        self.observe_or(&self.observed)
    }
    pub(super) fn record_of_step(&self, handle: AcceptedStepId) -> Option<usize> {
        self.steps.get(&handle).copied()
    }
    pub(super) fn discard_scope_index_for_test(&mut self) {
        *self.scopes = FxHashMap::default();
        *self.steps = FxHashMap::default();
        *self.blocks = FxHashMap::default();
    }

    pub(super) fn duplicate_root_origin_for_test(&mut self) {
        let clause = self
            .clauses
            .iter()
            .find(|clause| {
                matches!(
                    self.introductions[clause.record],
                    IntroductionRecipe::Root { .. }
                )
            })
            .unwrap();
        let IntroductionRecipe::Root {
            occurrence,
            clauses,
            lowered,
        } = &self.introductions[clause.record]
        else {
            unreachable!()
        };
        let recipe = IntroductionRecipe::Root {
            occurrence: *occurrence,
            clauses: clauses.clone(),
            lowered: *lowered,
        };
        let row = CapturedClause {
            record: self.introductions.len(),
            ordinal: clause.ordinal,
            source: clause.source,
            artifact: clause.artifact,
        };
        self.clauses.push(row);
        self.introductions.push(recipe);
    }

    pub(super) fn append_selector_body_for_test(
        &mut self,
        clause_index: usize,
        selector: Var,
        positive: bool,
    ) {
        let term = self
            .introductions
            .iter()
            .find_map(|recipe| match recipe {
                IntroductionRecipe::Atom {
                    term: term @ CapturedTerm::Original(_),
                    ..
                } => Some(*term),
                _ => None,
            })
            .unwrap();
        let clause = &self.clauses[clause_index];
        let old_record = clause.record;
        let ordinal = clause.ordinal as usize;
        let IntroductionRecipe::DefaultEncoding {
            term: defined,
            literal,
            direction,
            auxiliaries,
            clauses,
            scope,
        } = &self.introductions[old_record]
        else {
            panic!("default clause")
        };
        let mut clauses = clauses.clone();
        let mut body = clauses[ordinal].to_vec();
        body.push(if positive {
            selector.pos()
        } else {
            selector.neg()
        });
        clauses[ordinal] = body.into_boxed_slice();
        let recipe = IntroductionRecipe::DefaultEncoding {
            term: *defined,
            literal: *literal,
            direction: *direction,
            auxiliaries: auxiliaries.clone(),
            clauses,
            scope: *scope,
        };
        self.introductions.push(IntroductionRecipe::Atom {
            variable: selector,
            term,
        });
        let new_record = self.introductions.len();
        self.introductions.push(recipe);
        self.clauses[clause_index].record = new_record;
        if let Some(metadata) = self.metadata.get(&old_record).cloned() {
            self.metadata.insert(new_record, metadata);
        }
    }
    pub(super) fn discard_fresh_index_for_test(&mut self) {
        *self.fresh = FxHashMap::default();
        *self.scopes = FxHashMap::default();
        *self.steps = FxHashMap::default();
        *self.blocks = FxHashMap::default();
        *self.artifact_indices = FxHashMap::default();
    }
    pub(super) fn push_introduction_for_test(&mut self, recipe: IntroductionRecipe) {
        self.introductions.push(recipe);
    }

    pub(super) fn truncate_introductions_for_test(&mut self, keep: usize) {
        self.introductions.truncate(keep);
    }
    pub(super) fn truncate_links_for_test(&mut self, keep: usize) {
        self.links.truncate(keep);
    }
    // Damage accessors for the audit damage tests: each mutates one committed
    // record to a shape no producer builds; the caller locates the target record by
    // kind in the committed `introductions`.
    pub(super) fn introductions_mut_for_test(&mut self) -> &mut [IntroductionRecipe] {
        &mut self.introductions
    }
    pub(super) fn set_scope_to(&mut self, index: usize, value: usize) {
        match &mut self.introductions[index] {
            IntroductionRecipe::Rewrite { scope, .. }
            | IntroductionRecipe::TermIte { scope, .. }
            | IntroductionRecipe::Proxy { scope, .. }
            | IntroductionRecipe::ImpliedEquality { scope, .. }
            | IntroductionRecipe::Definition { scope, .. }
            | IntroductionRecipe::DefaultEncoding { scope, .. } => *scope = value,
            _ => panic!("record {index} carries no plain scope"),
        }
    }
    pub(super) fn set_premise_to(&mut self, index: usize, value: usize) {
        match &mut self.introductions[index] {
            IntroductionRecipe::Conjunct { premise, .. }
            | IntroductionRecipe::Final { premise, .. } => *premise = value,
            _ => panic!("record {index} carries no premise"),
        }
    }
    pub(super) fn set_clause_record_to(&mut self, index: usize, record: usize) {
        self.clauses[index].record = record;
    }
    pub(super) fn set_clause_ordinal_to(&mut self, index: usize, ordinal: u32) {
        self.clauses[index].ordinal = ordinal;
    }
    pub(super) fn clear_normalizations_for_test(&mut self) {
        self.normalizations.clear();
    }
    pub(super) fn normalizations_mut_for_test(
        &mut self,
    ) -> &mut [super::super::sat::certificate::RootNormalization] {
        &mut self.normalizations
    }
    pub(super) fn links_mut_for_test(&mut self) -> &mut [CapturedTransientLink] {
        &mut self.links
    }
    pub(super) fn pending_links_mut_for_test(&mut self) -> &mut Vec<PendingTransient> {
        &mut self.pending
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn remove_artifact(&mut self, index: usize) {
        self.artifacts.remove(index);
    }
    pub(super) fn retarget_metadata_to(&mut self, index: usize) {
        let (old_key, meta) = self
            .metadata
            .iter()
            .next()
            .map(|(key, meta)| (*key, meta.clone()))
            .expect("a metadata entry exists");
        self.metadata.remove(&old_key);
        self.metadata.insert(index, meta);
    }
    pub(super) fn set_definition_term_to(&mut self, index: usize, value: CapturedTerm) {
        match &mut self.introductions[index] {
            IntroductionRecipe::Definition { term, .. } => *term = value,
            _ => panic!("record {index} is not a Definition"),
        }
    }
    pub(super) fn set_orbit_range_premise_to(&mut self, index: usize, value: usize) {
        match &mut self.introductions[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.range_premise = value,
            _ => panic!("record {index} is not an Orbit"),
        }
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn set_artifact_ancestry_owner_for_test(&mut self, index: usize, owner: u64) {
        self.artifacts[index]
            .ancestry
            .foreignize_owner_for_test(owner);
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn cyclicize_artifact_ancestry_for_test(&mut self, index: usize) {
        self.artifacts[index]
            .ancestry
            .cyclicize_first_node_for_test();
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn remove_owned_artifact_by_id(&mut self, id: ArtifactId) {
        if let Some(index) = self.artifacts.iter().position(|owned| owned.id == id) {
            self.artifacts.remove(index);
        }
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn set_delete_clause_record_to(&mut self, index: usize, which: usize, value: usize) {
        match &mut self.introductions[index] {
            IntroductionRecipe::Delete { clauses, .. } => clauses[which].0 = value,
            _ => panic!("record {index} is not a Delete"),
        }
    }
    pub(super) fn set_clause_artifact_to(&mut self, index: usize, artifact: ArtifactId) {
        self.clauses[index].artifact = artifact;
    }
    pub(super) fn set_capture_binding_for_test(&mut self, binding: CheckBinding) {
        *self.binding = Some(binding);
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn set_normalization_source_artifact_for_test(
        &mut self,
        index: usize,
        id: ArtifactId,
    ) {
        self.normalizations[index].source_artifact = id;
    }
    #[cfg(any(feature = "certify", feature = "proofs"))]
    pub(super) fn set_normalization_simplified_result_for_test(
        &mut self,
        index: usize,
        id: ArtifactId,
    ) {
        self.normalizations[index].outcome =
            super::super::sat::certificate::RootNormalizationOutcome::Simplified(id);
    }
    #[cfg(test)]
    pub(super) fn step_of_record(&self, record: usize) -> Option<AcceptedStepId> {
        self.accepted_step(record)
    }

    /// Damage one field (the provenance owner) of one record's metadata to a
    /// foreign revision.
    pub(super) fn damage_metadata_provenance_for_test(&mut self, record: usize, owner: u64) {
        self.metadata
            .get_mut(&record)
            .unwrap_or_else(|| panic!("record {record} carries no metadata"))
            .damage_provenance_owner_for_test(owner);
    }

    #[cfg(test)]
    /// Test-only: append one stored transient link, as the store-time hook
    /// would, bypassing the submission matching.
    pub(super) fn push_link_for_test(&mut self, link: CapturedTransientLink) {
        self.push_link(link);
    }

    #[cfg(any(feature = "certify", feature = "proofs"))]
    /// Damage one field (the provenance owner) of one owned artifact's
    /// metadata to a foreign revision, leaving its ancestry intact.
    pub(super) fn damage_owned_artifact_metadata_for_test(&mut self, index: usize, owner: u64) {
        self.artifacts[index]
            .metadata
            .damage_provenance_owner_for_test(owner);
    }
}

#[cfg(test)]
impl StructuralCapture {
    /// Test-only: insert one record at `index`, shifting the later records.
    pub(super) fn insert_introduction_for_test(
        &mut self,
        index: usize,
        recipe: IntroductionRecipe,
    ) {
        self.introductions.insert(index, recipe);
    }

    /// Test-only: mutable access to the stored clause rows.
    pub(super) fn pad_clauses_for_test(&mut self, count: usize) {
        assert!(self.clauses.len() <= count);
        while self.clauses.len() < count {
            let row = self.clauses.last().unwrap();
            let copy = CapturedClause {
                record: row.record,
                ordinal: row.ordinal,
                source: row.source,
                artifact: row.artifact,
            };
            self.clauses.push(copy);
        }
    }

    pub(super) fn clauses_mut_for_test(&mut self) -> &mut [CapturedClause] {
        &mut self.clauses
    }
}

#[cfg(test)]
std::thread_local! {
    /// Test-only switch: while set, the release is off — a deletion frees nothing and every
    /// search-time record is kept and appended at the epilogue.
    static RELEASE_DISABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(in crate::engine) fn release_disabled() -> bool {
    RELEASE_DISABLED.with(|flag| flag.get())
}

#[cfg(test)]
pub(in crate::engine) fn set_release_disabled(disabled: bool) {
    RELEASE_DISABLED.with(|flag| flag.set(disabled));
}

#[cfg(test)]
mod tests {
    mod lifetime_tests {
        include!("structural_lifetime_tests.rs");
    }
    use super::{
        CaptureStorage, CapturedAtom, CapturedLiteral, CapturedTransientLink, IntroductionRecipe,
        LiveStoreRecipe, StructuralCapture, TransientLinkTarget,
    };
    use crate::certify::{AcceptedStepId, StepId};
    use crate::engine::artifact::ArtifactId;
    use crate::engine::lit::Lit;

    fn l(n: u32) -> Lit {
        Lit(n)
    }

    fn key_body() -> Vec<Lit> {
        vec![l(0), l(1), l(2)]
    }

    /// One owned TrustedLearned recipe: the body literals as the clause, `seq` as the creation
    /// order, `stream` marking the step that introduced it.
    pub(super) fn owned(body: &[Lit], stream: u64, seq: u64) -> LiveStoreRecipe {
        let clause: Box<[CapturedLiteral]> = body
            .iter()
            .map(|lit| CapturedLiteral {
                atom: CapturedAtom::SatVariable(lit.var()),
                positive: !lit.is_negated(),
            })
            .collect();
        LiveStoreRecipe {
            handle: AcceptedStepId::new(stream, StepId::new(seq as u32)),
            recipe: IntroductionRecipe::TrustedLearned {
                clause,
                scope: None,
            },
            seq,
        }
    }

    /// A store key is the sorted body and the artifact, never the clause's CRef, so a
    /// deletion signal frees the store that fed the key even after the CRef has moved.
    #[test]
    fn store_key_is_sorted_body_not_ref() {
        let mut cap = StructuralCapture::default();
        cap.observe_releases_for_test();
        cap.record_store_event(
            &[l(2), l(1), l(0)],
            ArtifactId::LOCAL,
            vec![owned(&[l(2), l(1), l(0)], 1, 7)],
        );
        cap.retire_store(&[l(0), l(2), l(1)], ArtifactId::LOCAL);
        assert_eq!(cap.dead_records(), 1);
        assert_eq!(cap.live_store_events(), 0);
        assert_eq!(cap.dead_recipes()[0].seq, 7);
    }

    /// A body learned, deleted and learned again: the oldest store's recipe is freed, the newer
    /// store stays live.
    #[test]
    fn relearned_body_retires_oldest_store() {
        let mut cap = StructuralCapture::default();
        cap.observe_releases_for_test();
        let older = owned(&key_body(), 1, 10);
        let newer = owned(&key_body(), 1, 20);
        cap.record_store_event(&key_body(), ArtifactId::LOCAL, vec![older.clone()]);
        cap.record_store_event(&key_body(), ArtifactId::LOCAL, vec![newer.clone()]);
        for handle in [older.handle, newer.handle] {
            cap.push_link(CapturedTransientLink {
                artifact: ArtifactId::LOCAL,
                handle,
                record: 0,
                target: TransientLinkTarget::Clause(key_body().into()),
            });
        }
        cap.retire_store(&key_body(), ArtifactId::LOCAL);
        assert_eq!(cap.dead_records(), 1);
        assert_eq!(cap.live_store_events(), 1);
        assert_eq!(
            cap.dead_recipes()[0].seq,
            10,
            "the oldest store's recipe must be the one freed"
        );
        assert_ne!(cap.dead_recipes()[0].handle, newer.handle);
        assert_eq!(cap.links.len(), 1);
        assert_eq!(cap.links[0].handle, newer.handle);
        assert_eq!(cap.link_slots[&newer.handle], vec![0]);
        cap.retire_store(&key_body(), ArtifactId::LOCAL);
        assert!(cap.links.is_empty());
        assert!(cap.link_slots.is_empty());
    }

    /// A non-linked original (a different artifact) sharing a live linked clause's body is
    /// deleted: the learned clause's store event is untouched.
    #[test]
    fn different_artifact_does_not_retire_store() {
        let mut cap = StructuralCapture::default();
        cap.record_store_event(
            &key_body(),
            ArtifactId::from_raw(1),
            vec![owned(&key_body(), 2, 3)],
        );
        cap.retire_store(&key_body(), ArtifactId::from_raw(2));
        assert_eq!(cap.dead_records(), 0);
        assert_eq!(cap.live_store_events(), 1);
        assert_eq!(cap.signals(), 1);
    }

    /// The retirement purge reaches delete_clause on a fresh sink: a body the capture does
    /// not hold frees nothing and panics nothing.
    #[test]
    fn unheld_body_retires_nothing() {
        let mut cap = StructuralCapture::default();
        cap.retire_store(&key_body(), ArtifactId::from_raw(9));
        assert_eq!(cap.dead_records(), 0);
        assert_eq!(cap.live_store_events(), 0);
        assert_eq!(cap.signals(), 1);
    }

    /// A binary learned clause's store event stays live across deletions of other bodies.
    #[test]
    fn binary_learned_store_survives_other_deletions() {
        let mut cap = StructuralCapture::default();
        let binary = vec![l(4), l(5)];
        cap.record_store_event(
            &binary,
            ArtifactId::from_raw(1),
            vec![owned(&binary, 3, 42)],
        );
        cap.retire_store(&key_body(), ArtifactId::from_raw(1));
        cap.retire_store(&[l(6)], ArtifactId::from_raw(1));
        assert_eq!(cap.live_store_events(), 1);
        assert_eq!(cap.dead_records(), 0);
    }

    #[test]
    fn root_consumer_outlives_physical_store_and_retires_its_pin() {
        let mut capture = StructuralCapture::default();
        let body = key_body();
        let recipe = owned(&body, 1, 1);
        let handle = recipe.handle;
        capture.release_consumer(handle);
        assert_eq!(
            capture.dead_records, 0,
            "an absent consumer releases nothing"
        );
        capture.record_store_event(&body, ArtifactId::LOCAL, vec![recipe]);
        capture.push_link(CapturedTransientLink {
            artifact: ArtifactId::LOCAL,
            handle,
            record: 0,
            target: TransientLinkTarget::Clause(body.clone().into()),
        });
        capture.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        capture.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        assert_eq!(capture.consumers[&handle], 2, "one store and one root pin");
        capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
        assert!(
            capture.live_stores.is_empty(),
            "the last physical store removes its key"
        );
        assert_eq!(capture.unpromoted.len(), 1);
        assert_eq!(capture.links.len(), 1);
        assert_eq!(capture.dead_records, 0);
        capture.promote_transient();
        assert_eq!(capture.introductions.len(), 1);
        assert!(capture.unpromoted.is_empty());
        assert_eq!(capture.links[0].record, capture.steps[&handle]);
        capture.promote_transient();
        assert_eq!(
            capture.introductions.len(),
            1,
            "promotion consumes each recipe once"
        );
        capture.root_source_retired(l(0));
        assert!(capture.root_pins.is_empty());
        assert!(capture.consumers.is_empty());
        assert!(capture.link_slots.is_empty());
        assert!(capture.links.is_empty());
        assert_eq!(capture.dead_records, 1);
    }

    #[test]
    fn pending_root_source_survives_clear_without_a_physical_store() {
        let mut capture = StructuralCapture::default();
        let body = key_body();
        let recipe = owned(&body, 1, 2);
        let handle = recipe.handle;
        capture.pending.push(super::PendingTransient {
            handle,
            recipe: recipe.recipe,
            seq: recipe.seq,
            raw: Some(body.clone().into()),
        });
        capture.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        capture.clear_transient_pending();
        assert!(capture.pending.is_empty());
        assert_eq!(capture.never_stored_submissions, 0);
        assert_eq!(capture.unpromoted.len(), 1);
        capture.promote_transient();
        assert_eq!(capture.links[0].record, capture.steps[&handle]);
        capture.root_source_retired(l(0));
        assert!(capture.links.is_empty());
    }
    #[test]
    fn search_submission_is_pending_until_a_consumer_promotes_it() {
        let (_session, snapshot, _control) = super::super::tests::prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)",
        );
        let binding = crate::certify::CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut capture = StructuralCapture::default();
        let body = key_body();
        let recipe = owned(&body, 1, 1);
        let handle = recipe.handle;
        let rule = super::CertificateRule::TrustedLearnedClause {
            clause: Box::default(),
            scope: crate::certify::ScopeId::FULL,
        };
        capture.record(
            &rule,
            handle,
            recipe.recipe,
            &binding,
            super::SubmissionDisposition::Search(body.clone().into()),
        );
        assert!(capture.introductions.is_empty());
        assert!(capture.steps.is_empty());
        assert_eq!(capture.pending.len(), 1);
        capture.clear_transient_pending();
        assert_eq!(capture.never_stored_submissions, 1);
        assert!(capture.pending.is_empty());
        assert!(capture.introductions.is_empty());
        let replayed = owned(&body, 1, 2);
        capture.record(
            &rule,
            replayed.handle,
            replayed.recipe,
            &binding,
            super::SubmissionDisposition::Committed,
        );
        assert_eq!(capture.introductions.len(), 1);
        assert_eq!(capture.steps[&replayed.handle], 0);
    }

    #[test]
    fn retained_dependency_pins_promoted_source() {
        let mut capture = StructuralCapture::default();
        let body = key_body();
        let recipe = owned(&body, 1, 1);
        let handle = recipe.handle;
        capture.record_store_event(&body, ArtifactId::LOCAL, vec![recipe]);
        capture.push_link(CapturedTransientLink {
            artifact: ArtifactId::LOCAL,
            handle,
            record: 0,
            target: TransientLinkTarget::Clause(body.clone().into()),
        });
        capture.promote_transient();
        let source = capture.steps[&handle];
        // Final's explicit premise is a retained consumer independently of its physical store.
        capture.pin_retained_references(&IntroductionRecipe::Final {
            premise: source,
            requested: super::UnsatEvidenceLevel::Lemma,
        });
        capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
        assert_eq!(capture.links.len(), 1);
        assert_eq!(capture.links[0].record, source);
        assert_eq!(capture.consumers[&handle], 1);
    }

    #[test]
    fn promotion_preserves_creation_order_and_consumes_only_new_recipes() {
        let mut capture = StructuralCapture::default();
        let later = owned(&[l(4), l(6)], 1, 20);
        let earlier = owned(&[l(0), l(2)], 1, 10);
        let handles = [earlier.handle, later.handle];
        capture.record_store_event(&[l(4), l(6)], ArtifactId::LOCAL, vec![later]);
        capture.record_store_event(&[l(0), l(2)], ArtifactId::LOCAL, vec![earlier]);
        capture.promote_transient();
        assert_eq!(capture.steps[&handles[0]], 0);
        assert_eq!(capture.steps[&handles[1]], 1);
        capture.promote_transient();
        assert_eq!(capture.introductions.len(), 2);
    }

    #[test]
    fn released_store_capacity_tracks_remaining_consumers() {
        let mut capture = StructuralCapture::default();
        for i in 0..1000u32 {
            let body = [l(i * 2), l(i * 2 + 2)];
            let recipe = owned(&body, 1, i as u64);
            let handle = recipe.handle;
            capture.record_store_event(&body, ArtifactId::LOCAL, vec![recipe]);
            capture.push_link(CapturedTransientLink {
                artifact: ArtifactId::LOCAL,
                handle,
                record: 0,
                target: TransientLinkTarget::Clause(body.into()),
            });
        }
        for i in 0..999u32 {
            capture.transient_clause_deleted(&[l(i * 2), l(i * 2 + 2)], ArtifactId::LOCAL);
        }
        assert_eq!(capture.live_stores.len(), 1);
        assert!(capture.live_stores.capacity() <= 4);
        assert!(capture.unpromoted.capacity() <= 4);
        assert!(capture.link_slots.capacity() <= 4);
        assert!(capture.consumers.capacity() <= 4);
        assert!(capture.links.capacity() <= 4);
        let body = [l(8000), l(8002)];
        for i in 0..1000u64 {
            capture.record_store_event(&body, ArtifactId::LOCAL, vec![owned(&body, 2, i)]);
        }
        for _ in 0..999 {
            capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
        }
        let queue = &capture.live_stores[&(Box::from(body), ArtifactId::LOCAL)];
        assert_eq!(queue.len(), 1);
        assert!(queue.capacity() <= 4);
    }

    // Consumer ledger with a reference model: drive the capture's own entry points
    // (store, pending submit, delete, root pin/retire, clear, promote, and a committed
    // premise-bearing record that takes the explicit-reference pin) with pseudo-random
    // operation sequences and compare every observable against a model of the live
    // consumers. After every op a recipe is held exactly when its model consumer set is
    // non-empty or it is pending; a released recipe is never resolvable; a held one is;
    // no count goes below zero; the dead counter and the permanent closure-pin reference
    // (a record kept alive only by another retained record) are tracked.
    #[test]
    fn retention_consumer_model_matches_random_sequences() {
        use super::CapturedTerm;
        use crate::certify::{CheckBinding, ScopeId, StepId};
        use std::collections::{HashMap, HashSet, VecDeque};

        type Key = (Vec<Lit>, ArtifactId);

        fn key_of(body: &[Lit], artifact: ArtifactId) -> Key {
            let mut sorted = body.to_vec();
            sorted.sort_unstable();
            (sorted, artifact)
        }

        fn same_body(a: &[Lit], b: &[Lit]) -> bool {
            if a.len() != b.len() {
                return false;
            }
            let mut a = a.to_vec();
            let mut b = b.to_vec();
            a.sort_unstable();
            b.sort_unstable();
            a == b
        }

        struct Rng(u64);
        impl Rng {
            fn next(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 7;
                x ^= x >> 9;
                self.0 = x;
                x
            }
            fn pick(&mut self, n: u64) -> usize {
                (self.next() % n) as usize
            }
        }

        fn release(
            consumers: &mut HashMap<AcceptedStepId, usize>,
            pending: &HashSet<AcceptedStepId>,
            unpromoted: &mut HashSet<AcceptedStepId>,
            has_link: &mut HashSet<AcceptedStepId>,
            root_pins: &mut HashMap<Lit, Vec<AcceptedStepId>>,
            dead: &mut usize,
            h: AcceptedStepId,
        ) {
            if let Some(c) = consumers.get_mut(&h) {
                *c -= 1;
                if *c == 0 {
                    consumers.remove(&h);
                    if !pending.contains(&h) {
                        unpromoted.remove(&h);
                    }
                    has_link.remove(&h);
                    for v in root_pins.values_mut() {
                        v.retain(|x| x != &h);
                    }
                    *dead += 1;
                }
            }
        }

        fn check(
            cap: &StructuralCapture,
            consumers: &HashMap<AcceptedStepId, usize>,
            pending: &HashSet<AcceptedStepId>,
            has_link: &HashSet<AcceptedStepId>,
            dead: usize,
            handles: &[AcceptedStepId],
            tag: &str,
        ) {
            for &h in handles {
                let cap_c = cap.consumers.get(&h).copied().unwrap_or(0);
                let mod_c = consumers.get(&h).copied().unwrap_or(0);
                assert_eq!(cap_c, mod_c, "consumer ledger mismatch at {tag}");
                let cap_p = cap.pending_links().iter().any(|e| e.handle == h);
                assert_eq!(cap_p, pending.contains(&h), "pending mismatch at {tag}");
                let cap_u = cap.unpromoted.contains_key(&h);
                let cap_s = cap.steps.contains_key(&h);
                assert!(
                    !cap_u || mod_c > 0 || pending.contains(&h),
                    "retention leak: held in unpromoted with no live consumer and not pending at {tag}"
                );
                assert!(
                    mod_c == 0 || pending.contains(&h) || cap_u || cap_s,
                    "premature release: live consumer but recipe unresolvable at {tag}"
                );
                let cap_l = cap.links().iter().any(|lk| lk.handle == h);
                assert_eq!(
                    cap_l,
                    has_link.contains(&h),
                    "link presence mismatch at {tag}"
                );
            }
            assert_eq!(cap.dead_records, dead, "dead counter mismatch at {tag}");
        }

        const SEED: u64 = 0x2545F4914F6CDD1D;
        const SEQ: usize = 2000;
        const STEPS: usize = 40;
        const REC: usize = 5;
        const BODY: usize = 4;
        const ART: usize = 3;
        const LIT: usize = 3;

        let (_session, snapshot, _control) = super::super::tests::prepared_script(
            "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(assert a)(check-sat)",
        );
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let rule = super::CertificateRule::TrustedLearnedClause {
            clause: Box::default(),
            scope: ScopeId::FULL,
        };

        let mut ops = 0usize;
        for seq in 0..SEQ {
            let mut rng = Rng(SEED
                .wrapping_add((seq as u64).wrapping_mul(0x9E3779B97F4A7C15))
                .wrapping_mul(0xBF58476D1CE4E5B9)
                ^ 0x94D049BB133111EB);

            let bodies: Vec<Vec<Lit>> = (0..BODY)
                .map(|i| vec![l(i as u32 * 2), l(i as u32 * 2 + 1)])
                .collect();
            let arts: Vec<ArtifactId> = (0..ART)
                .map(|j| ArtifactId::from_raw((j + 1) as u32))
                .collect();
            let lits: Vec<Lit> = (0..LIT).map(|k| l(100 + k as u32)).collect();

            let mut handles: Vec<AcceptedStepId> = Vec::with_capacity(REC + 1);
            let mut recipes: Vec<IntroductionRecipe> = Vec::with_capacity(REC);
            let mut bidx: Vec<usize> = Vec::with_capacity(REC);
            let mut aidx: Vec<usize> = Vec::with_capacity(REC);
            for i in 0..REC {
                let b = rng.pick(BODY as u64);
                let a = rng.pick(ART as u64);
                bidx.push(b);
                aidx.push(a);
                let r = owned(&bodies[b], 1, (i as u64) + 1);
                handles.push(r.handle);
                recipes.push(r.recipe);
            }
            // An anchor record committed up front: the explicit-reference pin's target.
            let anchor_handle = AcceptedStepId::new(9000, StepId::new(seq as u32 + 1));
            let anchor_recipe = owned(&key_body(), 9000, 0);
            handles.push(anchor_handle);
            // A committed premise-bearing record (Conjunct) that names the anchor.
            let conj_handle = AcceptedStepId::new(9001, StepId::new(seq as u32 + 1));

            let mut cap = StructuralCapture::default();
            cap.record(
                &rule,
                anchor_handle,
                anchor_recipe.recipe.clone(),
                &binding,
                super::SubmissionDisposition::Committed,
            );
            let mut consumers: HashMap<AcceptedStepId, usize> = HashMap::new();
            let mut stores: HashMap<Key, VecDeque<Vec<AcceptedStepId>>> = HashMap::new();
            let mut pending: HashSet<AcceptedStepId> = HashSet::new();
            let mut unpromoted: HashSet<AcceptedStepId> = HashSet::new();
            let mut indexed: HashSet<AcceptedStepId> = HashSet::new();
            let mut root_pins: HashMap<Lit, Vec<AcceptedStepId>> = HashMap::new();
            let mut has_link: HashSet<AcceptedStepId> = HashSet::new();
            let mut closure_pinned: HashSet<AcceptedStepId> = HashSet::new();
            let mut dead = 0usize;
            indexed.insert(anchor_handle);

            for step in 0..STEPS {
                ops += 1;
                let tag = format!("seq={seq} step={step}");
                match rng.pick(9) {
                    0 => {
                        let i = rng.pick(REC as u64);
                        let h = handles[i];
                        if indexed.contains(&h) {
                            continue;
                        }
                        let body = &bodies[bidx[i]];
                        let art = arts[aidx[i]];
                        cap.record_store_event(body, art, vec![owned(body, 1, (i as u64) + 1)]);
                        *consumers.entry(h).or_insert(0) += 1;
                        unpromoted.insert(h);
                        stores
                            .entry(key_of(body, art))
                            .or_default()
                            .push_back(vec![h]);
                    }
                    1 => {
                        let i = rng.pick(REC as u64);
                        let h = handles[i];
                        if pending.contains(&h)
                            || indexed.contains(&h)
                            || consumers.contains_key(&h)
                        {
                            continue;
                        }
                        let body = bodies[bidx[i]].clone();
                        cap.record(
                            &rule,
                            h,
                            recipes[i].clone(),
                            &binding,
                            super::SubmissionDisposition::Search(body.clone().into()),
                        );
                        pending.insert(h);
                    }
                    2 => {
                        let body = &bodies[rng.pick(BODY as u64)];
                        let art = arts[rng.pick(ART as u64)];
                        cap.retire_store(body, art);
                        let k = key_of(body, art);
                        if let Some(q) = stores.get_mut(&k) {
                            if let Some(event) = q.pop_front() {
                                for h in event {
                                    release(
                                        &mut consumers,
                                        &pending,
                                        &mut unpromoted,
                                        &mut has_link,
                                        &mut root_pins,
                                        &mut dead,
                                        h,
                                    );
                                }
                                if q.is_empty() {
                                    stores.remove(&k);
                                }
                            }
                        }
                    }
                    3 | 4 => {
                        let lit = lits[rng.pick(LIT as u64)];
                        let body = &bodies[rng.pick(BODY as u64)];
                        let art = arts[rng.pick(ART as u64)];
                        cap.root_source_recorded(lit, body, art);
                        let k = key_of(body, art);
                        let new_handles = if let Some(q) = stores.get(&k) {
                            q.front().cloned().unwrap_or_default()
                        } else {
                            pending
                                .iter()
                                .filter(|h| {
                                    let i = handles.iter().position(|x| x == *h).unwrap();
                                    same_body(&bodies[bidx[i]], body)
                                })
                                .cloned()
                                .collect()
                        };
                        for h in &new_handles {
                            *consumers.entry(*h).or_insert(0) += 1;
                            has_link.insert(*h);
                        }
                        let prev = root_pins.insert(lit, new_handles.clone());
                        if let Some(prev) = prev {
                            for h in prev {
                                release(
                                    &mut consumers,
                                    &pending,
                                    &mut unpromoted,
                                    &mut has_link,
                                    &mut root_pins,
                                    &mut dead,
                                    h,
                                );
                            }
                        }
                    }
                    5 => {
                        let lit = lits[rng.pick(LIT as u64)];
                        cap.root_source_retired(lit);
                        if let Some(prev) = root_pins.remove(&lit) {
                            for h in prev {
                                release(
                                    &mut consumers,
                                    &pending,
                                    &mut unpromoted,
                                    &mut has_link,
                                    &mut root_pins,
                                    &mut dead,
                                    h,
                                );
                            }
                        }
                    }
                    6 => {
                        cap.clear_transient_pending();
                        for h in pending.iter() {
                            if consumers.get(h).copied().unwrap_or(0) > 0 {
                                unpromoted.insert(*h);
                            }
                        }
                        pending.clear();
                    }
                    7 => {
                        cap.promote_transient();
                        for h in pending.iter() {
                            if consumers.get(h).copied().unwrap_or(0) > 0 {
                                unpromoted.insert(*h);
                            }
                        }
                        pending.clear();
                        let survivors: Vec<AcceptedStepId> = unpromoted
                            .iter()
                            .filter(|h| consumers.get(*h).copied().unwrap_or(0) > 0)
                            .cloned()
                            .collect();
                        for h in survivors {
                            unpromoted.remove(&h);
                            indexed.insert(h);
                        }
                    }
                    _ => {
                        // A committed premise-bearing record naming the anchor: takes the
                        // explicit-reference pin (a permanent reference, once per handle).
                        let conj_recipe = IntroductionRecipe::Conjunct {
                            premise: cap.steps[&anchor_handle],
                            path: Box::default(),
                            term: CapturedTerm::Derived(0),
                        };
                        cap.record(
                            &rule,
                            conj_handle,
                            conj_recipe,
                            &binding,
                            super::SubmissionDisposition::Committed,
                        );
                        if closure_pinned.insert(anchor_handle) {
                            *consumers.entry(anchor_handle).or_insert(0) += 1;
                        }
                    }
                }
                check(&cap, &consumers, &pending, &has_link, dead, &handles, &tag);
            }
        }
        eprintln!(
            "retention consumer model: {ops} operations over {SEQ} sequences, invariants held"
        );
    }

    // A replaced root pin must acquire the new source's consumer BEFORE dropping the old.
    // Where old and new are the same recipe held only by the pin (still pending), the wrong
    // order would release and then re-add, incrementing the dead counter once per re-pin.
    #[test]
    fn replaced_root_pin_acquires_before_releasing_same_pending_source() {
        let mut cap = StructuralCapture::default();
        let body = key_body();
        let recipe = owned(&body, 1, 1);
        let handle = recipe.handle;
        cap.pending.push(super::PendingTransient {
            handle,
            recipe: recipe.recipe,
            seq: recipe.seq,
            raw: Some(body.clone().into()),
        });
        cap.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        assert_eq!(cap.consumers[&handle], 1, "one root pin");
        assert_eq!(cap.dead_records, 0);
        cap.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        assert_eq!(
            cap.consumers[&handle], 1,
            "root pin unchanged by a same-source re-pin"
        );
        assert_eq!(
            cap.dead_records, 0,
            "no spurious release on a same-source re-pin"
        );
        assert!(
            cap.links().iter().any(|link| link.handle == handle),
            "the link survives the re-pin"
        );
        cap.clear_transient_pending();
        assert!(cap.pending.is_empty());
        assert!(cap.unpromoted.contains_key(&handle));
        cap.promote_transient();
        assert!(cap.steps.contains_key(&handle), "the recipe is promoted");
        cap.root_source_retired(l(0));
        assert_eq!(cap.dead_records, 1, "released exactly once, at retirement");
        assert!(cap.links().is_empty());
    }

    // A store's transient link carries no final record index until promotion assigns it.
    // Before the epilogue every link names record 0; promotion rewrites each to its recipe's
    // introduction index.
    #[test]
    fn store_link_record_is_assigned_at_promotion() {
        let mut cap = StructuralCapture::default();
        let b1 = key_body();
        let b2 = vec![l(10), l(11)];
        let r1 = owned(&b1, 1, 1);
        let r2 = owned(&b2, 1, 2);
        let h1 = r1.handle;
        let h2 = r2.handle;
        cap.record_store_event(&b1, ArtifactId::LOCAL, vec![r1]);
        cap.push_link(CapturedTransientLink {
            artifact: ArtifactId::LOCAL,
            handle: h1,
            record: 0,
            target: TransientLinkTarget::Clause(b1.clone().into()),
        });
        cap.record_store_event(&b2, ArtifactId::LOCAL, vec![r2]);
        cap.push_link(CapturedTransientLink {
            artifact: ArtifactId::LOCAL,
            handle: h2,
            record: 0,
            target: TransientLinkTarget::Clause(b2.clone().into()),
        });
        assert!(
            cap.introductions.is_empty(),
            "no record is indexed before the epilogue"
        );
        let l1 = cap.links().iter().find(|lk| lk.handle == h1).unwrap();
        let l2 = cap.links().iter().find(|lk| lk.handle == h2).unwrap();
        assert_eq!(l1.record, 0, "provisional index before promotion");
        assert_eq!(l2.record, 0, "provisional index before promotion");
        cap.promote_transient();
        assert_eq!(
            cap.introductions.len(),
            2,
            "both recipes are appended at the epilogue"
        );
        let l1 = cap.links().iter().find(|lk| lk.handle == h1).unwrap();
        let l2 = cap.links().iter().find(|lk| lk.handle == h2).unwrap();
        assert_eq!(
            l1.record, cap.steps[&h1],
            "promotion names the recipe's record"
        );
        assert_eq!(
            l2.record, cap.steps[&h2],
            "promotion names the recipe's record"
        );
        assert_ne!(
            l2.record, 0,
            "the second recipe's link names a real introduction, not the placeholder"
        );
    }

    // The provisional record index a root pin's transient link carries before promotion is the
    // placeholder 0 (no final index is assigned until the epilogue). A wrong fallback would let
    // a reader treat a placeholder as a real introduction.
    #[test]
    fn root_pin_provisional_link_uses_zero_record_before_promotion() {
        use crate::certify::{CheckBinding, ScopeId, StepId};
        let (_session, snapshot, _control) = super::super::tests::prepared_script(
            "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(assert a)(check-sat)",
        );
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let rule = super::CertificateRule::TrustedLearnedClause {
            clause: Box::default(),
            scope: ScopeId::FULL,
        };
        let mut cap = StructuralCapture::default();
        let body = vec![Lit(0), Lit(1), Lit(2)];
        let handle = AcceptedStepId::new(1, StepId::new(1));
        let recipe = owned(&body, 1, 1).recipe;
        // A pending record (Search disposition): not in steps yet.
        cap.record(
            &rule,
            handle,
            recipe,
            &binding,
            super::SubmissionDisposition::Search(body.clone().into()),
        );
        cap.root_source_recorded(l(0), &body, ArtifactId::LOCAL);
        let link = cap
            .links()
            .iter()
            .find(|lk| lk.handle == handle)
            .expect("the root pin created a transient link");
        assert_eq!(
            link.record, 0,
            "the provisional link names no introduction before promotion"
        );
    }

    use super::super::sat::certificate::NoLrat;
    use super::super::{
        solve_with_encoder, CheckingCertificate, Dag, Encoder, EngineAnswer, EngineStats,
        RetainedCheckingCertificate, Solver, TheoryHub, UnsatEvidenceLevel,
    };
    use super::set_release_disabled;
    use crate::check_control::CheckControl;
    use crate::engine::retained::RetainedTables;
    use crate::query::QuerySnapshot;
    use std::time::Instant;

    /// The search-heavy satisfiable first check: the UF cycle plus one
    /// 8-into-7 pigeonhole block with one per-hole constraint dropped, so the
    /// search reaches the clause-database reduction while the answer stays
    /// satisfiable.
    fn reducing_fixture(blocks: usize) -> String {
        let mut s = String::from(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)",
        );
        for c in ['c', 'd'] {
            s.push_str(&format!("(declare-const {c} U)"));
        }
        s.push_str("(declare-fun f (U) U)");
        s.push_str(
            "(assert (= (f a) b))(assert (= (f b) c))(assert (= (f c) a))(assert (not (= a c)))",
        );
        for prefix in ['P', 'Q', 'R', 'S'].into_iter().take(blocks) {
            for i in 0..8usize {
                for j in 0..7usize {
                    s.push_str(&format!("(declare-const {prefix}{i}_{j} Bool)"));
                }
            }
            for i in 0..8usize {
                let lits: Vec<String> = (0..7usize).map(|j| format!("{prefix}{i}_{j}")).collect();
                s.push_str(&format!("(assert (or {}))", lits.join(" ")));
            }
            for i in 0..8usize {
                for a in 0..7usize {
                    for b in (a + 1)..7usize {
                        s.push_str(&format!(
                            "(assert (or (not {prefix}{i}_{a}) (not {prefix}{i}_{b})))"
                        ));
                    }
                }
            }
            for j in 0..7usize {
                for a in 0..8usize {
                    for b in (a + 1)..8usize {
                        if j == 0 && a == 0 && b == 1 {
                            continue;
                        }
                        s.push_str(&format!(
                            "(assert (or (not {prefix}{a}_{j}) (not {prefix}{b}_{j})))"
                        ));
                    }
                }
            }
        }
        format!("{s}(check-sat)")
    }

    /// A checked retained encoder built through the ordinary test path.
    fn reducing_checked_encoder<'a>(
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        dag: &'a Dag,
    ) -> Encoder<'a, RetainedCheckingCertificate<'a>> {
        let mut certificate = CheckingCertificate::<NoLrat, RetainedTables>::with_level(
            snapshot,
            UnsatEvidenceLevel::Lemma,
        );
        certificate.control = Some(control);
        let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
        let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
        while solver.num_vars() < 17 {
            let var = solver.new_var();
            solver.freeze_var(var);
        }
        let view = solver
            .checked_selector_view(snapshot, &transaction)
            .unwrap();
        solver.certificate.bind_current_map(view).unwrap();
        Encoder::new_with_solver(snapshot, dag, solver)
            .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure))
    }

    /// The off default: a checked solve built through the ordinary test path
    /// without the opt-in runs a real search that accepts clauses and releases
    /// stored recipes, yet every history buffer stays raw-empty.
    #[test]
    fn checked_search_without_the_opt_in_records_nothing() {
        set_release_disabled(false);
        let (_session, snapshot, control) =
            super::super::tests::prepared_script(&reducing_fixture(4));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = reducing_checked_encoder(&snapshot, &control, &dag);
        let (answer, certificate) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(
            matches!(answer, EngineAnswer::Sat(_)),
            "the reducing fixture must stay satisfiable"
        );
        let capture = &certificate.structural_capture;
        assert!(
            certificate.checker.emitted_step_count() > 0,
            "the search must accept at least one clause"
        );
        assert!(
            capture.dead_records() > 0,
            "the reducing check must retire at least one stored record"
        );
        assert!(
            capture.signals() > 0,
            "the reducing check must signal deletions"
        );
        assert!(capture.observed.is_empty());
        assert!(capture.dead_recipes.is_empty());
        assert!(certificate.raw_emissions.is_empty());
        assert!(certificate.consumed.is_empty());
        assert!(certificate.sources.is_empty());
        assert!(certificate.rewrite_ids.is_empty());
        assert!(certificate.aliases.is_empty());
        assert!(certificate.definition_trace.is_empty());
        assert!(certificate.transient_sites.is_empty());
        assert!(certificate.transient_raw.is_empty());
        assert!(certificate.transient_theory_payloads.is_empty());
    }

    /// Reading the capture's observed buffer without the opt-in panics at the
    /// read with the capture-observation message.
    #[test]
    #[should_panic(expected = "capture observation was never enabled")]
    fn reading_a_capture_buffer_without_the_opt_in_panics() {
        let capture = StructuralCapture::default();
        capture.observed_records();
    }
}

#[cfg(test)]
mod deletion_count_tests {
    use super::{CaptureStorage, StructuralCapture};
    use crate::engine::{artifact::ArtifactId, lit::Lit};

    #[test]
    fn emptied_original_store_does_not_signal_another_deletion() {
        let body = [Lit(0), Lit(2), Lit(4)];
        let mut capture = StructuralCapture::default();
        capture.record_store_event(
            &body,
            ArtifactId::LOCAL,
            vec![super::tests::owned(&body, 1, 3)],
        );
        for expected_signals in [1, 1] {
            if capture.has_transient_store(&body, ArtifactId::LOCAL) {
                capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
            }
            assert_eq!(capture.signals(), expected_signals);
            assert_eq!(capture.dead_records(), 1);
            assert_eq!(capture.live_store_events(), 0);
        }
    }
}

#[cfg(test)]
mod consumer_retention_tests {
    use super::tests::owned;
    use super::*;

    #[test]
    fn replayed_root_replacement_keeps_its_only_consumer() {
        let body = [Lit(0), Lit(2), Lit(4)];
        let recipe = owned(&body, 1, 1);
        let handle = recipe.handle;
        let mut capture = StructuralCapture::default();
        capture.record_store_event(&body, ArtifactId::LOCAL, vec![recipe]);
        capture.push_link(CapturedTransientLink {
            artifact: ArtifactId::LOCAL,
            handle,
            record: 0,
            target: TransientLinkTarget::Clause(body.into()),
        });
        capture.pin_replayed_root(body[0], handle);
        capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
        capture.pin_replayed_root(body[0], handle);
        assert_eq!(capture.consumers[&handle], 1);
        assert_eq!(capture.dead_records(), 0);
        assert_eq!(capture.links()[0].handle, handle);
        assert!(capture.unpromoted.contains_key(&handle));
        capture.root_source_retired(body[0]);
        assert!(capture.links().is_empty());
        assert!(capture.unpromoted.is_empty());
        assert_eq!(capture.dead_records(), 1);
    }

    #[test]
    fn root_unit_store_replacement_releases_its_previous_recipe() {
        let body = [Lit(0)];
        let old = owned(&body, 1, 1);
        let new = owned(&body, 1, 2);
        let handles = [old.handle, new.handle];
        let registry = crate::engine::artifact::ArtifactRegistry::with_capacity(0);
        let mut capture = StructuralCapture::default();
        for recipe in [old, new] {
            capture.pending.push(PendingTransient {
                handle: recipe.handle,
                recipe: recipe.recipe,
                seq: recipe.seq,
                raw: Some(body.into()),
            });
            capture
                .store_transient_link(
                    crate::engine::sat::certificate::TransientStore::RootUnit {
                        unit: body[0],
                        clause: body.into(),
                    },
                    ArtifactId::LOCAL,
                    &registry,
                    &mut || Ok(()),
                )
                .unwrap();
        }
        assert_eq!(capture.dead_records(), 1);
        assert!(!capture.consumers.contains_key(&handles[0]));
        assert!(!capture.unpromoted.contains_key(&handles[0]));
        assert_eq!(capture.consumers[&handles[1]], 1);
        assert_eq!(capture.links().len(), 1);
        assert_eq!(capture.links()[0].handle, handles[1]);
        capture.promote_transient();
        assert_eq!(capture.record_of_step(handles[1]), Some(0));
        capture.root_source_retired(body[0]);
        assert!(capture.links().is_empty());
        assert!(capture.consumers.is_empty());
        assert_eq!(capture.dead_records(), 2);
    }

    #[test]
    fn store_key_preserves_duplicate_literals() {
        let repeated = [Lit(0), Lit(0), Lit(2)];
        let unique = [Lit(0), Lit(2)];
        let repeated_recipe = owned(&repeated, 1, 1);
        let unique_recipe = owned(&unique, 1, 2);
        let handles = [repeated_recipe.handle, unique_recipe.handle];
        let mut capture = StructuralCapture::default();
        capture.record_store_event(&repeated, ArtifactId::LOCAL, vec![repeated_recipe]);
        capture.record_store_event(&unique, ArtifactId::LOCAL, vec![unique_recipe]);
        capture.transient_clause_deleted(&unique, ArtifactId::LOCAL);
        assert!(capture.consumers.contains_key(&handles[0]));
        assert!(!capture.consumers.contains_key(&handles[1]));
        assert_eq!(
            capture.live_store_events_for_test(&repeated, ArtifactId::LOCAL),
            Some(1)
        );
        assert_eq!(
            capture.live_store_events_for_test(&unique, ArtifactId::LOCAL),
            None
        );
        capture.transient_clause_deleted(&repeated, ArtifactId::LOCAL);
        assert!(capture.consumers.is_empty());
        assert_eq!(capture.dead_records(), 2);
    }
}

#[cfg(test)]
mod consumer_multiplicity_tests {
    use super::*;
    use crate::engine::artifact::ArtifactId;
    use crate::engine::lit::Lit;
    #[test]
    fn duplicate_replayed_stores_keep_a_consumer_after_one_deletion() {
        let mut capture = StructuralCapture::default();
        let body = [Lit(0), Lit(2), Lit(4)];
        let accepted = super::tests::owned(&body, 919, 1);
        let handle = accepted.handle;
        capture.introductions.push(accepted.recipe);
        capture.steps.insert(handle, 0);
        for _ in 0..2 {
            assert!(capture
                .record_approved_link(
                    handle,
                    ArtifactId::LOCAL,
                    TransientLinkTarget::Clause(body.into()),
                    true
                )
                .unwrap());
        }
        eprintln!(
            "duplicate physical approvals: events={} consumers={:?} links={}",
            capture.live_stores.values().map(|q| q.len()).sum::<usize>(),
            capture.consumers.get(&handle),
            capture.links.len()
        );
        capture.transient_clause_deleted(&body, ArtifactId::LOCAL);
        eprintln!(
            "after deleting one of two: events={} consumers={:?} links={}",
            capture.live_stores.values().map(|q| q.len()).sum::<usize>(),
            capture.consumers.get(&handle),
            capture.links.len()
        );
        assert_eq!(
            capture.links.len(),
            1,
            "one physical duplicate still consumes the replay producer"
        );
    }
}

/// The guard behind the capture's reading accessors: the observed and dead-recipe
/// buffers refuse to be handed out unless the release observation switch was armed,
/// so a test missing its opt-in fails at the read instead of asserting on an empty
/// buffer.
#[cfg(test)]
impl StructuralCapture {
    fn assert_observation_enabled(&self) {
        assert!(
            self.observe_releases,
            "capture observation was never enabled; arm it before the first recorded submission (enable_history_recording for a certificate, or observe_releases_for_test for a bare capture)"
        );
    }
    fn observe_or<T>(&self, buf: T) -> T {
        self.assert_observation_enabled();
        buf
    }
}

#[cfg(test)]
mod revision_tests {
    use super::*;

    #[test]
    fn mutable_capture_inputs_revoke_each_recorded_revision() {
        for field in 0..13 {
            let mut capture = StructuralCapture::default();
            let before = capture.input_revision().unwrap();
            match field {
                0 => capture.introductions.clear(),
                1 => capture.fresh.clear(),
                2 => capture.scopes.clear(),
                3 => capture.steps.clear(),
                4 => capture.blocks.clear(),
                5 => *capture.binding = None,
                6 => capture.metadata.clear(),
                7 => capture.clauses.clear(),
                8 => capture.links.clear(),
                9 => capture.pending.clear(),
                10 => capture.artifacts.clear(),
                11 => capture.artifact_indices.clear(),
                12 => capture.normalizations.clear(),
                _ => unreachable!(),
            }
            assert!(
                !before.same_state(&capture.input_revision().unwrap()),
                "{field}"
            );
        }
    }

    #[test]
    fn replacing_a_capture_never_reuses_its_input_identity() {
        let first = StructuralCapture::default();
        let second = StructuralCapture::default();
        assert!(!first
            .input_revision()
            .unwrap()
            .same_state(&second.input_revision().unwrap()));
    }

    #[test]
    fn exhausted_capture_revision_never_issues_a_stamp() {
        let mut capture = StructuralCapture::default();
        capture.introductions.revision = u64::MAX - 1;
        assert!(capture.input_revision().is_some());
        capture.introductions.clear();
        assert!(capture.input_revision().is_none());
        capture.introductions.clear();
        assert!(capture.input_revision().is_none());
    }

    #[test]
    fn local_context_change_revokes_a_capture_revision() {
        let mut capture = StructuralCapture::default();
        let before = capture.input_revision().unwrap();
        capture.local_context = Some(ArtifactId::LOCAL);
        assert!(!before.same_state(&capture.input_revision().unwrap()));
    }
}

#[cfg(test)]
impl StructuralCapture {
    pub(super) fn exhaust_input_revision_for_test(&mut self) {
        self.introductions.revision = u64::MAX;
    }
}

#[cfg(test)]
mod artifact_lookup_tests {
    use super::*;
    use crate::engine::artifact::{
        ArtifactRegistry, PassDiscipline, ProvenanceSet, ScopeToken, ValidityContext,
    };
    use crate::engine::recompute_switch;
    use crate::query::CheckLimits;
    use crate::session::Session;
    use crate::term::Operator;

    fn fixture() -> (StructuralCapture, [ArtifactId; 3]) {
        let mut session = Session::new();
        let symbol = session
            .declare("artifact_lookup", &[], session.bool_sort())
            .unwrap();
        let term = session.construct(Operator::Apply(symbol), &[]).unwrap();
        let sources = std::array::from_fn::<_, 3, _>(|_| session.assert(term, None).unwrap());
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let ids = sources.map(|source| {
            registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Scoped,
                        ProvenanceSet::for_snapshot([source], &snapshot).unwrap(),
                        ValidityContext::Scoped(
                            ScopeToken::for_assertion(&snapshot, source).unwrap(),
                        ),
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        });
        let mut capture = StructuralCapture::default();
        for id in ids[..2].iter().copied().chain(std::iter::once(ids[0])) {
            capture
                .capture_artifact(id, &registry, &mut || Ok(()))
                .unwrap();
        }
        (capture, ids)
    }

    #[test]
    fn owned_artifact_index_returns_the_exact_rows_and_compares_every_lookup() {
        let _switch = recompute_switch::set_off_for_test(false);
        let (capture, ids) = fixture();
        assert_eq!(capture.artifacts.len(), 2);
        let before = recompute_switch::artifact_lookups();
        for (index, id) in ids[..2].iter().copied().enumerate() {
            assert!(std::ptr::eq(
                capture.owned_artifact(id).unwrap(),
                &capture.artifacts[index]
            ));
        }
        assert_eq!(recompute_switch::artifact_lookups() - before, 2);
    }

    #[test]
    fn owned_artifact_lookup_has_its_own_reference_counter() {
        let _switch = recompute_switch::set_off_for_test(false);
        let (capture, ids) = fixture();
        let counts = || {
            [
                recompute_switch::reference_walks(),
                recompute_switch::differential_seals(),
                recompute_switch::plan_recomputes(),
                recompute_switch::census_recaptures(),
                recompute_switch::structural_audits(),
                recompute_switch::plan_inputs(),
                recompute_switch::readiness_consumptions(),
                recompute_switch::preview_handoffs(),
                recompute_switch::replay_records(),
                recompute_switch::introduction_indexes(),
                recompute_switch::query_dags(),
                recompute_switch::detach_comparisons(),
            ]
        };
        let before = counts();
        let lookups = recompute_switch::artifact_lookups();
        assert!(capture.owned_artifact(ids[0]).is_some());
        assert_eq!(counts(), before);
        assert_eq!(recompute_switch::artifact_lookups() - lookups, 1);
    }

    #[test]
    fn owned_artifact_lookup_falls_back_when_the_index_is_absent() {
        let _switch = recompute_switch::set_off_for_test(false);
        let (mut capture, ids) = fixture();
        capture.artifact_indices.clear();
        let before = recompute_switch::artifact_lookups();
        assert!(std::ptr::eq(
            capture.owned_artifact(ids[1]).unwrap(),
            &capture.artifacts[1]
        ));
        assert_eq!(recompute_switch::artifact_lookups(), before);
    }

    #[test]
    fn owned_artifact_lookup_falls_back_when_the_index_is_out_of_bounds() {
        let _switch = recompute_switch::set_off_for_test(true);
        let (mut capture, ids) = fixture();
        capture.artifact_indices.insert(ids[1], usize::MAX);
        assert!(std::ptr::eq(
            capture.owned_artifact(ids[1]).unwrap(),
            &capture.artifacts[1]
        ));
    }

    #[test]
    fn owned_artifact_lookup_falls_back_when_the_index_names_a_different_id() {
        let _switch = recompute_switch::set_off_for_test(true);
        let (mut capture, ids) = fixture();
        capture.artifact_indices.insert(ids[1], 0);
        assert!(std::ptr::eq(
            capture.owned_artifact(ids[1]).unwrap(),
            &capture.artifacts[1]
        ));
    }

    #[test]
    fn owned_artifact_lookup_does_not_accept_missing_ownership() {
        let _switch = recompute_switch::set_off_for_test(true);
        let (mut capture, ids) = fixture();
        assert!(capture.owned_artifact(ids[2]).is_none());
        capture.artifact_indices.insert(ids[2], 0);
        assert!(capture.owned_artifact(ids[2]).is_none());
        capture.artifact_indices.insert(ids[2], usize::MAX);
        assert!(capture.owned_artifact(ids[2]).is_none());
    }

    fn duplicate_with_wrong_index() -> (StructuralCapture, ArtifactId) {
        let (mut capture, ids) = fixture();
        let duplicate = CapturedArtifact {
            id: ids[0],
            metadata: capture.artifacts[0].metadata.clone(),
            ancestry: capture.artifacts[0].ancestry.clone(),
        };
        capture.artifacts.push(duplicate);
        capture.artifact_indices.insert(ids[0], 2);
        (capture, ids[0])
    }

    #[test]
    fn owned_artifact_lookup_reference_refuses_a_wrong_matching_index() {
        let _switch = recompute_switch::set_off_for_test(false);
        let (capture, id) = duplicate_with_wrong_index();
        let result =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| capture.owned_artifact(id)));
        assert!(result.is_err());
    }

    #[test]
    fn owned_artifact_lookup_reference_is_off_in_measurement_builds() {
        let _switch = recompute_switch::set_off_for_test(true);
        let (capture, id) = duplicate_with_wrong_index();
        let before = recompute_switch::artifact_lookups();
        assert!(std::ptr::eq(
            capture.owned_artifact(id).unwrap(),
            &capture.artifacts[2]
        ));
        assert_eq!(recompute_switch::artifact_lookups(), before);
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
fn normalization_hash(record: &super::super::sat::certificate::RootNormalization) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = crate::engine::hash::FxHasher::default();
    record.hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
#[path = "normalization_membership_tests.rs"]
mod normalization_membership_tests;
