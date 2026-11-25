use std::sync::Arc;

use crate::query::{QueryCaptureIdentity, QuerySnapshot};
use crate::session::AssertionId;
use crate::term::{Operator, Sort, Term};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct StepId(u32);

impl StepId {
    pub(crate) const fn new(index: u32) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct FreshTermId(u32);

impl FreshTermId {
    pub(super) const fn new(index: u32) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct FreshAtomId(u32);

impl FreshAtomId {
    pub(super) const fn new(index: u32) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ScopeId(u32);

impl ScopeId {
    pub(crate) const FULL: Self = Self(0);

    pub(super) const fn new(index: u32) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> u32 {
        self.0
    }

    #[cfg(test)]
    pub(super) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct AcceptedStepId {
    stream: u64,
    step: StepId,
}

impl AcceptedStepId {
    pub(crate) const fn new(stream: u64, step: StepId) -> Self {
        Self { stream, step }
    }

    pub(super) const fn stream(self) -> u64 {
        self.stream
    }

    pub(super) const fn step(self) -> StepId {
        self.step
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum TermRef {
    Original(Term),
    Fresh(FreshTermId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum AtomRef {
    Term(TermRef),
    SatVariable(u32),
    Fresh(FreshAtomId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Literal {
    pub(crate) atom: AtomRef,
    pub(crate) positive: bool,
}

impl Literal {
    pub(crate) const fn positive(atom: AtomRef) -> Self {
        Self {
            atom,
            positive: true,
        }
    }

    pub(crate) const fn negative(atom: AtomRef) -> Self {
        Self {
            atom,
            positive: false,
        }
    }
}

pub(crate) type Clause = Box<[Literal]>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SatLiteral {
    pub(crate) variable: u32,
    pub(crate) positive: bool,
}

pub(crate) type SatClause = Box<[SatLiteral]>;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum InputOccurrence {
    Assertion(AssertionId),
    Assumption(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BoundAssumption {
    pub(crate) ordinal: u32,
    pub(crate) term: Term,
    pub(crate) atom: Term,
    pub(crate) negated: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct AssertionOccurrence {
    id: AssertionId,
    term: Term,
}

#[derive(Clone, Debug)]
pub(crate) struct CheckBinding {
    capture: QueryCaptureIdentity,
    originals_owner: Option<u64>,
    assertions: BindingSlice<AssertionOccurrence>,
    assumptions: BindingSlice<BoundAssumption>,
}

#[derive(Clone, Debug)]
enum BindingSlice<T> {
    Shared(Arc<[T]>),
    Owned(Vec<T>),
}

impl<T> std::ops::Deref for BindingSlice<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match self {
            Self::Shared(values) => values,
            Self::Owned(values) => values,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckBindingError {
    AssumptionOrdinalOverflow,
}

impl CheckBinding {
    pub(crate) fn for_snapshot(snapshot: &QuerySnapshot) -> Result<Self, CheckBindingError> {
        let assertions = snapshot
            .assertions()
            .iter()
            .map(|assertion| AssertionOccurrence {
                id: assertion.id,
                term: assertion.term,
            })
            .collect::<Arc<[_]>>();
        let assumptions = snapshot
            .assumptions()
            .iter()
            .enumerate()
            .map(|(ordinal, assumption)| {
                Ok(BoundAssumption {
                    ordinal: ordinal
                        .try_into()
                        .map_err(|_| CheckBindingError::AssumptionOrdinalOverflow)?,
                    term: assumption.term,
                    atom: assumption.atom,
                    negated: assumption.negated,
                })
            })
            .collect::<Result<Vec<_>, _>>()?
            .into();
        Ok(Self {
            capture: snapshot.capture_identity(),
            originals_owner: snapshot.originals_owner(),
            assertions: BindingSlice::Shared(assertions),
            assumptions: BindingSlice::Shared(assumptions),
        })
    }

    pub(crate) fn matches_capture(&self, capture: &QueryCaptureIdentity) -> bool {
        self.capture.same_identity(capture)
    }

    pub(crate) fn matches_snapshot(&self, snapshot: &QuerySnapshot) -> bool {
        if snapshot.quantified_originals().is_some() {
            return false;
        }
        self.capture.same_identity(&snapshot.capture_identity())
            && self.assertions.len() == snapshot.assertions().len()
            && self
                .assertions
                .iter()
                .zip(snapshot.assertions())
                .all(|(bound, assertion)| bound.id == assertion.id && bound.term == assertion.term)
            && self.assumptions.len() == snapshot.assumptions().len()
            && self
                .assumptions
                .iter()
                .zip(snapshot.assumptions())
                .enumerate()
                .all(|(ordinal, (bound, assumption))| {
                    bound.ordinal as usize == ordinal
                        && bound.term == assumption.term
                        && bound.atom == assumption.atom
                        && bound.negated == assumption.negated
                })
    }

    pub(crate) fn assumptions(&self) -> &[BoundAssumption] {
        &self.assumptions
    }

    pub(crate) fn assertion_ids(&self) -> impl ExactSizeIterator<Item = AssertionId> + '_ {
        self.assertions.iter().map(|occurrence| occurrence.id)
    }

    pub(crate) fn same_check(&self, other: &Self) -> bool {
        self.capture.same_identity(&other.capture)
            && self.originals_owner == other.originals_owner
            && *self.assertions == *other.assertions
            && *self.assumptions == *other.assumptions
    }

    pub(super) fn assertion_terms(&self) -> impl ExactSizeIterator<Item = Term> + '_ {
        self.assertions.iter().map(|occurrence| occurrence.term)
    }

    pub(super) fn capture(&self) -> &QueryCaptureIdentity {
        &self.capture
    }
    pub(crate) fn session(&self) -> u64 {
        self.capture.session()
    }

    pub(super) fn assertion_term(&self, id: AssertionId) -> Option<Term> {
        self.assertion_at(id).map(|(_, term)| term)
    }

    /// The position of assertion `id` among the bound assertions, with its term.
    pub(super) fn assertion_at(&self, id: AssertionId) -> Option<(usize, Term)> {
        self.assertions
            .binary_search_by_key(&id, |occurrence| occurrence.id)
            .ok()
            .map(|index| (index, self.assertions[index].term))
    }

    /// [`Self::assertion_at`] that first tries position `hint`; with distinct ids both find the
    /// same position.
    pub(super) fn assertion_near(&self, id: AssertionId, hint: usize) -> Option<(usize, Term)> {
        match self.assertions.get(hint) {
            Some(occurrence) if occurrence.id == id => Some((hint, occurrence.term)),
            _ => self.assertion_at(id),
        }
    }

    /// Whether the bound assertion ids strictly increase and each assumption's ordinal is its
    /// position, so an occurrence's position is found without a table.
    pub(super) fn positional(&self) -> bool {
        self.assertions
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id)
            && self
                .assumptions
                .iter()
                .enumerate()
                .all(|(position, assumption)| assumption.ordinal as usize == position)
    }

    pub(super) fn assertion_count(&self) -> usize {
        self.assertions.len()
    }

    pub(super) fn assumption(&self, ordinal: u32) -> Option<BoundAssumption> {
        self.assumptions
            .get(ordinal as usize)
            .copied()
            .filter(|assumption| assumption.ordinal == ordinal)
    }

    pub(super) fn input_term(&self, occurrence: InputOccurrence) -> Option<Term> {
        match occurrence {
            InputOccurrence::Assertion(id) => self.assertion_term(id),
            InputOccurrence::Assumption(ordinal) => {
                self.assumption(ordinal).map(|assumption| assumption.term)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DefinitionDirection {
    Forward,
    Reverse,
    Both,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RewriteRuleId(u16);

impl RewriteRuleId {
    pub(crate) const DOUBLE_NEGATION: Self = Self(1);
    pub(crate) const REFLEXIVE_EQUALITY: Self = Self(2);
    pub(crate) const EQUALITY_SYMMETRY: Self = Self(3);

    pub(crate) const ALL: [Self; 3] = [
        Self::DOUBLE_NEGATION,
        Self::REFLEXIVE_EQUALITY,
        Self::EQUALITY_SYMMETRY,
    ];

    pub(crate) const fn from_raw(raw: u16) -> Self {
        Self(raw)
    }

    pub(super) const fn raw(self) -> u16 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct OrbitRuleId(u16);

impl OrbitRuleId {
    pub(crate) const QF_UF_ORBIT_RESTRICTION_V1: Self = Self(1);

    pub(crate) const fn from_raw(raw: u16) -> Self {
        Self(raw)
    }

    pub(super) const fn raw(self) -> u16 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct QfUfOrbitBlockId(u32);

impl QfUfOrbitBlockId {
    pub(super) const fn new(index: u32) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum QfUfNode {
    Term(TermRef),
    Bool(bool),
    Equality([QfUfTerm; 2]),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum QfUfTerm {
    Term(TermRef),
    Bool(bool),
}

impl From<QfUfTerm> for QfUfNode {
    fn from(term: QfUfTerm) -> Self {
        match term {
            QfUfTerm::Term(term) => Self::Term(term),
            QfUfTerm::Bool(value) => Self::Bool(value),
        }
    }
}

impl TryFrom<QfUfNode> for QfUfTerm {
    type Error = ();

    fn try_from(node: QfUfNode) -> Result<Self, Self::Error> {
        match node {
            QfUfNode::Term(term) => Ok(Self::Term(term)),
            QfUfNode::Bool(value) => Ok(Self::Bool(value)),
            QfUfNode::Equality(_) => Err(()),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TheoryPayload {
    QfUfOrderedConflict {
        literals: Box<[QfUfNode]>,
        steps: Box<[QfUfOrderedStep]>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum QfUfOrderedStep {
    Congruence {
        left: QfUfNode,
        right: QfUfNode,
        swapped: bool,
    },
    EqualityTrue {
        node: QfUfNode,
    },
    EqualityFalse {
        node: QfUfNode,
    },
    EqualityArguments {
        node: QfUfNode,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct QfUfOrbitPermutationV1 {
    pub(crate) members: Box<[TermRef]>,
    pub(crate) transposition: Box<[TermRef]>,
    pub(crate) cycle: Box<[TermRef]>,
}

#[derive(Clone, Debug)]
pub(crate) struct QfUfOrbitRestrictionV1 {
    pub(crate) binding: CheckBinding,
    pub(crate) block: QfUfOrbitBlockId,
    pub(crate) position: u32,
    pub(crate) permutation: QfUfOrbitPermutationV1,
    pub(crate) range_premise: AcceptedStepId,
    pub(crate) candidate: TermRef,
    pub(crate) fresh: TermRef,
    pub(crate) clause: Clause,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct LratHint {
    pub(crate) premise: AcceptedStepId,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct AcceptedClauseId {
    pub(crate) premise: AcceptedStepId,
    pub(crate) index: u32,
}

impl AcceptedClauseId {
    pub(crate) const fn new(premise: AcceptedStepId, index: u32) -> Self {
        Self { premise, index }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UnsatEvidenceLevel {
    Trusted,
    Lemma,
    Full,
}

impl UnsatEvidenceLevel {
    pub(crate) const fn satisfies(self, requested: Self) -> bool {
        matches!(
            (self, requested),
            (Self::Full, _)
                | (Self::Lemma, Self::Lemma | Self::Trusted)
                | (Self::Trusted, Self::Trusted)
        )
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CertificateStep {
    pub(crate) id: StepId,
    pub(crate) check: QueryCaptureIdentity,
    pub(crate) rule: CertificateRule,
}

#[derive(Clone, Debug)]
pub(crate) enum CertificateRule {
    SatAtom {
        variable: u32,
        term: TermRef,
    },
    SatEqualityAtom {
        variable: u32,
        left: TermRef,
        right: TermRef,
    },
    SatDefinition {
        variable: u32,
        term: TermRef,
        direction: DefinitionDirection,
        auxiliaries: Box<[(u32, TermRef)]>,
        clauses: Box<[SatClause]>,
        scope: ScopeId,
    },
    SatTermIte {
        term: TermRef,
        clauses: Box<[SatClause]>,
        scope: ScopeId,
    },
    SatLiteralAlias {
        term: TermRef,
        literal: SatLiteral,
    },
    SatProxy {
        variable: u32,
        term: TermRef,
        source: SatLiteral,
        clauses: Box<[SatClause]>,
        scope: ScopeId,
    },
    SatRoot {
        occurrence: InputOccurrence,
        clause: SatClause,
    },
    SatRootLowering {
        occurrence: InputOccurrence,
        clauses: Box<[SatClause]>,
    },
    SatImpliedEquality {
        source: InputOccurrence,
        clause: SatClause,
        scope: ScopeId,
    },
    OriginalRoot {
        occurrence: InputOccurrence,
        term: TermRef,
    },
    FreshTerm {
        id: FreshTermId,
        sort: Sort,
        operator: Operator,
        arguments: Box<[TermRef]>,
    },
    DefinitionalCnf {
        defined: FreshAtomId,
        term: TermRef,
        direction: DefinitionDirection,
        clauses: Box<[Clause]>,
        scope: ScopeId,
    },
    Rewrite {
        rule: RewriteRuleId,
        from: TermRef,
        to: TermRef,
        premises: Box<[AcceptedStepId]>,
        scope: ScopeId,
    },
    GuardedScope {
        id: ScopeId,
        support: Box<[AssertionId]>,
        assumptions: Box<[BoundAssumption]>,
    },
    TheoryLemma {
        clause: Clause,
        payload: TheoryPayload,
        scope: ScopeId,
    },
    QfUfImpliedEquality {
        source: InputOccurrence,
        positive: bool,
        equality: TermRef,
        scope: ScopeId,
    },
    QfUfOrbitRestrictionV1 {
        rule: OrbitRuleId,
        restriction: QfUfOrbitRestrictionV1,
    },
    Rup {
        clause: Clause,
        hints: Box<[AcceptedClauseId]>,
        scope: ScopeId,
    },
    TrustedLearnedClause {
        clause: Clause,
        scope: ScopeId,
    },
    #[cfg(test)]
    LearnedLrat {
        clause: Clause,
        hints: Box<[LratHint]>,
        scope: ScopeId,
    },
    FinalConflict {
        premise: AcceptedStepId,
        requested: UnsatEvidenceLevel,
    },
    Delete {
        steps: Box<[AcceptedStepId]>,
    },
    DeleteClauses {
        clauses: Box<[AcceptedClauseId]>,
    },
    ConjunctElimination {
        premise: AcceptedStepId,
        path: Box<[u32]>,
        term: TermRef,
    },
    SatDefaultEncoding {
        term: TermRef,
        literal: SatLiteral,
        direction: DefinitionDirection,
        auxiliaries: Box<[(u32, TermRef)]>,
        clauses: Box<[SatClause]>,
        scope: ScopeId,
    },
    SatReflexiveEquality {
        left: TermRef,
        right: TermRef,
        literal: SatLiteral,
    },
    SatEqualityAlias {
        left: TermRef,
        right: TermRef,
        literal: SatLiteral,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertificateIncomplete {
    CertificationDisabled,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertificateError {
    BindingMismatch,
    CheckMismatch,
    StepOutOfOrder { expected: u32, actual: u32 },
    StepIdentityExhausted,
    FreshTermOutOfOrder { expected: u32, actual: u32 },
    FreshAtomOutOfOrder { expected: u32, actual: u32 },
    ScopeOutOfOrder { expected: u32, actual: u32 },
    CrossStreamPremise,
    ForwardPremise,
    DeletedPremise,
    InvalidOriginalRoot,
    UnknownTerm,
    InvalidFreshTerm,
    InvalidDefinition,
    UnknownRewriteRule,
    InvalidRewrite,
    AlienScope,
    InvalidGuard,
    InvalidQfUfWitness,
    InvalidTheoryLemma,
    InvalidImpliedEquality,
    UnknownOrbitRule,
    InvalidSymmetryWitness,
    UnsupportedQfUfOrbitCanonicalFormV1,
    InvalidTrustedLearnedClause,
    TrustedLearnedClauseAtFull,
    RupAtomIdentityExhausted,
    RupTimestampExhausted,
    InvalidRupClause,
    RupDuplicateLiteral,
    RupTautologicalClause,
    RupHintMissing,
    RupHintDeleted,
    RupHintStale,
    RupHintDuplicate,
    RupHintScopeMismatch,
    RupHintSatisfied { position: u32 },
    RupHintNotUnit { position: u32 },
    RupChainReordered { position: u32 },
    RupConflictBeforeEnd { position: u32 },
    RupConflictExpected,
    RupEmptyClauseRequiresConflict,
    EvidenceLevelMismatch,
    FinalConflictExpected,
    DuplicateDeletion,
    AlreadyFinalized,
    StreamPoisoned,
    InvalidConjunctElimination,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertificateOutcome {
    Accepted(AcceptedStepId),
    Incomplete(CertificateIncomplete),
    Rejected(CertificateError),
}

#[cfg(any(test, feature = "certify"))]
impl CheckBinding {
    pub(crate) fn for_snapshot_controlled(
        snapshot: &QuerySnapshot,
        poller: &mut super::qf_uf::Poller<'_>,
    ) -> Result<Self, super::qf_uf::CertifierFailure> {
        let mut assertions = Vec::new();
        poller.reserve(&mut assertions, snapshot.assertions().len())?;
        for assertion in snapshot.assertions() {
            poller.visit()?;
            assertions.push(AssertionOccurrence {
                id: assertion.id,
                term: assertion.term,
            });
        }
        let mut assumptions = Vec::new();
        poller.reserve(&mut assumptions, snapshot.assumptions().len())?;
        for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
            poller.visit()?;
            assumptions.push(BoundAssumption {
                ordinal: ordinal
                    .try_into()
                    .map_err(|_| super::qf_uf::CandidateError::WrongCapture)?,
                term: assumption.term,
                atom: assumption.atom,
                negated: assumption.negated,
            });
        }
        Ok(Self {
            capture: snapshot.capture_identity(),
            originals_owner: snapshot.originals_owner(),
            assertions: BindingSlice::Owned(assertions),
            assumptions: BindingSlice::Owned(assumptions),
        })
    }

    pub(crate) fn matches_original_snapshot(&self, snapshot: &QuerySnapshot) -> bool {
        self.capture.same_identity(&snapshot.capture_identity())
            && self.originals_owner == snapshot.originals_owner()
            && self.assertions.len() == snapshot.assertions().len()
            && self
                .assertions
                .iter()
                .zip(snapshot.assertions())
                .all(|(bound, actual)| bound.id == actual.id && bound.term == actual.term)
            && self.assumptions.len() == snapshot.assumptions().len()
            && self
                .assumptions
                .iter()
                .zip(snapshot.assumptions())
                .enumerate()
                .all(|(ordinal, (bound, actual))| {
                    bound.ordinal as usize == ordinal
                        && bound.term == actual.term
                        && bound.atom == actual.atom
                        && bound.negated == actual.negated
                })
    }

    pub(crate) fn originals<'a>(
        &self,
        snapshot: &'a QuerySnapshot,
    ) -> Result<
        crate::query::quantified::OriginalQueryView<'a>,
        crate::query::quantified::OriginalLookupError,
    > {
        if !self.matches_original_snapshot(snapshot) {
            return Err(crate::query::quantified::OriginalLookupError::WrongCapture);
        }
        snapshot.original_view()
    }
}

#[cfg(test)]
#[path = "schema_tests.rs"]
mod tests;

#[cfg(test)]
mod finite_binding_tests {
    use super::*;

    #[test]
    fn original_owner_mismatch_is_rejected_with_identical_capture_and_roster() {
        let mut session = crate::session::Session::try_with_config(crate::query::SessionConfig {
            logic: crate::query::Logic::Uf,
            ..crate::query::SessionConfig::default()
        })
        .unwrap();
        let sort = session.declare_sort("S").unwrap();
        let yes = session.bool_const(true).unwrap();
        let quantified = session.forall(sort, yes).unwrap();
        session.assert(quantified, None).unwrap();
        let snapshot = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let mut binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        assert!(binding.matches_original_snapshot(&snapshot));
        assert!(binding.originals_owner.is_some());
        binding.originals_owner = None;
        assert!(matches!(
            binding.originals(&snapshot),
            Err(crate::query::quantified::OriginalLookupError::WrongCapture)
        ));
    }

    #[test]
    fn controlled_binding_matches_shared_binding_and_stops_for_memory() {
        let mut session = crate::session::Session::new();
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        let snapshot = session
            .prepare_query(&[], crate::query::CheckLimits::default())
            .unwrap();
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        let mut poller = super::super::qf_uf::Poller::bounded(&control, usize::MAX);
        let binding = CheckBinding::for_snapshot_controlled(&snapshot, &mut poller).unwrap();
        assert!(binding.same_check(&CheckBinding::for_snapshot(&snapshot).unwrap()));
        let mut poller = super::super::qf_uf::Poller::bounded(&control, 0);
        assert!(matches!(
            CheckBinding::for_snapshot_controlled(&snapshot, &mut poller),
            Err(super::super::qf_uf::CertifierFailure::Stopped(_))
        ));
    }
}
