use super::structural_capture::{
    CaptureStorage, CapturedAtom, CapturedClause, CapturedLiteral, CapturedTerm, CapturedUfNode,
    CapturedUfStep, CapturedUfTerm, IntroductionRecipe, StructuralCapture, TransientLinkTarget,
};
use super::structural_transfer::CaptureCarrier;
use super::*;
use crate::engine::hash::FxHashSet;
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::certificate::{AttachmentSink, RootNormalizationOutcome};
use crate::engine::sat::retained::{
    CheckedOccurrenceSnapshot, CheckedOccurrenceSource, InspectedRawEmission, SelectorProjection,
};
use crate::session::AssertionId;
use crate::term::Term;
use std::cell::{Cell, RefCell};
use std::num::NonZeroUsize;
use std::rc::Rc;

#[path = "replay_retirement.rs"]
mod semantic_retirement;

#[cfg(test)]
use crate::engine::sat::retained::{CheckedRawEmission, CheckedSelectorView};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct ClauseOrigin {
    pub(super) record: usize,
    pub(super) ordinal: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ClauseDiscovery {
    Exact,
    Local,
    Normalization,
    Transient,
    RootConsequence,
    Administrative,
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::engine) struct ReplayPlan {
    pub(in crate::engine) records: Vec<usize>,
    pub(super) occurrences: Vec<Option<ClauseOrigin>>,
    pub(super) discoveries: Vec<ClauseDiscovery>,
}

fn rejected(reason: ReplayIncompatibility) -> RetainedPreparationError {
    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
}

type PlanResult<T> = Result<T, RetainedPreparationError>;
type ResolvedClause = (ClauseOrigin, ClauseDiscovery, Vec<ArtifactId>);

// Cold index construction crosses the direct scan at four repeated lookups.
const INDEX_MIN_LOOKUPS: usize = 4;

#[cfg(test)]
type DiscoveryMeasurement = (Vec<PlanResult<Option<ResolvedClause>>>, u128, u128);

// Singleton index keys own their row inline; additional rows retain insertion order.
#[derive(Default)]
enum IndexedRows<T> {
    #[default]
    Empty,
    One(T),
    Many(Vec<T>),
}

impl<T: Copy> IndexedRows<T> {
    fn push(&mut self, row: T) {
        match self {
            Self::Empty => *self = Self::One(row),
            Self::One(first) => *self = Self::Many(vec![*first, row]),
            Self::Many(rows) => rows.push(row),
        }
    }
}

impl<T> std::ops::Deref for IndexedRows<T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Empty => &[],
            Self::One(row) => std::slice::from_ref(row),
            Self::Many(rows) => rows,
        }
    }
}

impl<'a, T> IntoIterator for &'a IndexedRows<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

fn unique_candidate(found: &mut Option<ResolvedClause>, next: ResolvedClause) -> PlanResult<()> {
    if found.as_ref().is_some_and(|previous| previous.0 != next.0) {
        return Err(rejected(ReplayIncompatibility::InvalidRecipe));
    }
    if found.is_none() {
        *found = Some(next);
    }
    Ok(())
}

fn clause_body(
    capture: &StructuralCapture,
    index: &ReplayIndex,
    origin: ClauseOrigin,
) -> PlanResult<LiteralBody> {
    let recipe = capture
        .introductions()
        .get(origin.record)
        .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
    let logical = match recipe {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            return clauses
                .get(origin.ordinal as usize)
                .map(|clause| LiteralBody::from_slice(clause))
                .ok_or_else(|| rejected(ReplayIncompatibility::InvalidRecipe))
        }
        IntroductionRecipe::ImpliedEquality { clause, .. } if origin.ordinal == 0 => {
            return Ok(LiteralBody::from_slice(clause))
        }
        IntroductionRecipe::Orbit(orbit) if origin.ordinal == 0 => &orbit.clause,
        IntroductionRecipe::Theory(theory) if origin.ordinal == 0 => &theory.clause,
        IntroductionRecipe::TrustedLearned { clause, .. } if origin.ordinal == 0 => clause,
        _ => return Err(rejected(ReplayIncompatibility::InvalidRecipe)),
    };
    logical
        .iter()
        .map(|literal| {
            let positive = match literal.atom {
                CapturedAtom::SatVariable(variable) => variable.pos(),
                CapturedAtom::Term(term) => index
                    .provider(term, origin.record)
                    .map(|(_, literal)| literal)
                    .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?,
            };
            Ok(if literal.positive {
                positive
            } else {
                !positive
            })
        })
        .collect::<PlanResult<Vec<_>>>()
        .map(|body| LiteralBody::from_slice(&body))
}

// Binary Boolean gate clauses fit in three literals; longer bodies spill intact.
const INLINE_LITERALS: usize = 3;

#[derive(Clone)]
enum LiteralBody {
    Inline {
        literals: [Lit; INLINE_LITERALS],
        len: u8,
    },
    #[allow(
        clippy::rc_buffer,
        reason = "A thin pointer keeps short body keys inline; long bodies are shared and immutable."
    )]
    Heap(Rc<Vec<Lit>>),
}

impl LiteralBody {
    fn from_slice(body: &[Lit]) -> Self {
        if body.len() > INLINE_LITERALS {
            Self::Heap(Rc::new(body.to_vec()))
        } else {
            let mut literals = [Lit(0); INLINE_LITERALS];
            literals[..body.len()].copy_from_slice(body);
            Self::Inline {
                literals,
                len: body.len() as u8,
            }
        }
    }

    fn as_slice(&self) -> &[Lit] {
        match self {
            Self::Inline { literals, len } => &literals[..usize::from(*len)],
            Self::Heap(literals) => literals,
        }
    }
}

impl PartialEq for LiteralBody {
    fn eq(&self, other: &Self) -> bool {
        #[cfg(test)]
        build_meter::record_comparison(self.as_slice().len());
        self.as_slice() == other.as_slice()
    }
}
impl Eq for LiteralBody {}

impl std::hash::Hash for LiteralBody {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(self.as_slice(), state);
    }
}

fn project_body(body: &[Lit], view: &SelectorProjection) -> PlanResult<LiteralBody> {
    #[cfg(test)]
    build_meter::record_projection(body.len());
    let mut literals = [Lit(0); INLINE_LITERALS];
    let mut len = 0;
    let mut overflow: Option<Vec<Lit>> = None;
    for &literal in body {
        if view.is_selector(literal.var()) {
            if literal.is_negated() {
                continue;
            }
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
        if let Some(overflow) = &mut overflow {
            overflow.push(literal);
        } else if len < INLINE_LITERALS {
            literals[len] = literal;
            len += 1;
        } else {
            let mut spilled = literals.to_vec();
            spilled.push(literal);
            overflow = Some(spilled);
        }
    }
    if let Some(mut overflow) = overflow {
        overflow.sort_unstable();
        overflow.dedup();
        if overflow.len() > INLINE_LITERALS {
            return Ok(LiteralBody::Heap(Rc::new(overflow)));
        }
        len = overflow.len();
        literals[..len].copy_from_slice(&overflow);
    } else {
        literals[..len].sort_unstable();
        let mut unique = 0;
        for index in 0..len {
            if unique == 0 || literals[index] != literals[unique - 1] {
                literals[unique] = literals[index];
                unique += 1;
            }
        }
        len = unique;
    }
    Ok(LiteralBody::Inline {
        literals,
        len: len as u8,
    })
}

// Duplicate Root ordinals share authority only within their accepted record.
fn same_root_clause(
    capture: &StructuralCapture,
    first: &CapturedClause,
    next: &CapturedClause,
) -> bool {
    if first.record != next.record || first.artifact != next.artifact {
        return false;
    }
    let Some(IntroductionRecipe::Root { clauses, .. }) = capture.introductions().get(first.record)
    else {
        return false;
    };
    let (Some(left), Some(right)) = (
        clauses.get(first.ordinal as usize),
        clauses.get(next.ordinal as usize),
    ) else {
        return false;
    };
    if left.len() != right.len() {
        return false;
    }
    if left == right {
        return true;
    }
    let mut left = left.to_vec();
    let mut right = right.to_vec();
    left.sort_unstable();
    right.sort_unstable();
    left == right
}

#[derive(Clone)]
struct BodyEntry {
    first_position: usize,
    ambiguity_position: Option<NonZeroUsize>,
}

impl BodyEntry {
    fn ambiguity_position(&self) -> Option<usize> {
        self.ambiguity_position.map(|position| position.get() - 1)
    }

    fn observe(&mut self, origin: ClauseOrigin, position: usize, capture: &StructuralCapture) {
        let first = &capture.clauses()[self.first_position];
        if (first.record, first.ordinal) != (origin.record, origin.ordinal)
            && !same_root_clause(capture, first, &capture.clauses()[position])
            && self.ambiguity_position.is_none()
        {
            self.ambiguity_position = NonZeroUsize::new(position + 1);
        }
    }
}

#[derive(Default)]
enum BodyEntries {
    #[default]
    Empty,
    One(LiteralBody, BodyEntry),
    Many(FxHashMap<LiteralBody, BodyEntry>),
}

impl BodyEntries {
    fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    fn get(&self, body: &LiteralBody) -> Option<&BodyEntry> {
        match self {
            Self::Empty => None,
            Self::One(key, entry) => (key == body).then_some(entry),
            Self::Many(entries) => entries.get(body),
        }
    }

    fn insert(
        &mut self,
        body: LiteralBody,
        position: usize,
        origin: ClauseOrigin,
        capture: &StructuralCapture,
        capacity: usize,
    ) {
        if let Self::One(key, entry) = self {
            if *key == body {
                entry.observe(origin, position, capture);
                return;
            }
        }
        if matches!(self, Self::Empty) {
            *self = Self::One(
                body,
                BodyEntry {
                    first_position: position,
                    ambiguity_position: None,
                },
            );
            return;
        }
        if matches!(self, Self::One(..)) {
            let Self::One(key, entry) = std::mem::take(self) else {
                unreachable!()
            };
            let mut entries = FxHashMap::with_capacity_and_hasher(capacity, Default::default());
            entries.insert(key, entry);
            *self = Self::Many(entries);
        }
        let Self::Many(entries) = self else {
            unreachable!()
        };
        entries
            .entry(body)
            .or_insert(BodyEntry {
                first_position: position,
                ambiguity_position: None,
            })
            .observe(origin, position, capture);
    }
}

type BodyIndex = (BodyEntries, Option<(usize, RetainedPreparationError)>);

#[derive(Clone, Copy)]
struct RootCandidate {
    position: usize,
    origin: ClauseOrigin,
    artifact: ArtifactId,
}

#[derive(Clone, Copy, Default)]
struct RootEntry {
    first: Option<RootCandidate>,
    ambiguity: Option<RootCandidate>,
}

impl RootEntry {
    fn observe(&mut self, candidate: RootCandidate) {
        let Some(first) = self.first else {
            self.first = Some(candidate);
            return;
        };
        if candidate.position < first.position {
            if candidate.origin != first.origin {
                self.ambiguity = Some(first);
            }
            self.first = Some(candidate);
        } else if candidate.origin != first.origin
            && self
                .ambiguity
                .is_none_or(|ambiguity| candidate.position < ambiguity.position)
        {
            self.ambiguity = Some(candidate);
        }
    }

    fn merge(&mut self, other: Self) {
        if let Some(first) = other.first {
            self.observe(first);
        }
        if let Some(ambiguity) = other.ambiguity {
            self.observe(ambiguity);
        }
    }
}

#[derive(Default)]
struct RootTargets {
    local: RootEntry,
    by_artifact: FxHashMap<ArtifactId, RootEntry>,
}

struct RootMembership {
    ids: FxHashSet<ArtifactId>,
    first_refusal: Option<(usize, RetainedPreparationError)>,
    by_body: FxHashMap<LiteralBody, RootEntry>,
}

// LOCAL clauses are unconditional; all links require ancestry membership.
#[derive(Default)]
struct RootIndex {
    by_body: FxHashMap<LiteralBody, RootTargets>,
    local_refusal: Option<(usize, RetainedPreparationError)>,
    refusals: FxHashMap<ArtifactId, (usize, RetainedPreparationError)>,
    memberships: RefCell<FxHashMap<ArtifactId, RootMembership>>,
}
// Event order precedes source-clause order when choosing the first refusal or ambiguity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct RowPosition {
    event: NonZeroUsize,
    clause: usize,
}

impl RowPosition {
    fn new(event: usize, clause: usize) -> Self {
        Self {
            event: NonZeroUsize::new(event + 1)
                .expect("an enumerated event position plus one is nonzero"),
            clause,
        }
    }

    fn event(self) -> usize {
        self.event.get() - 1
    }
}

#[derive(Clone, Copy)]
struct NormCandidate {
    position: RowPosition,
    origin: ClauseOrigin,
}

struct NormEntry {
    origin: ClauseOrigin,
    event: usize,
    ambiguity: Option<RowPosition>,
}

impl NormEntry {
    fn insert(&mut self, candidate: NormCandidate) {
        if self.origin != candidate.origin && self.ambiguity.is_none() {
            self.ambiguity = Some(candidate.position);
        }
    }
}

#[derive(Default)]
struct NormTargets {
    output_refusal: Option<(RowPosition, RetainedPreparationError)>,
    first_output: Option<usize>,
    raw_refusals: FxHashMap<LiteralBody, (RowPosition, RetainedPreparationError)>,
    by_body: FxHashMap<(LiteralBody, LiteralBody), NormEntry>,
}

impl NormTargets {
    fn insert(
        &mut self,
        event: usize,
        output: &PlanResult<LiteralBody>,
        source: &PlanResult<LiteralBody>,
        refusal: Option<(RowPosition, RetainedPreparationError)>,
        candidates: &[NormCandidate],
    ) {
        match output {
            Err(error) => {
                self.output_refusal
                    .get_or_insert((RowPosition::new(event, 0), *error));
            }
            Ok(output) => {
                self.first_output.get_or_insert(event);
                if let Some(refusal) = refusal {
                    self.raw_refusals.entry(output.clone()).or_insert(refusal);
                }
                if let Ok(source) = source {
                    for &candidate in candidates {
                        match self.by_body.entry((output.clone(), source.clone())) {
                            std::collections::hash_map::Entry::Vacant(entry) => {
                                entry.insert(NormEntry {
                                    origin: candidate.origin,
                                    event: candidate.position.event(),
                                    ambiguity: None,
                                });
                            }
                            std::collections::hash_map::Entry::Occupied(mut entry) => {
                                entry.get_mut().insert(candidate);
                            }
                        }
                    }
                }
            }
        }
    }
}

struct NormIndex {
    by_artifact: FxHashMap<ArtifactId, NormTargets>,
    local: NormTargets,
}

#[derive(Clone, Copy)]
enum TransientRecipeKind {
    Theory(Option<usize>),
    TrustedLearned(Option<usize>),
    Other,
}

impl TransientRecipeKind {
    fn of(recipe: &IntroductionRecipe) -> Self {
        match recipe {
            IntroductionRecipe::Theory(theory) => Self::Theory(theory.scope),
            IntroductionRecipe::TrustedLearned { scope, .. } => Self::TrustedLearned(*scope),
            _ => Self::Other,
        }
    }

    fn scope(self) -> Option<usize> {
        match self {
            Self::Theory(scope) | Self::TrustedLearned(scope) => scope,
            Self::Other => None,
        }
    }
}

struct TransientEntry {
    origin: ClauseOrigin,
    body: Vec<Lit>,
    root_unit: bool,
    kind: TransientRecipeKind,
    theory_position: Option<usize>,
    ambiguity_position: Option<usize>,
    trusted_ambiguity_position: Option<usize>,
}

impl TransientEntry {
    fn new(
        origin: ClauseOrigin,
        body: Vec<Lit>,
        root_unit: bool,
        kind: TransientRecipeKind,
    ) -> Self {
        Self {
            origin,
            body,
            root_unit,
            kind,
            theory_position: None,
            ambiguity_position: None,
            trusted_ambiguity_position: None,
        }
    }

    fn observe(
        &mut self,
        position: usize,
        origin: ClauseOrigin,
        body: &[Lit],
        root_unit: bool,
        kind: TransientRecipeKind,
    ) {
        if self.body != body || self.root_unit != root_unit || self.kind.scope() != kind.scope() {
            self.ambiguity_position.get_or_insert(position);
            return;
        }
        if matches!(kind, TransientRecipeKind::Theory(_)) && self.theory_position.is_none() {
            self.theory_position = Some(position);
        }
        if self.origin == origin {
            return;
        }
        match (self.kind, kind) {
            (TransientRecipeKind::Theory(_), TransientRecipeKind::Theory(_)) => {
                if origin.record < self.origin.record {
                    self.origin = origin;
                }
            }
            (TransientRecipeKind::TrustedLearned(_), TransientRecipeKind::Theory(_)) => {
                self.origin = origin;
                self.kind = kind;
            }
            (TransientRecipeKind::Theory(_), TransientRecipeKind::TrustedLearned(_)) => {}
            (TransientRecipeKind::TrustedLearned(_), TransientRecipeKind::TrustedLearned(_)) => {
                self.trusted_ambiguity_position.get_or_insert(position);
            }
            _ => {
                self.ambiguity_position.get_or_insert(position);
            }
        }
    }

    fn ambiguity(&self, refusal_position: Option<usize>) -> Option<usize> {
        self.ambiguity_position
            .into_iter()
            .chain(
                self.theory_position
                    .is_none_or(|position| refusal_position.is_some_and(|limit| position >= limit))
                    .then_some(self.trusted_ambiguity_position)
                    .flatten(),
            )
            .min()
    }
}

#[derive(Default)]
struct TransientTargets {
    target_refusal: Option<(usize, RetainedPreparationError)>,
    raw_refusals: FxHashMap<LiteralBody, (usize, RetainedPreparationError)>,
    by_body: FxHashMap<(LiteralBody, LiteralBody), TransientEntry>,
}

#[cfg(test)]
mod transient_entry_tests {
    use super::*;

    #[test]
    fn transient_first_theory_preserves_malformed_link_precedence() {
        let body = vec![Var(0).pos()];
        let mut entry = TransientEntry::new(
            ClauseOrigin {
                record: 10,
                ordinal: 0,
            },
            body.clone(),
            false,
            TransientRecipeKind::TrustedLearned(None),
        );
        for (position, record, kind) in [
            (0, 10, TransientRecipeKind::TrustedLearned(None)),
            (1, 12, TransientRecipeKind::TrustedLearned(None)),
            (2, 11, TransientRecipeKind::Theory(None)),
            (4, 13, TransientRecipeKind::Theory(None)),
            (5, 14, TransientRecipeKind::Other),
        ] {
            entry.observe(
                position,
                ClauseOrigin { record, ordinal: 0 },
                &body,
                false,
                kind,
            );
        }
        assert_eq!(entry.ambiguity(Some(3)), Some(5));
        assert_eq!(entry.ambiguity(Some(2)), Some(1));
    }

    #[test]
    fn transient_middle_theory_wins_over_lower_trusted_in_all_orders() {
        let candidates = [
            (10, TransientRecipeKind::TrustedLearned(None)),
            (12, TransientRecipeKind::TrustedLearned(None)),
            (11, TransientRecipeKind::Theory(None)),
        ];
        let body = vec![Var(0).pos()];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let (record, kind) = candidates[order[0]];
            let mut entry = TransientEntry::new(
                ClauseOrigin { record, ordinal: 0 },
                body.clone(),
                false,
                kind,
            );
            for (position, index) in order.into_iter().enumerate() {
                let (record, kind) = candidates[index];
                entry.observe(
                    position,
                    ClauseOrigin { record, ordinal: 0 },
                    &body,
                    false,
                    kind,
                );
            }
            assert_eq!(entry.ambiguity(None), None);
            assert_eq!(entry.origin.record, 11);
        }
    }

    #[test]
    fn transient_other_origin_cannot_supply_mixed_set_authority() {
        assert!(matches!(
            TransientRecipeKind::of(&IntroductionRecipe::Delete {
                clauses: Box::new([]),
            }),
            TransientRecipeKind::Other
        ));
        let body = vec![Var(0).pos()];
        for kinds in [
            [
                TransientRecipeKind::Theory(None),
                TransientRecipeKind::Other,
            ],
            [
                TransientRecipeKind::Other,
                TransientRecipeKind::Theory(None),
            ],
            [
                TransientRecipeKind::TrustedLearned(None),
                TransientRecipeKind::Other,
            ],
            [
                TransientRecipeKind::Other,
                TransientRecipeKind::TrustedLearned(None),
            ],
        ] {
            let mut entry = TransientEntry::new(
                ClauseOrigin {
                    record: 10,
                    ordinal: 0,
                },
                body.clone(),
                false,
                kinds[0],
            );
            entry.observe(
                0,
                ClauseOrigin {
                    record: 10,
                    ordinal: 0,
                },
                &body,
                false,
                kinds[0],
            );
            entry.observe(
                1,
                ClauseOrigin {
                    record: 11,
                    ordinal: 0,
                },
                &body,
                false,
                kinds[1],
            );
            assert_eq!(entry.ambiguity(None), Some(1));
        }
    }
}

struct TransientIndex {
    by_artifact: FxHashMap<ArtifactId, TransientTargets>,
}

#[derive(Default)]
struct ReplayIndex {
    bindings: FxHashMap<CapturedTerm, IndexedRows<(usize, Lit)>>,
    variables: FxHashMap<Var, usize>,
    equalities: FxHashMap<(CapturedTerm, CapturedTerm), IndexedRows<usize>>,
    definitions: FxHashMap<CapturedTerm, IndexedRows<usize>>,
    orbit_positions: FxHashMap<(usize, u32), usize>,
    clauses_by_artifact: FxHashMap<ArtifactId, IndexedRows<usize>>,
    body_cache: RefCell<FxHashMap<ClauseOrigin, LiteralBody>>,
    local_body_index: RefCell<Option<Rc<BodyIndex>>>,
    links_by_artifact: FxHashMap<ArtifactId, IndexedRows<usize>>,
    events_by_outcome: FxHashMap<ArtifactId, IndexedRows<usize>>,
    local_source_events: Vec<usize>,
    local_clauses: Vec<usize>,
    exact_indexes: RefCell<FxHashMap<ArtifactId, Rc<BodyIndex>>>,
    root_index: RefCell<Option<Rc<RootIndex>>>,
    norm_index: RefCell<Option<Rc<NormIndex>>>,
    transient_index: RefCell<Option<Rc<TransientIndex>>>,
    transient_lookups: Cell<usize>,
    root_lookups: Cell<usize>,
    view_activation: RefCell<Option<Vec<Lit>>>,
}

impl ReplayIndex {
    fn build(capture: &StructuralCapture, control: &CheckControl) -> PlanResult<Self> {
        #[cfg(test)]
        let started = std::time::Instant::now();
        let mut index = Self::default();
        for (record, recipe) in capture.introductions().iter().enumerate() {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            match recipe {
                IntroductionRecipe::Atom { variable, term } => {
                    index.variables.insert(*variable, record);
                    index
                        .bindings
                        .entry(*term)
                        .or_default()
                        .push((record, variable.pos()));
                }
                IntroductionRecipe::Alias { term, literal }
                | IntroductionRecipe::DefaultEncoding { term, literal, .. } => {
                    index
                        .bindings
                        .entry(*term)
                        .or_default()
                        .push((record, *literal));
                }
                IntroductionRecipe::EqualityAtom { left, right, .. }
                | IntroductionRecipe::EqualityAlias { left, right, .. }
                | IntroductionRecipe::ReflexiveEquality { left, right, .. } => {
                    index
                        .equalities
                        .entry((*left, *right))
                        .or_default()
                        .push(record);
                    index
                        .equalities
                        .entry((*right, *left))
                        .or_default()
                        .push(record);
                }
                IntroductionRecipe::Orbit(orbit) => {
                    index
                        .orbit_positions
                        .insert((orbit.block, orbit.position), record);
                }
                _ => {}
            }
            if let IntroductionRecipe::Definition { term, .. }
            | IntroductionRecipe::DefaultEncoding { term, .. } = recipe
            {
                index.definitions.entry(*term).or_default().push(record);
            }
        }
        for (position, clause) in capture.clauses().iter().enumerate() {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            index
                .clauses_by_artifact
                .entry(clause.artifact)
                .or_default()
                .push(position);
            if clause.artifact.is_local() || Some(clause.artifact) == capture.local_context() {
                index.local_clauses.push(position);
            }
        }
        for (position, link) in capture.links().iter().enumerate() {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            index
                .links_by_artifact
                .entry(link.artifact)
                .or_default()
                .push(position);
        }
        for (position, event) in capture.normalizations().iter().enumerate() {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            if let RootNormalizationOutcome::Simplified(artifact) = event.outcome {
                index
                    .events_by_outcome
                    .entry(artifact)
                    .or_default()
                    .push(position);
            }
            if event.source_artifact.is_local()
                || Some(event.source_artifact) == capture.local_context()
            {
                index.local_source_events.push(position);
            }
        }
        index
            .body_cache
            .get_mut()
            .reserve(capture.clauses().len() + capture.links().len());
        index
            .exact_indexes
            .get_mut()
            .reserve(index.clauses_by_artifact.len() + index.events_by_outcome.len());
        #[cfg(test)]
        build_meter::record_index_time(started.elapsed().as_nanos());
        Ok(index)
    }

    fn provider(&self, term: CapturedTerm, before: usize) -> Option<(usize, Lit)> {
        let bindings = self.bindings.get(&term)?;
        let end = bindings.partition_point(|&(index, _)| index < before);
        bindings.get(end.checked_sub(1)?).copied()
    }
}

// A completed traversal remains valid while its selected providers and definitions stay fixed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SemanticInterval {
    lower: usize,
    upper: usize,
}

impl SemanticInterval {
    fn contains(self, before: usize) -> bool {
        self.lower <= before && before < self.upper
    }

    fn intersect(&mut self, other: Self) {
        self.lower = self.lower.max(other.lower);
        self.upper = self.upper.min(other.upper);
    }
}

pub(super) struct NeededRecords<'a> {
    capture: &'a StructuralCapture,
    index: ReplayIndex,
    view: RefCell<Option<&'a SelectorProjection>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    needed: Vec<bool>,
    pending: Vec<usize>,
    semantic_intervals: FxHashMap<CapturedTerm, SemanticInterval>,
    capture_assertion_ids: FxHashSet<AssertionId>,
    snapshot_assertion_terms: FxHashMap<AssertionId, Term>,
}

impl ReplayPlan {
    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn build<C: AttachmentSink>(
        capture: &CaptureCarrier,
        census: &CheckedOccurrenceSnapshot<'_, C>,
    ) -> PlanResult<Self> {
        let (snapshot, control, registry, view) = census.planning_context();
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        capture.validate(view.transaction()).map_err(rejected)?;
        Self::from_survivors(
            capture.graph(),
            snapshot,
            control,
            view,
            census
                .planning_records()
                .map(|(source, emission, administrative)| (source, &**emission, administrative)),
            |artifact| registry.contains(artifact),
        )
    }

    pub(in crate::engine) fn from_survivors<'a>(
        graph: &StructuralCapture,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        view: &SelectorProjection,
        survivors: impl IntoIterator<Item = (CheckedOccurrenceSource, &'a InspectedRawEmission, bool)>,
        readable: impl Fn(ArtifactId) -> bool,
    ) -> PlanResult<Self> {
        #[cfg(test)]
        let index_before = build_meter::index_time().1;
        let mut closure = NeededRecords::new(graph, snapshot, control)?;
        #[cfg(test)]
        build_meter::record_plan_index_time(build_meter::index_time().1 - index_before);
        let survivors = survivors.into_iter();
        let capacity = survivors.size_hint().0;
        let mut occurrences = Vec::with_capacity(capacity);
        let mut discoveries = Vec::with_capacity(capacity);
        let mut named_artifacts = Vec::new();
        for (source, emission, administrative) in survivors {
            closure.poll()?;
            if administrative {
                occurrences.push(None);
                discoveries.push(ClauseDiscovery::Administrative);
                continue;
            }
            let (origin, discovery, artifacts) = closure
                .resolve(source, emission, view)?
                .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
            closure.need(origin.record, graph.introductions().len())?;
            occurrences.push(Some(origin));
            discoveries.push(discovery);
            named_artifacts.extend(artifacts);
        }
        // Retirement can revisit duplicate originals and originals that emitted no clauses.
        for (index, recipe) in graph.introductions().iter().enumerate() {
            closure.poll()?;
            match recipe {
                IntroductionRecipe::OriginalRoot { occurrence, .. }
                    if closure.current_occurrence(*occurrence) =>
                {
                    closure.need(index, graph.introductions().len())?;
                }
                IntroductionRecipe::Root {
                    occurrence,
                    clauses,
                    ..
                } if clauses.is_empty() && closure.current_occurrence(*occurrence) => {
                    closure.need(index, graph.introductions().len())?;
                }
                _ => {}
            }
        }
        while let Some(index) = closure.pending.pop() {
            closure.poll()?;
            closure.dependencies(index)?;
        }
        for clause in graph.clauses() {
            closure.poll()?;
            if closure.needed.get(clause.record) == Some(&true) {
                named_artifacts.push(clause.artifact);
            }
        }
        for link in graph.links() {
            closure.poll()?;
            if closure.needed.get(link.record) == Some(&true) {
                named_artifacts.push(link.artifact);
            }
        }
        let named: FxHashSet<_> = named_artifacts.iter().copied().collect();
        for event in graph.normalizations() {
            closure.poll()?;
            if named.contains(&event.source_artifact) {
                named_artifacts.extend(event.reasons.iter().map(|&(_, artifact)| artifact));
                if let RootNormalizationOutcome::Simplified(artifact) = event.outcome {
                    named_artifacts.push(artifact);
                }
            }
        }
        for artifact in named_artifacts {
            closure.poll()?;
            if !readable(artifact) {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            }
        }
        Ok(Self {
            records: closure
                .needed
                .iter()
                .enumerate()
                .filter_map(|(index, needed)| needed.then_some(index))
                .collect(),
            occurrences,
            discoveries,
        })
    }
    #[cfg(test)]
    pub(in crate::engine) fn corrupt_selection_for_test(&mut self) {
        self.discoveries.push(ClauseDiscovery::Administrative);
    }
}

impl<'a> NeededRecords<'a> {
    pub(super) fn new(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
    ) -> PlanResult<Self> {
        let capture_assertion_ids = capture
            .capture_binding()
            .map(|binding| binding.assertion_ids().collect())
            .unwrap_or_default();
        let snapshot_assertion_terms = snapshot
            .assertions()
            .iter()
            .map(|assertion| (assertion.id, assertion.term))
            .collect();
        Ok(Self {
            capture,
            index: ReplayIndex::build(capture, control)?,
            view: RefCell::new(None),
            snapshot,
            control,
            needed: vec![false; capture.introductions().len()],
            pending: Vec::new(),
            semantic_intervals: FxHashMap::default(),
            capture_assertion_ids,
            snapshot_assertion_terms,
        })
    }

    #[cfg(test)]
    pub(super) fn resolve_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        source: CheckedOccurrenceSource,
        emission: &CheckedRawEmission,
        view: &'a CheckedSelectorView,
    ) -> PlanResult<Option<ResolvedClause>> {
        Self::new(capture, snapshot, control)?.resolve(source, emission, view)
    }

    #[cfg(test)]
    pub(super) fn resolve_inspected_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        source: CheckedOccurrenceSource,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        Self::new(capture, snapshot, control)?.resolve(source, emission, view)
    }

    #[cfg(test)]
    pub(super) fn resolve_poisoned_view_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        source: CheckedOccurrenceSource,
        emission: &CheckedRawEmission,
        view: &'a CheckedSelectorView,
    ) -> PlanResult<Option<ResolvedClause>> {
        let closure = Self::new(capture, snapshot, control)?;
        closure.poison_view_for_test();
        closure.resolve(source, emission, view)
    }

    #[cfg(test)]
    pub(super) fn close_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        seeds: &[usize],
    ) -> PlanResult<Vec<usize>> {
        let mut closure = Self::new(capture, snapshot, control)?;
        for &index in seeds {
            closure.need(index, capture.introductions().len())?;
        }
        while let Some(index) = closure.pending.pop() {
            closure.dependencies(index)?;
        }
        Ok(closure
            .needed
            .iter()
            .enumerate()
            .filter_map(|(index, needed)| needed.then_some(index))
            .collect())
    }

    fn poll(&self) -> PlanResult<()> {
        self.control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
    }

    fn need(&mut self, index: usize, before: usize) -> PlanResult<()> {
        self.poll()?;
        let needed = self
            .needed
            .get_mut(index)
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        if index >= before {
            return Err(rejected(ReplayIncompatibility::CyclicRecipe));
        }
        if !*needed {
            *needed = true;
            self.pending.push(index);
        }
        Ok(())
    }

    fn input(&self, occurrence: InputOccurrence) -> PlanResult<CapturedTerm> {
        let term = match occurrence {
            InputOccurrence::Assertion(id) => self.snapshot_assertion_terms.get(&id).copied(),
            InputOccurrence::Assumption(ordinal) => self
                .snapshot
                .assumptions()
                .get(ordinal as usize)
                .map(|assumption| assumption.term),
        }
        .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        self.snapshot
            .ir_id(term)
            .map(CapturedTerm::Original)
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))
    }

    fn current_occurrence(&self, occurrence: InputOccurrence) -> bool {
        match occurrence {
            InputOccurrence::Assertion(id) => {
                self.capture_assertion_ids.contains(&id) && self.snapshot.contains_assertion(id)
            }
            InputOccurrence::Assumption(ordinal) => {
                let Some(binding) = self.capture.capture_binding() else {
                    return false;
                };
                binding
                    .assumptions()
                    .get(ordinal as usize)
                    .is_some_and(|previous| {
                        self.input(occurrence).ok()
                            == self
                                .snapshot
                                .ir_id(previous.term)
                                .map(CapturedTerm::Original)
                    })
            }
        }
    }

    fn data(
        &self,
        term: CapturedTerm,
    ) -> PlanResult<(Operator, crate::term::Sort, Vec<CapturedTerm>)> {
        match term {
            CapturedTerm::Original(id) => {
                let term = self
                    .snapshot
                    .ir_term(id)
                    .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
                let data = self
                    .snapshot
                    .term(term)
                    .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
                let arguments = data
                    .arguments
                    .iter()
                    .map(|&term| {
                        self.snapshot
                            .ir_id(term)
                            .map(CapturedTerm::Original)
                            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))
                    })
                    .collect::<PlanResult<_>>()?;
                Ok((data.operator, data.sort, arguments))
            }
            CapturedTerm::Derived(index) => match self.capture.introductions().get(index) {
                Some(IntroductionRecipe::Term {
                    operator,
                    sort,
                    arguments,
                }) => Ok((*operator, *sort, arguments.to_vec())),
                None => Err(rejected(ReplayIncompatibility::MissingRecipe)),
                _ => Err(rejected(ReplayIncompatibility::InvalidRecipe)),
            },
        }
    }

    fn term(&mut self, term: CapturedTerm, before: usize) -> PlanResult<()> {
        match term {
            CapturedTerm::Original(id) => {
                if self.snapshot.ir_term(id).is_none() {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                Ok(())
            }
            CapturedTerm::Derived(index) => {
                if !matches!(
                    self.capture.introductions().get(index),
                    Some(IntroductionRecipe::Term { .. })
                ) {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                self.need(index, before)
            }
        }
    }

    fn provider(&self, term: CapturedTerm, before: usize) -> Option<(usize, Lit)> {
        let bindings = self.index.bindings.get(&term)?;
        let end = bindings.partition_point(|&(index, _)| index < before);
        bindings.get(end.checked_sub(1)?).copied()
    }

    fn variable(&mut self, variable: Var, before: usize) -> PlanResult<()> {
        let index = self
            .index
            .variables
            .get(&variable)
            .copied()
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        self.need(index, before)
    }

    fn binding(&mut self, term: CapturedTerm, before: usize) -> PlanResult<Lit> {
        self.term(term, before)?;
        let (index, literal) = self
            .provider(term, before)
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        self.need(index, before)?;
        // Both definition directions may be read after the literal was introduced.
        if let Some(definitions) = self.index.definitions.get(&term) {
            let definitions =
                definitions[..definitions.partition_point(|&index| index < before)].to_vec();
            #[cfg(test)]
            build_meter::record_definition_visits(definitions.len());
            for index in definitions {
                self.need(index, before)?;
            }
        }
        Ok(literal)
    }

    fn equality(
        &mut self,
        left: CapturedTerm,
        right: CapturedTerm,
        before: usize,
    ) -> PlanResult<()> {
        self.term(left, before)?;
        self.term(right, before)?;
        let providers = self
            .index
            .equalities
            .get(&(left, right))
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        let index = providers
            .first()
            .copied()
            .filter(|&index| index < before)
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        self.need(index, before)
    }

    fn scope(&mut self, index: usize, before: usize) -> PlanResult<()> {
        if !matches!(
            self.capture.introductions().get(index),
            Some(IntroductionRecipe::Scope { .. })
        ) {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
        self.need(index, before)
    }

    fn literal(&mut self, literal: &CapturedLiteral, before: usize) -> PlanResult<()> {
        match literal.atom {
            CapturedAtom::Term(term) => {
                self.binding(term, before)?;
            }
            CapturedAtom::SatVariable(variable) => self.variable(variable, before)?,
        }
        Ok(())
    }

    fn node(&mut self, node: CapturedUfNode, before: usize) -> PlanResult<()> {
        match node {
            CapturedUfNode::Term(term) => self.semantic_terms(term, before),
            CapturedUfNode::Bool(_) => Ok(()),
            CapturedUfNode::Equality(terms) => {
                for term in terms {
                    if let CapturedUfTerm::Term(term) = term {
                        self.semantic_terms(term, before)?;
                    }
                }
                Ok(())
            }
        }
    }

    fn semantic_terms(&mut self, root: CapturedTerm, before: usize) -> PlanResult<()> {
        #[cfg(test)]
        let previous = self.previous_snapshot();
        let result = self.semantic_terms_cached(root, before);
        if result.is_err() {
            self.semantic_intervals.clear();
        }
        #[cfg(test)]
        if reference_walk_allowed(!matches!(result, Err(RetainedPreparationError::Aborted(_)))) {
            // Reference polling must not advance the caller's clock or cancellation state.
            let reference_control = CheckControl::new(&crate::query::CheckLimits::default());
            let mut reference = NeededRecords {
                capture: self.capture,
                index: std::mem::take(&mut self.index),
                view: RefCell::new(None),
                snapshot: self.snapshot,
                control: &reference_control,
                needed: previous.0,
                pending: previous.1,
                semantic_intervals: FxHashMap::default(),
                capture_assertion_ids: FxHashSet::default(),
                snapshot_assertion_terms: FxHashMap::default(),
            };
            let full = reference.semantic_terms_full(root, before);
            let equal = result == full
                && self.needed == reference.needed
                && self.pending == reference.pending;
            self.index = reference.index;
            semantic_observations::record(equal);
            assert!(
                equal,
                "semantic traversal disagrees with full recomputation"
            );
        }
        result
    }

    fn semantic_terms_cached(&mut self, root: CapturedTerm, before: usize) -> PlanResult<()> {
        if self
            .semantic_intervals
            .get(&root)
            .is_some_and(|interval| interval.contains(before))
        {
            self.poll()?;
            #[cfg(test)]
            semantic_observations::hit();
            return Ok(());
        }
        #[cfg(test)]
        semantic_observations::traversal();
        let mut pending = vec![root];
        let mut seen = FxHashSet::default();
        let mut visited = Vec::new();
        let mut interval = SemanticInterval {
            lower: 0,
            upper: usize::MAX,
        };
        while let Some(term) = pending.pop() {
            self.poll()?;
            if !seen.insert(term) {
                continue;
            }
            if let Some(&cached) = self.semantic_intervals.get(&term) {
                if cached.contains(before) {
                    interval.intersect(cached);
                    #[cfg(test)]
                    semantic_observations::hit();
                    continue;
                }
            }
            self.term(term, before)?;
            if let CapturedTerm::Derived(index) = term {
                interval.lower = interval.lower.max(index + 1);
            }
            let (_, sort, arguments) = self.data(term)?;
            if sort == self.snapshot.bool_sort() {
                if let Some(bindings) = self.index.bindings.get(&term) {
                    let end = bindings.partition_point(|&(index, _)| index < before);
                    if let Some(&(next, _)) = bindings.get(end) {
                        interval.upper = interval.upper.min(next + 1);
                    }
                    if let Some(&(provider, _)) = end.checked_sub(1).and_then(|i| bindings.get(i)) {
                        interval.lower = interval.lower.max(provider + 1);
                        if let Some(definitions) = self.index.definitions.get(&term) {
                            let end = definitions.partition_point(|&index| index < before);
                            if let Some(&next) = definitions.get(end) {
                                interval.upper = interval.upper.min(next + 1);
                            }
                            if let Some(&last) = end.checked_sub(1).and_then(|i| definitions.get(i))
                            {
                                interval.lower = interval.lower.max(last + 1);
                            }
                        }
                        self.binding(term, before)?;
                    }
                }
            }
            #[cfg(test)]
            semantic_observations::visit();
            visited.push(term);
            pending.extend(arguments);
        }
        // Whole-call bounds also cover shared descendants and active ancestors skipped by seen.
        for term in visited {
            self.semantic_intervals.insert(term, interval);
        }
        Ok(())
    }

    #[cfg(test)]
    fn semantic_terms_full(&mut self, root: CapturedTerm, before: usize) -> PlanResult<()> {
        let mut pending = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(term) = pending.pop() {
            self.poll()?;
            if !seen.insert(term) {
                continue;
            }
            self.term(term, before)?;
            let (_, sort, arguments) = self.data(term)?;
            if sort == self.snapshot.bool_sort() && self.provider(term, before).is_some() {
                self.binding(term, before)?;
            }
            pending.extend(arguments);
        }
        Ok(())
    }

    fn junction(&mut self, root: CapturedTerm, before: usize) -> PlanResult<()> {
        let (operator, _, arguments) = self.data(root)?;
        let mut pending = arguments;
        while let Some(term) = pending.pop() {
            self.poll()?;
            let (child_operator, _, arguments) = self.data(term)?;
            if self.provider(term, before).is_none() && child_operator == operator {
                pending.extend(arguments);
            } else {
                self.binding(term, before)?;
            }
        }
        Ok(())
    }

    fn truth(&mut self, before: usize) -> PlanResult<()> {
        let term = self
            .capture
            .introductions()
            .iter()
            .take(before)
            .find_map(|recipe| {
                let IntroductionRecipe::Atom { term, .. } = recipe else {
                    return None;
                };
                self.data(*term)
                    .ok()
                    .filter(|(operator, _, _)| *operator == Operator::BoolConst(true))
                    .map(|_| *term)
            })
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        if !self
            .index
            .definitions
            .get(&term)
            .is_some_and(|records| records.iter().any(|&record| record < before))
        {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
        self.binding(term, before)?;
        Ok(())
    }

    fn encoding_operands(&mut self, term: CapturedTerm, before: usize) -> PlanResult<()> {
        let (operator, _, arguments) = self.data(term)?;
        if matches!(operator, Operator::And | Operator::Or) {
            return self.junction(term, before);
        }
        if matches!(operator, Operator::Equal | Operator::Distinct)
            && arguments.first().is_some_and(|&term| {
                self.data(term)
                    .is_ok_and(|(_, sort, _)| sort != self.snapshot.bool_sort())
            })
        {
            for (index, &left) in arguments.iter().enumerate() {
                for (right_index, &right) in arguments.iter().enumerate().skip(index + 1) {
                    if operator == Operator::Distinct || right_index == index + 1 {
                        self.equality(left, right, before)?;
                    }
                }
            }
        } else {
            for child in arguments {
                if self.data(child)?.1 == self.snapshot.bool_sort() {
                    self.binding(child, before)?;
                } else {
                    self.semantic_terms(child, before)?;
                }
            }
        }
        Ok(())
    }

    fn root(
        &mut self,
        occurrence: InputOccurrence,
        lowered: bool,
        before: usize,
    ) -> PlanResult<()> {
        if !self.current_occurrence(occurrence) {
            return Err(rejected(ReplayIncompatibility::MissingRecipe));
        }
        let root = self.input(occurrence)?;
        if !lowered {
            self.binding(root, before)?;
            return Ok(());
        }
        let mut pending = vec![(root, true)];
        while let Some((term, positive)) = pending.pop() {
            self.poll()?;
            self.term(term, before)?;
            let (operator, _, arguments) = self.data(term)?;
            match operator {
                Operator::Not => pending.push((arguments[0], !positive)),
                Operator::And if positive => {
                    pending.extend(arguments.into_iter().map(|term| (term, true)))
                }
                Operator::Or if !positive => {
                    pending.extend(arguments.into_iter().map(|term| (term, false)))
                }
                Operator::Implies if !positive => {
                    let (&last, initial) = arguments
                        .split_last()
                        .ok_or_else(|| rejected(ReplayIncompatibility::InvalidRecipe))?;
                    pending.extend(initial.iter().map(|&term| (term, true)));
                    pending.push((last, false));
                }
                Operator::BoolConst(_) => {}
                Operator::And | Operator::Or => self.junction(term, before)?,
                Operator::Implies => {
                    for term in arguments {
                        self.binding(term, before)?;
                    }
                }
                Operator::Equal | Operator::Distinct
                    if self.data(arguments[0])?.1 != self.snapshot.bool_sort() =>
                {
                    for (index, &left) in arguments.iter().enumerate() {
                        for (right_index, &right) in arguments.iter().enumerate().skip(index + 1) {
                            if operator == Operator::Distinct || right_index == index + 1 {
                                self.equality(left, right, before)?;
                            }
                        }
                    }
                }
                _ => {
                    self.binding(term, before)?;
                }
            }
        }
        Ok(())
    }

    fn dependencies(&mut self, index: usize) -> PlanResult<()> {
        let recipe = &self.capture.introductions()[index];
        if let Some(metadata) = self.capture.metadata().get(&index) {
            metadata
                .validate_for(self.snapshot)
                .map_err(|_| rejected(ReplayIncompatibility::MissingRecipe))?;
        }
        match recipe {
            IntroductionRecipe::Root {
                occurrence,
                clauses,
                lowered,
            } => {
                self.root(*occurrence, *lowered, index)?;
                for clause in clauses {
                    for literal in clause {
                        self.variable(literal.var(), index)?;
                    }
                }
            }
            IntroductionRecipe::OriginalRoot { occurrence, term } => {
                if !self.current_occurrence(*occurrence) || self.input(*occurrence)? != *term {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                self.term(*term, index)?;
            }
            IntroductionRecipe::Rewrite {
                from,
                to,
                premises,
                scope,
                ..
            } => {
                self.term(*from, index)?;
                self.term(*to, index)?;
                self.scope(*scope, index)?;
                for &premise in premises {
                    self.need(premise, index)?;
                }
            }
            IntroductionRecipe::Conjunct { premise, term, .. } => {
                self.need(*premise, index)?;
                self.term(*term, index)?;
            }
            IntroductionRecipe::TermIte {
                term,
                clauses,
                scope,
            } => {
                self.semantic_terms(*term, index)?;
                let (_, _, arguments) = self.data(*term)?;
                self.binding(arguments[0], index)?;
                self.equality(*term, arguments[1], index)?;
                self.equality(*term, arguments[2], index)?;
                self.scope(*scope, index)?;
                for clause in clauses {
                    for literal in clause {
                        self.variable(literal.var(), index)?;
                    }
                }
            }
            IntroductionRecipe::Proxy {
                variable,
                term,
                source,
                clauses,
                scope,
            } => {
                self.semantic_terms(*term, index)?;
                self.binding(*term, index)?;
                self.variable(*variable, index)?;
                self.variable(source.var(), index)?;
                self.scope(*scope, index)?;
                for clause in clauses {
                    for literal in clause {
                        self.variable(literal.var(), index)?;
                    }
                }
            }
            IntroductionRecipe::ImpliedEquality {
                source,
                clause,
                scope,
            } => {
                let original = self.input(*source)?;
                self.semantic_terms(original, index)?;
                self.scope(*scope, index)?;
                for literal in clause {
                    self.variable(literal.var(), index)?;
                }
            }
            IntroductionRecipe::Orbit(orbit) => {
                self.need(orbit.range_premise, index)?;
                for &term in orbit
                    .members
                    .iter()
                    .chain(orbit.transposition.iter())
                    .chain(orbit.cycle.iter())
                    .chain([orbit.candidate, orbit.fresh].iter())
                {
                    self.semantic_terms(term, index)?;
                }
                for literal in &orbit.clause {
                    self.literal(literal, index)?;
                }
                for position in 0..orbit.position {
                    let previous = self
                        .index
                        .orbit_positions
                        .get(&(orbit.block, position))
                        .copied()
                        .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
                    self.need(previous, index)?;
                }
            }
            IntroductionRecipe::Theory(theory) => {
                if let Some(scope) = theory.scope {
                    self.scope(scope, index)?;
                }
                for literal in &theory.clause {
                    self.literal(literal, index)?;
                }
                for &node in &theory.literals {
                    self.node(node, index)?;
                }
                for step in &theory.steps {
                    match step {
                        CapturedUfStep::Congruence { left, right, .. } => {
                            self.node(*left, index)?;
                            self.node(*right, index)?;
                        }
                        CapturedUfStep::EqualityTrue { node }
                        | CapturedUfStep::EqualityFalse { node }
                        | CapturedUfStep::EqualityArguments { node } => self.node(*node, index)?,
                    }
                }
            }
            IntroductionRecipe::TrustedLearned { clause, scope } => {
                if let Some(scope) = scope {
                    self.scope(*scope, index)?;
                }
                for literal in clause {
                    self.literal(literal, index)?;
                }
            }
            IntroductionRecipe::Delete { clauses, .. } => {
                for &(record, _) in clauses {
                    self.need(record, index)?;
                }
            }
            IntroductionRecipe::Final { premise, .. } => self.need(*premise, index)?,
            IntroductionRecipe::Scope {
                support,
                assumptions,
            } => {
                if support
                    .iter()
                    .any(|&id| !self.snapshot.contains_assertion(id))
                {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                for assumption in assumptions {
                    self.term(assumption.term, index)?;
                    self.term(assumption.atom, index)?;
                    let current = self
                        .snapshot
                        .assumptions()
                        .get(assumption.ordinal as usize)
                        .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
                    if self
                        .snapshot
                        .ir_id(current.term)
                        .map(CapturedTerm::Original)
                        != Some(assumption.term)
                        || self
                            .snapshot
                            .ir_id(current.atom)
                            .map(CapturedTerm::Original)
                            != Some(assumption.atom)
                        || current.negated != assumption.negated
                    {
                        return Err(rejected(ReplayIncompatibility::MissingRecipe));
                    }
                }
            }
            IntroductionRecipe::Definition {
                term,
                auxiliaries,
                clauses,
                scope,
                ..
            }
            | IntroductionRecipe::DefaultEncoding {
                term,
                auxiliaries,
                clauses,
                scope,
                ..
            } => {
                let variable = if let IntroductionRecipe::DefaultEncoding { literal, .. } = recipe {
                    literal.var()
                } else if let IntroductionRecipe::Definition { variable, .. } = recipe {
                    *variable
                } else {
                    unreachable!()
                };
                self.term(*term, index)?;
                self.variable(variable, index)?;
                if matches!(recipe, IntroductionRecipe::DefaultEncoding { .. }) {
                    self.truth(index)?;
                }
                self.encoding_operands(*term, index)?;
                self.scope(*scope, index)?;
                for &(variable, term) in auxiliaries {
                    self.semantic_terms(term, index)?;
                    self.encoding_operands(term, index)?;
                    self.variable(variable, index)?;
                }
                for clause in clauses {
                    for literal in clause {
                        self.variable(literal.var(), index)?;
                    }
                }
            }
            IntroductionRecipe::Term { arguments, .. } => {
                for &term in arguments {
                    self.term(term, index)?;
                }
            }
            IntroductionRecipe::Atom { term, .. } => self.semantic_terms(*term, index)?,
            IntroductionRecipe::EqualityAtom {
                variable,
                left,
                right,
            } => {
                self.variable(*variable, index)?;
                self.semantic_terms(*left, index)?;
                self.semantic_terms(*right, index)?;
            }
            IntroductionRecipe::Alias { term, literal } => {
                self.term(*term, index)?;
                self.variable(literal.var(), index)?;
                self.encoding_operands(*term, index)?;
                self.semantic_terms(*term, index)?;
            }
            IntroductionRecipe::EqualityAlias {
                left,
                right,
                literal,
            }
            | IntroductionRecipe::ReflexiveEquality {
                left,
                right,
                literal,
            } => {
                self.semantic_terms(*left, index)?;
                self.semantic_terms(*right, index)?;
                self.variable(literal.var(), index)?;
                if matches!(recipe, IntroductionRecipe::ReflexiveEquality { .. }) {
                    self.truth(index)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn body(&self, origin: ClauseOrigin) -> PlanResult<Vec<Lit>> {
        self.cached_body(origin)
            .map(|body| body.as_slice().to_vec())
    }

    fn cached_body(&self, origin: ClauseOrigin) -> PlanResult<LiteralBody> {
        if let Some(body) = self.index.body_cache.borrow().get(&origin) {
            return Ok(body.clone());
        }
        #[cfg(test)]
        build_meter::record_body_miss();
        let body = clause_body(self.capture, &self.index, origin)?;
        self.index
            .body_cache
            .borrow_mut()
            .insert(origin, body.clone());
        Ok(body)
    }

    fn build_local_index(&self, view: &'a SelectorProjection) -> PlanResult<BodyIndex> {
        #[cfg(test)]
        build_meter::record_build();
        let mut by_body = BodyEntries::default();
        let mut first_refusal: Option<(usize, RetainedPreparationError)> = None;
        for &position in &self.index.local_clauses {
            self.poll()?;
            #[cfg(test)]
            build_meter::record_element();
            let clause = &self.capture.clauses()[position];
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            match self.cached_body(origin) {
                Ok(body) => match project_body(body.as_slice(), view) {
                    Ok(projection) => {
                        by_body.insert(
                            projection,
                            position,
                            origin,
                            self.capture,
                            self.index.local_clauses.len(),
                        );
                    }
                    Err(error) => {
                        if first_refusal.is_none() {
                            first_refusal = Some((position, error));
                        }
                    }
                },
                Err(error) => {
                    if first_refusal.is_none() {
                        first_refusal = Some((position, error));
                    }
                }
            }
        }
        Ok((by_body, first_refusal))
    }

    fn local_tier_lookup(
        &self,
        found: &mut Option<ResolvedClause>,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        local_index: &BodyIndex,
    ) -> PlanResult<()> {
        let (by_body, first_refusal) = local_index;
        if by_body.is_empty() && first_refusal.is_none() {
            return Ok(());
        }
        // The emission is the occurrence's own inspected body, so its
        // projection under the plan's view cannot fail: its body carries no
        // positive selector literal. The checked precondition keeps the
        // first-refusal check reachable (a failing projection would have
        // masked the row's refusal, which the old scan returned first).
        let projection = match project_body(emission.semantic(), view) {
            Ok(projection) => projection,
            Err(error) => {
                debug_assert!(
                    false,
                    "the emission's semantic body must project without failing"
                );
                return Err(error);
            }
        };
        let entry = by_body.get(&projection);
        let ambiguity_position = entry.and_then(|entry| entry.ambiguity_position());
        if let Some((refuse_position, error)) = first_refusal {
            if ambiguity_position.is_none_or(|ambiguity| *refuse_position < ambiguity) {
                return Err(*error);
            }
        }
        if ambiguity_position.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        if let Some(entry) = entry {
            let clause = &self.capture.clauses()[entry.first_position];
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            unique_candidate(
                found,
                (origin, ClauseDiscovery::Local, vec![clause.artifact]),
            )?;
        }
        Ok(())
    }

    fn build_exact_index(
        &self,
        artifact: ArtifactId,
        view: &'a SelectorProjection,
    ) -> PlanResult<BodyIndex> {
        #[cfg(test)]
        build_meter::record_build();
        let mut by_body = BodyEntries::default();
        let mut first_refusal: Option<(usize, RetainedPreparationError)> = None;
        if let Some(positions) = self.index.clauses_by_artifact.get(&artifact) {
            for &position in positions {
                self.poll()?;
                #[cfg(test)]
                build_meter::record_element();
                let clause = &self.capture.clauses()[position];
                let origin = ClauseOrigin {
                    record: clause.record,
                    ordinal: clause.ordinal,
                };
                match self.cached_body(origin) {
                    Ok(body) => match project_body(body.as_slice(), view) {
                        Ok(projection) => {
                            by_body.insert(
                                projection,
                                position,
                                origin,
                                self.capture,
                                positions.len(),
                            );
                        }
                        Err(error) => {
                            if first_refusal.is_none() {
                                first_refusal = Some((position, error));
                            }
                        }
                    },
                    Err(error) => {
                        if first_refusal.is_none() {
                            first_refusal = Some((position, error));
                        }
                    }
                }
            }
        }
        Ok((by_body, first_refusal))
    }

    /// The exact-tier body index for one artifact, built once per artifact
    /// and shared by reference for the plan's lifetime. The selector
    /// projection is fixed for the whole closure (a single view is threaded
    /// through every `resolve` call), so the index is keyed by artifact
    /// alone; a body refusal recorded during the build travels with it, but
    /// an interrupted build never reaches the cache.
    fn exact_index_for(
        &self,
        artifact: ArtifactId,
        view: &'a SelectorProjection,
    ) -> PlanResult<Rc<BodyIndex>> {
        self.check_view(view)?;
        if let Some(existing) = self.index.exact_indexes.borrow().get(&artifact) {
            return Ok(Rc::clone(existing));
        }
        let built = self.build_exact_index(artifact, view)?;
        let index = Rc::new(built);
        self.index
            .exact_indexes
            .borrow_mut()
            .insert(artifact, Rc::clone(&index));
        Ok(index)
    }

    /// The local-tier body index, built once and shared by reference for the
    /// plan's lifetime, so a local occurrence never pays to copy it.
    fn local_index_for(&self, view: &'a SelectorProjection) -> PlanResult<Rc<BodyIndex>> {
        self.check_view(view)?;
        if let Some(existing) = self.index.local_body_index.borrow().as_ref() {
            return Ok(Rc::clone(existing));
        }
        let built = self.build_local_index(view)?;
        let index = Rc::new(built);
        self.index
            .local_body_index
            .borrow_mut()
            .replace(Rc::clone(&index));
        Ok(index)
    }

    fn exact_tier_lookup(
        &self,
        found: &mut Option<ResolvedClause>,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        exact_index: &BodyIndex,
    ) -> PlanResult<()> {
        let (by_body, first_refusal) = exact_index;
        if by_body.is_empty() && first_refusal.is_none() {
            return Ok(());
        }
        // The emission is the occurrence's own inspected body, so its
        // projection under the plan's view cannot fail: its body carries no
        // positive selector literal. The checked precondition keeps the
        // first-refusal check reachable (a failing projection would have
        // masked the row's refusal, which the old scan returned first).
        let projection = match project_body(emission.semantic(), view) {
            Ok(projection) => projection,
            Err(error) => {
                debug_assert!(
                    false,
                    "the emission's semantic body must project without failing"
                );
                return Err(error);
            }
        };
        let entry = by_body.get(&projection);
        let ambiguity_position = entry.and_then(|entry| entry.ambiguity_position());
        if let Some((refuse_position, error)) = first_refusal {
            if ambiguity_position.is_none_or(|ambiguity| *refuse_position < ambiguity) {
                return Err(*error);
            }
        }
        if ambiguity_position.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        if let Some(entry) = entry {
            let clause = &self.capture.clauses()[entry.first_position];
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            unique_candidate(
                found,
                (origin, ClauseDiscovery::Exact, vec![clause.artifact]),
            )?;
        }
        Ok(())
    }

    /// Records the selector view a plan's body indexes were built with and
    /// refuses a later build under a different view, so the artifact-keyed
    /// caches never answer one view's projection with another's.
    fn check_view(&self, view: &'a SelectorProjection) -> PlanResult<()> {
        if self
            .view
            .borrow()
            .is_some_and(|existing| std::ptr::eq(existing, view))
        {
            return Ok(());
        }
        #[cfg(test)]
        build_meter::record_view_elements(view.activation().len());
        let activation = view.activation().to_vec();
        let mut stored = self.index.view_activation.borrow_mut();
        if let Some(existing) = stored.as_ref() {
            if *existing != activation {
                return Err(rejected(ReplayIncompatibility::InvalidRecipe));
            }
        } else {
            *stored = Some(activation);
        }
        self.view.replace(Some(view));
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn poison_view_for_test(&self) {
        self.view.replace(None);
        self.index
            .view_activation
            .borrow_mut()
            .replace(vec![Lit(u32::MAX)]);
    }

    /// The root-consequence tier's body index, built once per plan over every
    /// clause and link row and shared by reference for the plan's lifetime.
    fn root_index_for(&self, view: &'a SelectorProjection) -> PlanResult<Rc<RootIndex>> {
        self.check_view(view)?;
        if let Some(existing) = self.index.root_index.borrow().as_ref() {
            return Ok(Rc::clone(existing));
        }
        let built = self.build_root_index(view)?;
        let index = Rc::new(built);
        self.index
            .root_index
            .borrow_mut()
            .replace(Rc::clone(&index));
        Ok(index)
    }

    fn root_candidates(&self) -> impl Iterator<Item = (RootCandidate, bool)> + '_ {
        let clause_count = self.capture.clauses().len();
        let clauses = self
            .capture
            .clauses()
            .iter()
            .enumerate()
            .map(|(position, clause)| {
                (
                    RootCandidate {
                        position,
                        origin: ClauseOrigin {
                            record: clause.record,
                            ordinal: clause.ordinal,
                        },
                        artifact: clause.artifact,
                    },
                    clause.artifact.is_local(),
                )
            });
        let links = self
            .capture
            .links()
            .iter()
            .enumerate()
            .map(move |(position, link)| {
                (
                    RootCandidate {
                        position: clause_count + position,
                        origin: ClauseOrigin {
                            record: link.record,
                            ordinal: 0,
                        },
                        artifact: link.artifact,
                    },
                    false,
                )
            });
        clauses.chain(links)
    }

    fn build_root_index(&self, view: &'a SelectorProjection) -> PlanResult<RootIndex> {
        #[cfg(test)]
        build_meter::record_build();
        let mut index = RootIndex::default();
        for (candidate, local) in self.root_candidates() {
            self.poll()?;
            #[cfg(test)]
            {
                build_meter::record_element();
                build_meter::record_root_row();
            }
            match self
                .cached_body(candidate.origin)
                .and_then(|body| project_body(body.as_slice(), view))
            {
                Ok(projection) => {
                    let targets = index.by_body.entry(projection).or_default();
                    if local {
                        targets.local.observe(candidate);
                    } else {
                        targets
                            .by_artifact
                            .entry(candidate.artifact)
                            .or_default()
                            .observe(candidate);
                    }
                }
                Err(error) => {
                    if local {
                        index
                            .local_refusal
                            .get_or_insert((candidate.position, error));
                    } else {
                        index
                            .refusals
                            .entry(candidate.artifact)
                            .or_insert((candidate.position, error));
                    }
                }
            }
        }
        Ok(index)
    }

    fn root_scan(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        self.check_view(view)?;
        let projection = project_body(emission.semantic(), view);
        let mut member = FxHashSet::default();
        for id in emission.ancestry_ids() {
            self.poll()?;
            member.insert(id);
        }
        let mut entry = RootEntry::default();
        let mut refusal = None;
        for (candidate, local) in self.root_candidates() {
            self.poll()?;
            let body = self
                .cached_body(candidate.origin)
                .and_then(|body| project_body(body.as_slice(), view));
            if !local && !member.contains(&candidate.artifact) {
                continue;
            }
            match body {
                Ok(body) => {
                    if projection
                        .as_ref()
                        .is_ok_and(|projection| *projection == body)
                    {
                        entry.observe(candidate);
                    }
                }
                Err(error) => {
                    refusal.get_or_insert((candidate.position, error));
                }
            }
        }
        self.poll()?;
        projection?;
        let ambiguity = entry.ambiguity.map(|candidate| candidate.position);
        if let Some((position, error)) = refusal {
            if ambiguity.is_none_or(|ambiguity| position < ambiguity) {
                return Err(error);
            }
        }
        if ambiguity.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        Ok(entry.first.map(|candidate| {
            (
                candidate.origin,
                ClauseDiscovery::RootConsequence,
                vec![candidate.artifact],
            )
        }))
    }

    fn root_membership_for(
        &self,
        emission: &InspectedRawEmission,
        index: &RootIndex,
    ) -> PlanResult<()> {
        let artifact = emission.artifact();
        if index.memberships.borrow().contains_key(&artifact) {
            return Ok(());
        }
        let mut ids = FxHashSet::default();
        for id in emission.ancestry_ids() {
            self.poll()?;
            ids.insert(id);
        }
        let mut first_refusal = index.local_refusal;
        for id in &ids {
            self.poll()?;
            if let Some(&(position, error)) = index.refusals.get(id) {
                if first_refusal.is_none_or(|(first, _)| position < first) {
                    first_refusal = Some((position, error));
                }
            }
        }
        index.memberships.borrow_mut().insert(
            artifact,
            RootMembership {
                ids,
                first_refusal,
                by_body: FxHashMap::default(),
            },
        );
        Ok(())
    }

    fn root_lookup(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        index: &RootIndex,
    ) -> PlanResult<Option<ResolvedClause>> {
        self.poll()?;
        let projection = project_body(emission.semantic(), view)?;
        let targets = index.by_body.get(&projection);
        let mut entry = targets.map_or_else(RootEntry::default, |targets| targets.local);
        let mut refusal = index.local_refusal;
        if targets.is_some_and(|targets| !targets.by_artifact.is_empty())
            || !index.refusals.is_empty()
        {
            self.root_membership_for(emission, index)?;
            let artifact = emission.artifact();
            let mut memberships = index.memberships.borrow_mut();
            let membership = memberships
                .get_mut(&artifact)
                .expect("root membership was built");
            refusal = membership.first_refusal;
            if let Some(cached) = membership.by_body.get(&projection) {
                entry = *cached;
            } else {
                if let Some(targets) = targets {
                    if targets.by_artifact.len() <= membership.ids.len() {
                        for (artifact, candidate) in &targets.by_artifact {
                            self.poll()?;
                            if membership.ids.contains(artifact) {
                                entry.merge(*candidate);
                            }
                        }
                    } else {
                        for id in &membership.ids {
                            self.poll()?;
                            if let Some(candidate) = targets.by_artifact.get(id) {
                                entry.merge(*candidate);
                            }
                        }
                    }
                }
                membership.by_body.insert(projection, entry);
            }
        }
        let ambiguity = entry.ambiguity.map(|candidate| candidate.position);
        if let Some((position, error)) = refusal {
            if ambiguity.is_none_or(|ambiguity| position < ambiguity) {
                return Err(error);
            }
        }
        if ambiguity.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        Ok(entry.first.map(|candidate| {
            (
                candidate.origin,
                ClauseDiscovery::RootConsequence,
                vec![candidate.artifact],
            )
        }))
    }

    fn norm_index_for(&self, view: &'a SelectorProjection) -> PlanResult<Rc<NormIndex>> {
        self.check_view(view)?;
        if let Some(existing) = self.index.norm_index.borrow().as_ref() {
            return Ok(Rc::clone(existing));
        }
        let built = self.build_norm_index(view)?;
        let index = Rc::new(built);
        self.index
            .norm_index
            .borrow_mut()
            .replace(Rc::clone(&index));
        Ok(index)
    }

    fn build_norm_index(&self, view: &'a SelectorProjection) -> PlanResult<NormIndex> {
        #[cfg(test)]
        build_meter::record_build();
        let mut by_body: FxHashMap<(LiteralBody, ArtifactId), BodyEntry> =
            FxHashMap::with_capacity_and_hasher(self.capture.clauses().len(), Default::default());
        let mut refusals = FxHashMap::default();
        for (position, clause) in self.capture.clauses().iter().enumerate() {
            self.poll()?;
            #[cfg(test)]
            build_meter::record_element();
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            match self
                .cached_body(origin)
                .and_then(|body| project_body(body.as_slice(), view))
            {
                Ok(projection) => {
                    let entry = by_body
                        .entry((projection, clause.artifact))
                        .or_insert(BodyEntry {
                            first_position: position,
                            ambiguity_position: None,
                        });
                    let first = &self.capture.clauses()[entry.first_position];
                    if (first.record, first.ordinal) != (origin.record, origin.ordinal)
                        && entry.ambiguity_position.is_none()
                    {
                        entry.ambiguity_position = NonZeroUsize::new(position + 1);
                    }
                }
                Err(error) => {
                    refusals.entry(clause.artifact).or_insert((position, error));
                }
            }
        }
        let mut index = NormIndex {
            by_artifact: FxHashMap::default(),
            local: NormTargets::default(),
        };
        for (event_index, event) in self.capture.normalizations().iter().enumerate() {
            self.poll()?;
            #[cfg(test)]
            build_meter::record_element();
            let output = project_body(&event.output, view);
            let source = project_body(&event.source, view);
            let clause_refusal = refusals.get(&event.source_artifact).copied();
            let mut refusal = clause_refusal
                .map(|(position, error)| (RowPosition::new(event_index, position), error));
            let mut candidates = Vec::with_capacity(2);
            match &source {
                Err(error) => {
                    if let Some(&position) = self
                        .index
                        .clauses_by_artifact
                        .get(&event.source_artifact)
                        .and_then(|rows| rows.first())
                    {
                        let error = clause_refusal
                            .filter(|(row, _)| *row == position)
                            .map_or(*error, |(_, error)| error);
                        refusal = Some((RowPosition::new(event_index, position), error));
                    }
                }
                Ok(source) => {
                    if let Some(entry) = by_body.get(&(source.clone(), event.source_artifact)) {
                        for position in [Some(entry.first_position), entry.ambiguity_position()]
                            .into_iter()
                            .flatten()
                        {
                            let clause = &self.capture.clauses()[position];
                            candidates.push(NormCandidate {
                                position: RowPosition::new(event_index, position),
                                origin: ClauseOrigin {
                                    record: clause.record,
                                    ordinal: clause.ordinal,
                                },
                            });
                        }
                    }
                }
            }
            if let RootNormalizationOutcome::Simplified(artifact) = event.outcome {
                if !artifact.is_local() {
                    index.by_artifact.entry(artifact).or_default().insert(
                        event_index,
                        &output,
                        &source,
                        refusal,
                        &candidates,
                    );
                }
            }
            if matches!(event.outcome, RootNormalizationOutcome::Simplified(artifact) if artifact.is_local())
                || event.source_artifact.is_local()
                || Some(event.source_artifact) == self.capture.local_context()
            {
                self.poll()?;
                index
                    .local
                    .insert(event_index, &output, &source, refusal, &candidates);
            }
        }
        Ok(index)
    }

    fn normalization_lookup(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        index: &NormIndex,
    ) -> PlanResult<Option<ResolvedClause>> {
        let artifact = emission.artifact();
        let targets = if artifact.is_local() {
            Some(&index.local)
        } else {
            index.by_artifact.get(&artifact)
        };
        let Some(targets) = targets else {
            return Ok(None);
        };
        let raw = match project_body(emission.raw(), view) {
            Ok(raw) => raw,
            Err(error) => {
                if let Some((position, refusal)) = targets.output_refusal {
                    if targets
                        .first_output
                        .is_none_or(|first| position.event() < first)
                    {
                        return Err(refusal);
                    }
                }
                if targets.first_output.is_some() {
                    return Err(error);
                }
                return Ok(None);
            }
        };
        let refusal = targets
            .output_refusal
            .into_iter()
            .chain(targets.raw_refusals.get(&raw).copied())
            .min_by_key(|(position, _)| *position);
        let semantic = project_body(emission.semantic(), view)?;
        let entry = targets.by_body.get(&(raw, semantic));
        let ambiguity = entry.and_then(|entry| entry.ambiguity);
        if let Some((position, error)) = refusal {
            if ambiguity.is_none_or(|candidate| position < candidate) {
                return Err(error);
            }
        }
        if ambiguity.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        Ok(entry.map(|entry| {
            let event = &self.capture.normalizations()[entry.event];
            let mut artifacts = vec![event.source_artifact, artifact];
            artifacts.extend(event.reasons.iter().map(|&(_, artifact)| artifact));
            (entry.origin, ClauseDiscovery::Normalization, artifacts)
        }))
    }

    fn transient_scan(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        self.check_view(view)?;
        let artifact = emission.artifact();
        let mut found: Option<TransientEntry> = None;
        let mut refusal = None;
        let mut raw_projection = None;
        let mut semantic_projection = None;
        for &position in self
            .index
            .links_by_artifact
            .get(&artifact)
            .map_or(&[][..], |rows| &**rows)
        {
            self.poll()?;
            let link = &self.capture.links()[position];
            let target = match &link.target {
                TransientLinkTarget::Clause(clause) => clause.as_ref(),
                TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
            };
            let origin = ClauseOrigin {
                record: link.record,
                ordinal: 0,
            };
            let projected = match project_body(target, view) {
                Ok(body) => body,
                Err(error) => {
                    refusal.get_or_insert((position, error));
                    continue;
                }
            };
            if projected.eq(raw_projection
                .get_or_insert_with(|| project_body(emission.raw(), view))
                .as_ref()
                .map_err(|error| *error)?)
            {
                let semantic = match self
                    .cached_body(origin)
                    .and_then(|body| project_body(body.as_slice(), view))
                {
                    Ok(body) => body,
                    Err(error) => {
                        refusal.get_or_insert((position, error));
                        continue;
                    }
                };
                if !semantic.eq(semantic_projection
                    .get_or_insert_with(|| project_body(emission.semantic(), view))
                    .as_ref()
                    .map_err(|error| *error)?)
                {
                    continue;
                }
                let body = canonical_clause(target);
                let root_unit = matches!(&link.target, TransientLinkTarget::RootUnit(_));
                let kind = TransientRecipeKind::of(&self.capture.introductions()[origin.record]);
                found
                    .get_or_insert_with(|| {
                        TransientEntry::new(origin, body.clone(), root_unit, kind)
                    })
                    .observe(position, origin, &body, root_unit, kind);
            }
        }
        let ambiguity = found
            .as_ref()
            .and_then(|entry| entry.ambiguity(refusal.map(|(position, _)| position)));
        if let Some((position, error)) = refusal {
            if ambiguity.is_none_or(|candidate| position < candidate) {
                return Err(error);
            }
        }
        if ambiguity.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        Ok(found.map(|entry| (entry.origin, ClauseDiscovery::Transient, vec![artifact])))
    }

    fn transient_index_for(&self, view: &'a SelectorProjection) -> PlanResult<Rc<TransientIndex>> {
        self.check_view(view)?;
        if let Some(existing) = self.index.transient_index.borrow().as_ref() {
            return Ok(Rc::clone(existing));
        }
        let built = self.build_transient_index(view)?;
        let index = Rc::new(built);
        self.index
            .transient_index
            .borrow_mut()
            .replace(Rc::clone(&index));
        Ok(index)
    }

    fn build_transient_index(&self, view: &'a SelectorProjection) -> PlanResult<TransientIndex> {
        #[cfg(test)]
        build_meter::record_build();
        let mut by_artifact: FxHashMap<ArtifactId, TransientTargets> = FxHashMap::default();
        for (position, link) in self.capture.links().iter().enumerate() {
            self.poll()?;
            #[cfg(test)]
            {
                build_meter::record_element();
                build_meter::record_transient_row();
            }
            let targets = by_artifact.entry(link.artifact).or_default();
            let target = match &link.target {
                TransientLinkTarget::Clause(clause) => clause.as_ref(),
                TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
            };
            let raw = match project_body(target, view) {
                Ok(raw) => raw,
                Err(error) => {
                    targets.target_refusal.get_or_insert((position, error));
                    continue;
                }
            };
            let origin = ClauseOrigin {
                record: link.record,
                ordinal: 0,
            };
            let semantic = match self
                .cached_body(origin)
                .and_then(|body| project_body(body.as_slice(), view))
            {
                Ok(semantic) => semantic,
                Err(error) => {
                    targets.raw_refusals.entry(raw).or_insert((position, error));
                    continue;
                }
            };
            let body = canonical_clause(target);
            let root_unit = matches!(&link.target, TransientLinkTarget::RootUnit(_));
            let kind = TransientRecipeKind::of(&self.capture.introductions()[origin.record]);
            targets
                .by_body
                .entry((raw, semantic))
                .or_insert_with(|| TransientEntry::new(origin, body.clone(), root_unit, kind))
                .observe(position, origin, &body, root_unit, kind);
        }
        Ok(TransientIndex { by_artifact })
    }

    fn transient_lookup(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        index: &TransientIndex,
    ) -> PlanResult<Option<ResolvedClause>> {
        self.poll()?;
        let artifact = emission.artifact();
        let Some(targets) = index.by_artifact.get(&artifact) else {
            return Ok(None);
        };
        let raw = project_body(emission.raw(), view)?;
        let refusal = targets
            .target_refusal
            .into_iter()
            .chain(targets.raw_refusals.get(&raw).copied())
            .min_by_key(|(position, _)| *position);
        let semantic = project_body(emission.semantic(), view)?;
        let entry = targets.by_body.get(&(raw, semantic));
        let ambiguity =
            entry.and_then(|entry| entry.ambiguity(refusal.map(|(position, _)| position)));
        if let Some((position, error)) = refusal {
            if ambiguity.is_none_or(|candidate| position < candidate) {
                return Err(error);
            }
        }
        if ambiguity.is_some() {
            return Err(rejected(ReplayIncompatibility::InvalidRecipe));
        }
        Ok(entry.map(|entry| (entry.origin, ClauseDiscovery::Transient, vec![artifact])))
    }

    fn root_resolve(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        let lookups = self.index.root_lookups.get();
        if lookups < INDEX_MIN_LOOKUPS - 1 && self.index.root_index.borrow().is_none() {
            self.index.root_lookups.set(lookups + 1);
            self.root_scan(emission, view)
        } else {
            let index = self.root_index_for(view)?;
            self.root_lookup(emission, view, &index)
        }
    }

    fn transient_resolve(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        let lookups = self.index.transient_lookups.get();
        if lookups < INDEX_MIN_LOOKUPS - 1 && self.index.transient_index.borrow().is_none() {
            self.index.transient_lookups.set(lookups + 1);
            self.transient_scan(emission, view)
        } else {
            let index = self.transient_index_for(view)?;
            self.transient_lookup(emission, view, &index)
        }
    }

    fn resolve(
        &self,
        source: CheckedOccurrenceSource,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        let artifact = emission.artifact();
        let local = artifact.is_local();
        let mut found = None;
        for exact in [true, false] {
            if !exact && !local {
                break;
            }
            self.poll()?;
            if exact {
                let exact_index = self.exact_index_for(artifact, view)?;
                self.exact_tier_lookup(&mut found, emission, view, &exact_index)?;
            } else {
                let local_index = self.local_index_for(view)?;
                self.local_tier_lookup(&mut found, emission, view, &local_index)?;
            }
            if found.is_some() {
                return Ok(found);
            }
        }
        let linked_events = self.index.events_by_outcome.contains_key(&artifact)
            || local && !self.index.local_source_events.is_empty();
        if linked_events {
            let norm_index = self.norm_index_for(view)?;
            found = self.normalization_lookup(emission, view, &norm_index)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        if self.index.links_by_artifact.contains_key(&artifact) {
            found = self.transient_resolve(emission, view)?;
        }
        if found.is_some() {
            return Ok(found);
        }
        if matches!(
            source,
            CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
        ) {
            found = self.root_resolve(emission, view)?;
        }
        Ok(found)
    }
}

#[cfg(test)]
impl<'a> NeededRecords<'a> {
    pub(super) fn adaptive_tier_for_test(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        root: bool,
    ) -> PlanResult<Option<ResolvedClause>> {
        if root {
            self.root_resolve(emission, view)
        } else {
            self.transient_resolve(emission, view)
        }
    }

    pub(super) fn tier_path_for_test(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
        root: bool,
        indexed: bool,
    ) -> PlanResult<Option<ResolvedClause>> {
        if root {
            if indexed {
                let index = self.root_index_for(view)?;
                self.root_lookup(emission, view, &index)
            } else {
                self.root_scan(emission, view)
            }
        } else if indexed {
            let index = self.transient_index_for(view)?;
            self.transient_lookup(emission, view, &index)
        } else {
            self.transient_scan(emission, view)
        }
    }

    pub(super) fn resolve_indexed_sequence_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        occurrences: &[(CheckedOccurrenceSource, &InspectedRawEmission)],
        view: &'a SelectorProjection,
    ) -> PlanResult<Vec<PlanResult<Option<ResolvedClause>>>> {
        let closure = Self::new(capture, snapshot, control)?;
        closure.index.root_lookups.set(INDEX_MIN_LOOKUPS - 1);
        closure.index.transient_lookups.set(INDEX_MIN_LOOKUPS - 1);
        Ok(occurrences
            .iter()
            .map(|(source, emission)| closure.resolve(*source, emission, view))
            .collect())
    }

    pub(super) fn resolve_direct_sequence_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        occurrences: &[(CheckedOccurrenceSource, &InspectedRawEmission)],
        view: &'a SelectorProjection,
    ) -> PlanResult<Vec<PlanResult<Option<ResolvedClause>>>> {
        let closure = Self::new(capture, snapshot, control)?;
        Ok(occurrences
            .iter()
            .map(|(source, emission)| {
                closure.index.root_lookups.set(0);
                closure.index.transient_lookups.set(0);
                closure.resolve(*source, emission, view)
            })
            .collect())
    }

    pub(super) fn resolve_cached_for_test(
        &self,
        source: CheckedOccurrenceSource,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        self.resolve(source, emission, view)
    }

    pub(super) fn root_summary_for_test(
        rows: &[(usize, ClauseOrigin, ArtifactId)],
        groups: &[usize],
    ) -> (Option<(usize, ClauseOrigin, ArtifactId)>, Option<usize>) {
        let mut entries: FxHashMap<usize, RootEntry> = FxHashMap::default();
        for (&(position, origin, artifact), &group) in rows.iter().zip(groups) {
            entries.entry(group).or_default().observe(RootCandidate {
                position,
                origin,
                artifact,
            });
        }
        let mut summary = RootEntry::default();
        for entry in entries.into_values() {
            summary.merge(entry);
        }
        (
            summary
                .first
                .map(|candidate| (candidate.position, candidate.origin, candidate.artifact)),
            summary.ambiguity.map(|candidate| candidate.position),
        )
    }

    pub(super) fn root_lookup_for_test(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> PlanResult<Option<ResolvedClause>> {
        let index = self.root_index_for(view)?;
        self.root_lookup(emission, view, &index)
    }

    pub(super) fn root_index_for_test(&self, view: &'a SelectorProjection) -> PlanResult<()> {
        self.root_index_for(view).map(|_| ())
    }

    pub(super) fn root_index_is_cached_for_test(&self) -> bool {
        self.index.root_index.borrow().is_some()
    }

    pub(super) fn root_membership_is_cached_for_test(&self, artifact: ArtifactId) -> bool {
        self.index
            .root_index
            .borrow()
            .as_ref()
            .is_some_and(|index| index.memberships.borrow().contains_key(&artifact))
    }

    pub(super) fn root_body_cached_for_test(
        &self,
        emission: &InspectedRawEmission,
        view: &'a SelectorProjection,
    ) -> bool {
        let Ok(projection) = project_body(emission.semantic(), view) else {
            return false;
        };
        self.index
            .root_index
            .borrow()
            .as_ref()
            .is_some_and(|index| {
                index
                    .memberships
                    .borrow()
                    .get(&emission.artifact())
                    .is_some_and(|membership| membership.by_body.contains_key(&projection))
            })
    }

    pub(super) fn transient_index_for_test(&self, view: &'a SelectorProjection) -> PlanResult<()> {
        self.transient_index_for(view).map(|_| ())
    }

    pub(super) fn transient_index_is_cached_for_test(&self) -> bool {
        self.index.transient_index.borrow().is_some()
    }

    pub(super) fn tier_cost_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        occurrences: &[(CheckedOccurrenceSource, &InspectedRawEmission)],
        view: &'a SelectorProjection,
        target: ClauseDiscovery,
    ) -> PlanResult<DiscoveryMeasurement> {
        let mut cold_samples = [0; 5];
        for sample in &mut cold_samples[..4] {
            let start = std::time::Instant::now();
            build_meter::start_cold();
            let closure = Self::new(capture, snapshot, control)?;
            let new_ns = start.elapsed().as_nanos();
            for (source, emission) in occurrences {
                drop(std::hint::black_box(
                    closure.resolve(*source, emission, view),
                ));
            }
            *sample = start.elapsed().as_nanos();
            build_meter::finish_cold(new_ns);
        }
        let start = std::time::Instant::now();
        build_meter::start_cold();
        let closure = Self::new(capture, snapshot, control)?;
        let new_ns = start.elapsed().as_nanos();
        for (source, emission) in occurrences {
            drop(std::hint::black_box(
                closure.resolve(*source, emission, view),
            ));
        }
        cold_samples[4] = start.elapsed().as_nanos();
        build_meter::finish_cold(new_ns);
        build_meter::record_cold_samples(cold_samples);
        cold_samples.sort_unstable();
        let cold = cold_samples[2];
        let results: Vec<_> = occurrences
            .iter()
            .map(|(source, emission)| closure.resolve(*source, emission, view))
            .collect();
        let targets: Vec<_> = results
            .iter()
            .enumerate()
            .filter_map(|(index, result)| {
                matches!(result, Ok(Some((_, discovery, _))) if *discovery == target)
                    .then_some(index)
            })
            .collect();
        assert!(!targets.is_empty());
        let repeats = 1024usize.div_ceil(targets.len());
        let mut samples = Vec::new();
        for _ in 0..7 {
            let start = std::time::Instant::now();
            for _ in 0..repeats {
                for &index in &targets {
                    let (source, emission) = occurrences[index];
                    drop(std::hint::black_box(
                        closure.resolve(source, emission, view),
                    ));
                }
            }
            samples.push(start.elapsed().as_nanos() / (repeats * targets.len()) as u128);
            for &index in &targets {
                let (source, emission) = occurrences[index];
                assert_eq!(closure.resolve(source, emission, view), results[index]);
            }
        }
        samples.sort_unstable();
        Ok((results, cold, samples[samples.len() / 2]))
    }

    /// Test-only: drive a sequence of occurrences through one closure,
    /// reporting each occurrence's outcome independently so a later
    /// occurrence sees the same cached indexes as an earlier one.
    pub(super) fn resolve_sequence_for_test(
        capture: &'a StructuralCapture,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        occurrences: &[(CheckedOccurrenceSource, &InspectedRawEmission)],
        view: &'a SelectorProjection,
    ) -> PlanResult<Vec<PlanResult<Option<ResolvedClause>>>> {
        let closure = Self::new(capture, snapshot, control)?;
        Ok(occurrences
            .iter()
            .map(|(source, emission)| closure.resolve(*source, emission, view))
            .collect())
    }
}

/// Test-only meter for the body-index builds: counts how many times the
/// exact and local indexes are actually built (a cache miss) and how many
/// clause rows are walked while building them, so a test can bound the
/// planner's index work by the clause and occurrence counts rather than by
/// the occurrence count alone.
#[cfg(test)]
pub(in crate::engine::encode) mod build_meter {
    use std::cell::Cell;

    thread_local! {
        static BUILDS: Cell<usize> = const { Cell::new(0) };
        static ELEMENTS: Cell<u64> = const { Cell::new(0) };
        static VIEW_ELEMENTS: Cell<usize> = const { Cell::new(0) };
        static INDEX_BUILDS: Cell<usize> = const { Cell::new(0) };
        static INDEX_NS: Cell<u128> = const { Cell::new(0) };
        static PLAN_BUILDS: Cell<usize> = const { Cell::new(0) };
        static PLAN_NS: Cell<u128> = const { Cell::new(0) };
        static DEFINITION_VISITS: Cell<usize> = const { Cell::new(0) };
        static ROOT_ROWS: Cell<usize> = const { Cell::new(0) };
        static TRANSIENT_ROWS: Cell<usize> = const { Cell::new(0) };
        static COLD: Cell<bool> = const { Cell::new(false) };
        static COLD_COUNTS: Cell<[u64; 5]> = const { Cell::new([0; 5]) };
        static NEW_NS: Cell<u128> = const { Cell::new(0) };
        static COLD_SAMPLES: Cell<[u128; 5]> = const { Cell::new([0; 5]) };
    }

    pub(in crate::engine::encode) fn record_build() {
        BUILDS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn start_cold() {
        COLD_COUNTS.with(|counts| counts.set([0; 5]));
        COLD.with(|enabled| enabled.set(std::env::var("PLAN_CURVE_COUNTS").as_deref() == Ok("1")));
    }

    pub(in crate::engine::encode) fn finish_cold(new_ns: u128) {
        COLD.with(|enabled| enabled.set(false));
        NEW_NS.with(|value| value.set(new_ns));
    }

    fn count(slot: usize, amount: u64) {
        if COLD.with(Cell::get) {
            COLD_COUNTS.with(|counts| {
                let mut values = counts.get();
                values[slot] += amount;
                counts.set(values);
            });
        }
    }

    pub(in crate::engine::encode) fn record_projection(literals: usize) {
        count(0, 1);
        count(1, literals as u64);
    }

    pub(in crate::engine::encode) fn record_comparison(literals: usize) {
        count(2, 1);
        count(3, literals as u64);
    }

    pub(in crate::engine::encode) fn record_body_miss() {
        count(4, 1);
    }

    pub(in crate::engine::encode) fn record_cold_samples(samples: [u128; 5]) {
        COLD_SAMPLES.with(|value| value.set(samples));
    }

    pub(in crate::engine::encode) fn cold_counts() -> ([u64; 5], u128, [u128; 5]) {
        (
            COLD_COUNTS.with(Cell::get),
            NEW_NS.with(Cell::get),
            COLD_SAMPLES.with(Cell::get),
        )
    }

    pub(in crate::engine::encode) fn record_element() {
        ELEMENTS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn record_index_time(nanos: u128) {
        INDEX_BUILDS.with(|count| count.set(count.get() + 1));
        INDEX_NS.with(|count| count.set(count.get() + nanos));
    }

    pub(in crate::engine::encode) fn record_definition_visits(rows: usize) {
        DEFINITION_VISITS.with(|count| count.set(count.get() + rows));
    }

    pub(in crate::engine::encode) fn definition_visits() -> usize {
        DEFINITION_VISITS.with(Cell::get)
    }

    pub(in crate::engine::encode) fn record_transient_row() {
        TRANSIENT_ROWS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn record_root_row() {
        ROOT_ROWS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn root_rows() -> usize {
        ROOT_ROWS.with(Cell::get)
    }

    pub(in crate::engine::encode) fn transient_rows() -> usize {
        TRANSIENT_ROWS.with(Cell::get)
    }

    pub(in crate::engine::encode) fn index_time() -> (usize, u128) {
        (INDEX_BUILDS.with(Cell::get), INDEX_NS.with(Cell::get))
    }

    pub(in crate::engine::encode) fn record_plan_index_time(nanos: u128) {
        PLAN_BUILDS.with(|count| count.set(count.get() + 1));
        PLAN_NS.with(|count| count.set(count.get() + nanos));
    }

    pub(in crate::engine::encode) fn plan_index_time() -> (usize, u128) {
        (PLAN_BUILDS.with(Cell::get), PLAN_NS.with(Cell::get))
    }

    pub(in crate::engine::encode) fn reset_index_time() {
        INDEX_BUILDS.with(|count| count.set(0));
        INDEX_NS.with(|count| count.set(0));
        PLAN_BUILDS.with(|count| count.set(0));
        PLAN_NS.with(|count| count.set(0));
    }

    pub(in crate::engine::encode) fn record_view_elements(elements: usize) {
        VIEW_ELEMENTS.with(|count| count.set(count.get() + elements));
    }

    pub(in crate::engine::encode) fn view_elements() -> usize {
        VIEW_ELEMENTS.with(|count| count.get())
    }

    pub(in crate::engine::encode) fn builds() -> usize {
        BUILDS.with(|count| count.get())
    }

    pub(in crate::engine::encode) fn elements() -> u64 {
        ELEMENTS.with(|count| count.get())
    }

    pub(in crate::engine::encode) fn reset() {
        BUILDS.with(|count| count.set(0));
        ELEMENTS.with(|count| count.set(0));
        VIEW_ELEMENTS.with(|count| count.set(0));
        TRANSIENT_ROWS.with(|count| count.set(0));
        ROOT_ROWS.with(|count| count.set(0));
    }
}

#[cfg(test)]
pub(in crate::engine::encode) mod semantic_observations {
    thread_local! {
        static COMPARISONS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
        static WORK: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
        static TRAVERSALS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    pub(super) fn traversal() {
        TRAVERSALS.with(|count| count.set(count.get() + 1));
    }

    pub(super) fn traversals() -> usize {
        TRAVERSALS.with(std::cell::Cell::get)
    }

    pub(super) fn record(equal: bool) {
        COMPARISONS.with(|counts| {
            let (compared, mismatches) = counts.get();
            counts.set((compared + 1, mismatches + usize::from(!equal)));
        });
    }

    pub(super) fn hit() {
        WORK.with(|work| {
            let (visits, hits) = work.get();
            work.set((visits, hits + 1));
        });
    }

    pub(super) fn visit() {
        WORK.with(|work| {
            let (visits, hits) = work.get();
            work.set((visits + 1, hits));
        });
    }

    pub(super) fn work() -> (usize, usize) {
        WORK.with(std::cell::Cell::get)
    }

    pub(in crate::engine::encode) fn counts() -> (usize, usize) {
        COMPARISONS.with(std::cell::Cell::get)
    }
}

#[cfg(test)]
mod semantic_tests {
    include!("replay_semantic_tests.rs");
}

#[cfg(test)]
fn reference_walk_allowed(run: bool) -> bool {
    run && crate::engine::recompute_switch::gate_reference_walk()
}

#[cfg(test)]
impl<'a> NeededRecords<'a> {
    fn previous_snapshot(&self) -> (Vec<bool>, Vec<usize>) {
        if crate::engine::recompute_switch::reference_walk_enabled() {
            crate::engine::recompute_switch::snapshot_taken();
            (self.needed.clone(), self.pending.clone())
        } else {
            (Vec::new(), Vec::new())
        }
    }
}
