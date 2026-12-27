use std::cell::{Cell, RefCell, RefMut};
use std::collections::{BTreeMap, BTreeSet};

use super::hash::IdentityHashMap as HashMap;
use std::rc::Rc;
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;

use crate::check_control::{CheckControl, StopReason};
use crate::query::{QuerySnapshot, TermTable};
use crate::session::AssertionId;
use crate::term::{Operator, Sort, Term};

use super::handoff::CertificateSink;
#[path = "ordered.rs"]
mod ordered;
#[cfg(test)]
#[path = "sat_clause_storage_tests.rs"]
mod sat_clause_storage_tests;
#[cfg(test)]
#[path = "sat_clauses_reference.rs"]
mod sat_clauses_reference;
#[cfg(test)]
#[path = "scope_tests.rs"]
mod scope_tests;
#[cfg(test)]
use super::lrat::RupWork;
use super::lrat::{ClauseValidity, LratChecker, PreparedClauses, ScopeMemberId};
use super::schema::{
    AcceptedClauseId, AcceptedStepId, AtomRef, BoundAssumption, CertificateError,
    CertificateOutcome, CertificateRule, CertificateStep, CheckBinding, Clause,
    DefinitionDirection, FreshAtomId, FreshTermId, InputOccurrence, Literal, OrbitRuleId, QfUfNode,
    QfUfOrbitRestrictionV1, QfUfTerm, RewriteRuleId, SatClause, SatLiteral, ScopeId, StepId,
    TermRef, TheoryPayload, UnsatEvidenceLevel,
};
use super::symmetry::{OrbitTerm, QfUfOrbitStateV1, QfUfOrbitTransitionV1};

static NEXT_STREAM: AtomicU64 = AtomicU64::new(1);

#[cfg(test)]
thread_local! {
    static VALIDATED_STEPS: crate::check_control::test_work::Counter = const {
        crate::check_control::test_work::Counter::new()
    };
}

/// Measures the steps any checker on this thread validates while `action` runs.
#[cfg(test)]
pub(crate) fn measured_validated_steps<R>(action: impl FnOnce() -> R) -> (R, usize) {
    VALIDATED_STEPS.with(|counter| counter.measure(action))
}

pub(super) fn new_stream() -> u64 {
    let stream = NEXT_STREAM.fetch_add(1, Ordering::Relaxed);
    assert_ne!(stream, 0, "certificate stream identity exhausted");
    stream
}

const POLARITY_POSITIVE: u8 = 1;
const POLARITY_NEGATIVE: u8 = 2;
const POLARITY_BOTH: u8 = POLARITY_POSITIVE | POLARITY_NEGATIVE;

fn flip_polarity(polarity: u8) -> u8 {
    ((polarity & POLARITY_POSITIVE) << 1) | ((polarity & POLARITY_NEGATIVE) >> 1)
}

pub(crate) struct CertificateChecker<'a> {
    snapshot: &'a QuerySnapshot,
    binding: CheckBinding,
    requested: UnsatEvidenceLevel,
    stream: u64,
    next_step: u32,
    next_fresh_term: u32,
    next_fresh_atom: u32,
    next_scope: u32,
    live: RetainedSteps,
    lrat: Option<LratChecker>,
    // Empty when the binding is positional: an occurrence's member is then its position.
    occurrence_members: HashMap<InputOccurrence, ScopeMemberId>,
    positional_members: bool,
    // The position after the last assertion found, where steps naming assertions in order find the next.
    next_assertion: Cell<usize>,
    scope_member_words: usize,
    scopes: Vec<Option<CheckedScope>>,
    scope_subsets: ScopeSubsets,
    #[cfg(test)]
    rup_scope_queries: u64,
    fresh_terms: Vec<Option<CheckedTerm>>,
    ordered_closure: ordered::Closure,
    theory_event: Option<Option<ordered::EventProof>>,
    #[cfg(test)]
    pub(crate) ordered_checks: usize,
    #[cfg(test)]
    pub(crate) ordered_rechecks: usize,
    fresh_atoms: BTreeMap<FreshAtomId, StepId>,
    next_sat_variable: u32,
    sat_bindings: Vec<(TermRef, ScopeId)>,
    sat_variables: HashMap<TermRef, SatLiteral>,
    sat_equalities: HashMap<(TermRef, TermRef), u32>,
    equality_abstractions: HashMap<(TermRef, bool), CachedEqualityPartition>,
    equality_scratch: RefCell<EqualityScratch>,
    definition_polarities: Option<Box<[u8]>>,
    lowered_definition_polarities: Option<Box<[u8]>>,
    sat_truth_established: bool,
    default_gates: BTreeSet<u32>,
    semantic_terms: RefCell<SemanticTerms>,
    semantic_scratch: RefCell<SemanticScratch>,
    junction_scratch: RefCell<JunctionScratch>,
    encoding_operands: RefCell<Vec<SatLiteral>>,
    root_facts: RefCell<Vec<(TermRef, bool)>>,
    #[cfg(test)]
    pub(super) abstraction_builds: usize,
    orbit_restrictions: QfUfOrbitStateV1,
    #[cfg(test)]
    peak_live: usize,
    state: StreamState,
    certified: Option<UnsatEvidenceLevel>,
    final_step: Option<AcceptedStepId>,
}

#[derive(Clone, Copy)]
enum StreamState {
    Open,
    Poisoned,
    Finalized,
}

#[derive(Clone)]
struct CheckedTerm {
    operator: Operator,
    sort: Sort,
    arguments: Box<[TermRef]>,
}

#[derive(Clone)]
struct CheckedScope {
    members: Box<[u64]>,
    member_count: usize,
}

enum ScopeSubsets {
    Chain(Vec<usize>),
    Matrix(Vec<Vec<bool>>),
}

impl Default for ScopeSubsets {
    fn default() -> Self {
        Self::Chain(Vec::new())
    }
}

impl CheckedScope {
    fn from_members(words: usize, members: impl IntoIterator<Item = ScopeMemberId>) -> Self {
        let mut bits = vec![0u64; words].into_boxed_slice();
        for member in members {
            let index = member.index();
            bits[index / u64::BITS as usize] |= 1 << (index % u64::BITS as usize);
        }
        let member_count = bits.iter().map(|word| word.count_ones() as usize).sum();
        Self {
            members: bits,
            member_count,
        }
    }

    fn contains(&self, member: ScopeMemberId) -> bool {
        let index = member.index();
        self.members
            .get(index / u64::BITS as usize)
            .is_some_and(|word| word & (1 << (index % u64::BITS as usize)) != 0)
    }

    fn is_subset_of(&self, target: &Self) -> bool {
        self.members
            .iter()
            .zip(&target.members)
            .all(|(&source, &target)| source & !target == 0)
    }
}

struct CheckedStep {
    validity: ClauseValidity,
    formula: Option<TermRef>,
    clauses: Box<[Clause]>,
    prepared: Option<PreparedClauses>,
    introduced: Introduced,
}

struct RetainedStep {
    validity: ClauseValidity,
    formula: Option<TermRef>,
    clauses: Box<[Clause]>,
    introduced: RetainedIntroduction,
}

enum RetainedIntroduction {
    None,
    FreshTerm(FreshTermId),
    FreshAtom(FreshAtomId),
    Scope(ScopeId),
}

impl RetainedStep {
    fn is_bare(&self) -> bool {
        self.validity == ClauseValidity::Scope(ScopeId::FULL)
            && self.formula.is_none()
            && self.clauses.is_empty()
            && matches!(self.introduced, RetainedIntroduction::None)
    }
}

#[derive(Clone, Copy)]
struct ResolvedStep<'a> {
    validity: ClauseValidity,
    formula: Option<TermRef>,
    clauses: &'a [Clause],
}

// Retained steps by ID. A bare step holds full-scope validity and nothing else, so one bit records it.
// Nothing reads the recorded steps in ID order, so they are hashed.
#[derive(Default)]
struct RetainedSteps {
    bare: Vec<u64>,
    bare_count: usize,
    recorded: HashMap<StepId, RetainedStep>,
}

impl RetainedSteps {
    fn len(&self) -> usize {
        self.bare_count + self.recorded.len()
    }

    fn bare_bit(id: StepId) -> (usize, u64) {
        let index = id.index() as usize;
        (
            index / u64::BITS as usize,
            1 << (index % u64::BITS as usize),
        )
    }

    fn insert(&mut self, id: StepId, step: RetainedStep) {
        if !step.is_bare() {
            self.recorded.insert(id, step);
            return;
        }
        let (word, bit) = Self::bare_bit(id);
        if self.bare.len() <= word {
            self.bare.resize(word + 1, 0);
        }
        if self.bare[word] & bit == 0 {
            self.bare[word] |= bit;
            self.bare_count += 1;
        }
    }

    fn get(&self, id: StepId) -> Option<ResolvedStep<'_>> {
        let (word, bit) = Self::bare_bit(id);
        if self.bare.get(word).is_some_and(|bits| bits & bit != 0) {
            return Some(ResolvedStep {
                validity: ClauseValidity::Scope(ScopeId::FULL),
                formula: None,
                clauses: &[],
            });
        }
        self.recorded.get(&id).map(|step| ResolvedStep {
            validity: step.validity,
            formula: step.formula,
            clauses: &step.clauses,
        })
    }

    fn remove(&mut self, id: StepId) -> Option<RetainedIntroduction> {
        let (word, bit) = Self::bare_bit(id);
        if self.bare.get(word).is_some_and(|bits| bits & bit != 0) {
            self.bare[word] &= !bit;
            self.bare_count -= 1;
            return Some(RetainedIntroduction::None);
        }
        self.recorded.remove(&id).map(|step| step.introduced)
    }
}

enum Introduced {
    None,
    SatAtom(u32, TermRef),
    SatAlias(TermRef, SatLiteral),
    SatDefaultAlias(TermRef, SatLiteral, Box<[u32]>),
    SatEquality(TermRef, TermRef, u32),
    FreshTermData(FreshTermId, CheckedTerm),
    FreshAtom(FreshAtomId),
    ScopeData(ScopeId, CheckedScope),
    OrbitRestriction(QfUfOrbitTransitionV1),
    Delete(Box<[AcceptedStepId]>),
    DeleteClauses(Box<[AcceptedClauseId]>),
    Final(UnsatEvidenceLevel),
}

struct TermData<'a> {
    term: TermRef,
    operator: Operator,
    sort: Sort,
    arguments: TermArguments<'a>,
}

#[derive(Default)]
struct JunctionScratch {
    pending: Vec<TermRef>,
    expanded: TermCache<u64>,
    epoch: u64,
    arguments: Vec<TermRef>,
}

#[derive(Default)]
struct SemanticScratch {
    pending: Vec<(TermRef, bool)>,
    resolved: TermCache<(u64, usize, bool)>,
    epoch: u64,
}

impl SemanticScratch {
    fn reset(&mut self) {
        self.pending.clear();
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.resolved = TermCache::default();
        }
    }

    fn get(&self, term: TermRef, table: &TermTable) -> Option<(usize, bool)> {
        self.resolved
            .get(term, table)
            .filter(|&(epoch, _, _)| epoch == self.epoch)
            .map(|(_, identity, stable)| (identity, stable))
    }

    fn insert(&mut self, term: TermRef, table: &TermTable, value: (usize, bool)) {
        self.resolved
            .insert(term, table, (self.epoch, value.0, value.1));
    }
}

#[derive(Default)]
struct SemanticTerms {
    terms: TermCache<usize>,
    identities: HashMap<SemanticTerm, usize>,
    normalized: TermCache<(u64, CachedQfUfTerm)>,
    ordered_terms: TermCache<(u64, ordered::TermKey)>,
    ordered_nodes: TermCache<(u64, ordered::NodeKey)>,
    normalization_epoch: u64,
}

#[derive(Clone, Copy)]
enum CachedQfUfTerm {
    Original(u32),
    Fresh(FreshTermId),
    Bool(bool),
}

impl CachedQfUfTerm {
    fn from_node(node: QfUfNode, table: &TermTable) -> Result<Self, CertificateError> {
        match node {
            QfUfNode::Term(TermRef::Original(term)) => table
                .find(term)
                .map(Self::Original)
                .ok_or(CertificateError::InvalidQfUfWitness),
            QfUfNode::Term(TermRef::Fresh(term)) => Ok(Self::Fresh(term)),
            QfUfNode::Bool(value) => Ok(Self::Bool(value)),
            QfUfNode::Equality(_) => Err(CertificateError::InvalidQfUfWitness),
        }
    }

    fn node(self, table: &TermTable) -> QfUfNode {
        match self {
            Self::Original(index) => QfUfNode::Term(TermRef::Original(table.node(index).term)),
            Self::Fresh(term) => QfUfNode::Term(TermRef::Fresh(term)),
            Self::Bool(value) => QfUfNode::Bool(value),
        }
    }
}

struct TermCache<T> {
    originals: Vec<Option<T>>,
    fresh: Vec<Option<T>>,
}

impl<T> Default for TermCache<T> {
    fn default() -> Self {
        Self {
            originals: Vec::new(),
            fresh: Vec::new(),
        }
    }
}

impl<T: Copy> TermCache<T> {
    fn get_index(&self, original: bool, id: usize) -> Option<T> {
        let entries = if original {
            &self.originals
        } else {
            &self.fresh
        };
        entries.get(id).copied().flatten()
    }

    fn insert_index(&mut self, original: bool, id: usize, value: T) {
        let entries = if original {
            &mut self.originals
        } else {
            &mut self.fresh
        };
        if entries.len() <= id {
            entries.resize(id + 1, None);
        }
        entries[id] = Some(value);
    }

    fn get(&self, term: TermRef, table: &TermTable) -> Option<T> {
        match term {
            TermRef::Original(term) => self.get_index(true, table.find(term)? as usize),
            TermRef::Fresh(term) => self.get_index(false, term.index() as usize),
        }
    }

    fn insert(&mut self, term: TermRef, table: &TermTable, value: T) {
        let (original, id) = match term {
            TermRef::Original(term) => {
                let Some(id) = table.find(term) else {
                    return;
                };
                (true, id as usize)
            }
            TermRef::Fresh(term) => (false, term.index() as usize),
        };
        self.insert_index(original, id, value);
    }
}

#[derive(Eq, Hash, PartialEq)]
enum SemanticTerm {
    Boolean(u32, bool),
    Application(Sort, Operator, Box<[usize]>),
    Exact(TermRef),
}

impl SemanticTerms {
    fn intern(&mut self, key: SemanticTerm) -> usize {
        let next = self.identities.len();
        *self.identities.entry(key).or_insert(next)
    }

    fn invalidate_normalization(&mut self) {
        self.normalization_epoch = self.normalization_epoch.wrapping_add(1);
        if self.normalization_epoch == 0 {
            self.normalized = TermCache::default();
            self.ordered_terms = TermCache::default();
            self.ordered_nodes = TermCache::default();
        }
    }
}

enum TermArguments<'a> {
    Original(&'a TermTable, &'a [u32]),
    Fresh(&'a [TermRef]),
    Scratch(RefMut<'a, Vec<TermRef>>),
}

#[derive(Clone, Default)]
struct EqualityPartition {
    classes: Rc<PartitionClasses>,
}

struct CachedEqualityPartition {
    classes: Rc<PartitionClasses>,
    normalization_stable: bool,
}

#[derive(Clone, Default)]
struct PartitionClasses(Vec<(ordered::TermKey, usize)>);

impl PartitionClasses {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn get(&self, term: &ordered::TermKey) -> Option<&usize> {
        self.0
            .binary_search_by_key(term, |&(key, _)| key)
            .ok()
            .map(|index| &self.0[index].1)
    }

    fn iter(&self) -> impl Iterator<Item = (&ordered::TermKey, &usize)> {
        self.0.iter().map(|(term, class)| (term, class))
    }

    #[cfg(test)]
    fn keys(&self) -> impl Iterator<Item = &ordered::TermKey> {
        self.0.iter().map(|(term, _)| term)
    }

    #[cfg(test)]
    fn values(&self) -> impl Iterator<Item = &usize> {
        self.0.iter().map(|(_, class)| class)
    }
}

impl FromIterator<(ordered::TermKey, usize)> for PartitionClasses {
    fn from_iter<T: IntoIterator<Item = (ordered::TermKey, usize)>>(entries: T) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        // Stable term order fixes representatives while preserving last-write updates.
        entries.sort_by_key(|&(term, _)| term);
        entries.dedup_by(|later, earlier| {
            if later.0 != earlier.0 {
                return false;
            }
            earlier.1 = later.1;
            true
        });
        Self(entries)
    }
}

impl TermArguments<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Original(_, arguments) => arguments.len(),
            Self::Fresh(arguments) => arguments.len(),
            Self::Scratch(arguments) => arguments.len(),
        }
    }

    fn get(&self, index: usize) -> Option<TermRef> {
        match self {
            Self::Original(table, arguments) => arguments
                .get(index)
                .map(|&id| TermRef::Original(table.node(id).term)),
            Self::Fresh(arguments) => arguments.get(index).copied(),
            Self::Scratch(arguments) => arguments.get(index).copied(),
        }
    }

    fn iter(&self) -> impl ExactSizeIterator<Item = TermRef> + '_ {
        (0..self.len()).map(|index| self.get(index).expect("bounded argument index"))
    }
}

#[derive(Default)]
struct EqualityScratch {
    memo: HashMap<(TermRef, bool), (EqualityPartition, bool)>,
    pending: Vec<(TermRef, bool, bool)>,
    partition: PartitionScratch,
    #[cfg(test)]
    nodes: usize,
}

#[derive(Default)]
struct PartitionScratch {
    empty: EqualityPartition,
    normalization_stable: bool,
    indices: HashMap<ordered::TermKey, usize>,
    parents: Vec<usize>,
    sizes: Vec<usize>,
    anchors: Vec<Option<usize>>,
    intersections: HashMap<(usize, usize), (usize, ordered::TermKey, bool)>,
}

fn poll_partition(control: Option<&CheckControl>) -> Result<(), StopReason> {
    if let Some(control) = control {
        control.poll()?;
    }
    Ok(())
}

impl PartitionScratch {
    fn find(
        &mut self,
        mut index: usize,
        control: Option<&CheckControl>,
    ) -> Result<usize, StopReason> {
        while self.parents[index] != index {
            poll_partition(control)?;
            self.parents[index] = self.parents[self.parents[index]];
            index = self.parents[index];
        }
        Ok(index)
    }

    fn union(
        &mut self,
        left: usize,
        right: usize,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let mut left = self.find(left, control)?;
        let mut right = self.find(right, control)?;
        if left != right {
            if self.sizes[left] < self.sizes[right] {
                std::mem::swap(&mut left, &mut right);
            }
            self.parents[right] = left;
            self.sizes[left] += self.sizes[right];
        }
        Ok(())
    }
}

impl EqualityPartition {
    /// Closure and intersection emit at most one class per term. Equal
    /// keys cannot occur here, so the order is independent of sort stability.
    fn from_unique(
        mut entries: Vec<(ordered::TermKey, usize)>,
        scratch: &PartitionScratch,
    ) -> Self {
        if entries.is_empty() {
            return scratch.empty.clone();
        }
        entries.sort_unstable_by_key(|&(term, _)| term);
        debug_assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        Self {
            classes: Rc::new(PartitionClasses(entries)),
        }
    }

    fn class(terms: &[ordered::TermKey]) -> Self {
        if terms[0] == terms[1] {
            return Self::default();
        }
        Self {
            classes: Rc::new([(terms[0], 0), (terms[1], 0)].into_iter().collect()),
        }
    }

    fn closure_all<'a>(
        parts: impl IntoIterator<Item = &'a Self>,
        scratch: &mut PartitionScratch,
        control: Option<&CheckControl>,
    ) -> Result<Self, StopReason> {
        poll_partition(control)?;
        let mut parts = parts.into_iter();
        let mut next_nonempty = || -> Result<Option<&Self>, StopReason> {
            for part in parts.by_ref() {
                poll_partition(control)?;
                if !part.classes.is_empty() {
                    return Ok(Some(part));
                }
            }
            Ok(None)
        };
        let Some(first) = next_nonempty()? else {
            return Ok(scratch.empty.clone());
        };
        let Some(second) = next_nonempty()? else {
            return Ok(first.clone());
        };
        scratch.indices.clear();
        scratch.parents.clear();
        scratch.sizes.clear();
        for part in [first, second].into_iter().chain(parts) {
            poll_partition(control)?;
            scratch.anchors.clear();
            for (&term, &class) in part.classes.iter() {
                poll_partition(control)?;
                let next = scratch.parents.len();
                let index = *scratch.indices.entry(term).or_insert_with(|| {
                    scratch.parents.push(next);
                    scratch.sizes.push(1);
                    next
                });
                if let Some(anchor) = scratch.anchors.get(class).copied().flatten() {
                    scratch.union(anchor, index, control)?;
                } else {
                    if scratch.anchors.len() <= class {
                        scratch.anchors.resize(class + 1, None);
                    }
                    scratch.anchors[class] = Some(index);
                }
            }
        }
        let mut classes = Vec::with_capacity(scratch.indices.len());
        for index in 0..scratch.parents.len() {
            poll_partition(control)?;
            scratch.parents[index] = scratch.find(index, control)?;
        }
        for (&term, &index) in &scratch.indices {
            poll_partition(control)?;
            let root = scratch.parents[index];
            if scratch.sizes[root] >= 2 {
                classes.push((term, root));
            }
        }
        // The indices map has a single entry for each term in the union.
        Ok(Self::from_unique(classes, scratch))
    }

    fn common(
        &self,
        other: &Self,
        scratch: &mut PartitionScratch,
        control: Option<&CheckControl>,
    ) -> Result<Self, StopReason> {
        poll_partition(control)?;
        if self.classes.is_empty() {
            return Ok(self.clone());
        }
        if other.classes.is_empty() {
            return Ok(other.clone());
        }
        if Rc::ptr_eq(&self.classes, &other.classes) {
            return Ok(self.clone());
        }
        scratch.intersections.clear();
        let (left, right) = if self.classes.len() <= other.classes.len() {
            (&self.classes, &other.classes)
        } else {
            (&other.classes, &self.classes)
        };
        let mut classes = Vec::new();
        for (&term, &left_class) in left.iter() {
            poll_partition(control)?;
            if let Some(&right_class) = right.get(&term) {
                let next = scratch.intersections.len();
                let (class, first, multiple) = scratch
                    .intersections
                    .entry((left_class, right_class))
                    .or_insert((next, term, false));
                if *first != term {
                    if !*multiple {
                        classes.push((*first, *class));
                        *multiple = true;
                    }
                    classes.push((term, *class));
                }
            }
        }
        // Each left term occurs once. Each deferred first term is emitted
        // only on the transition to a multi-term class.
        Ok(Self::from_unique(classes, scratch))
    }

    fn common_all<'a>(
        parts: impl IntoIterator<Item = &'a Self>,
        scratch: &mut PartitionScratch,
        control: Option<&CheckControl>,
    ) -> Result<Self, StopReason> {
        let mut parts = parts.into_iter();
        let Some(first) = parts.next() else {
            return Ok(scratch.empty.clone());
        };
        let mut result = first.clone();
        for part in parts {
            poll_partition(control)?;
            // Pull every child even after the intersection empties. The
            // iterator also records dependencies on normalization choices.
            if !result.classes.is_empty() {
                result = result.common(part, scratch, control)?;
            }
        }
        Ok(result)
    }

    fn case_split(
        condition: (&Self, &Self),
        then_partition: &Self,
        else_partition: &Self,
        scratch: &mut PartitionScratch,
        control: Option<&CheckControl>,
    ) -> Result<Self, StopReason> {
        let then_clause = condition.1.common(then_partition, scratch, control)?;
        let else_clause = condition.0.common(else_partition, scratch, control)?;
        let clauses = Self::closure_all([&then_clause, &else_clause], scratch, control)?;
        let then_case = Self::closure_all([condition.0, then_partition], scratch, control)?;
        let else_case = Self::closure_all([condition.1, else_partition], scratch, control)?;
        let cases = then_case.common(&else_case, scratch, control)?;
        Self::closure_all([&clauses, &cases], scratch, control)
    }
}

impl CheckedStep {
    fn empty(validity: ClauseValidity, introduced: Introduced) -> Self {
        Self {
            validity,
            formula: None,
            clauses: Box::new([]),
            prepared: None,
            introduced,
        }
    }
}

impl<'a> CertificateChecker<'a> {
    pub(crate) fn new(
        snapshot: &'a QuerySnapshot,
        binding: CheckBinding,
        requested: UnsatEvidenceLevel,
    ) -> Result<Self, CertificateError> {
        if !binding.matches_snapshot(snapshot) {
            return Err(CertificateError::BindingMismatch);
        }
        let stream = new_stream();
        let occurrences = binding.assertion_count() + binding.assumptions().len();
        let positional_members = binding.positional();
        let occurrence_members = if positional_members {
            HashMap::default()
        } else {
            binding
                .assertion_ids()
                .map(InputOccurrence::Assertion)
                .chain(
                    binding
                        .assumptions()
                        .iter()
                        .map(|assumption| InputOccurrence::Assumption(assumption.ordinal)),
                )
                .enumerate()
                .map(|(index, occurrence)| (occurrence, ScopeMemberId::new(index)))
                .collect::<HashMap<_, _>>()
        };
        let scope_member_words = occurrences.div_ceil(u64::BITS as usize);
        let full_scope = CheckedScope::from_members(
            scope_member_words,
            (0..occurrences).map(ScopeMemberId::new),
        );
        Ok(Self {
            snapshot,
            binding,
            requested,
            stream,
            next_step: 0,
            next_fresh_term: 0,
            next_fresh_atom: 0,
            next_scope: 1,
            live: RetainedSteps::default(),
            lrat: (requested == UnsatEvidenceLevel::Full || cfg!(test))
                .then(|| LratChecker::new(stream)),
            occurrence_members,
            positional_members,
            next_assertion: Cell::new(0),
            scope_member_words,
            scopes: vec![Some(full_scope)],
            scope_subsets: ScopeSubsets::Chain(vec![0]),
            #[cfg(test)]
            rup_scope_queries: 0,
            fresh_terms: Vec::new(),
            ordered_closure: ordered::Closure::default(),
            theory_event: None,
            #[cfg(test)]
            ordered_checks: 0,
            #[cfg(test)]
            ordered_rechecks: 0,
            fresh_atoms: BTreeMap::new(),
            next_sat_variable: 0,
            sat_bindings: Vec::new(),
            sat_variables: HashMap::default(),
            sat_equalities: HashMap::default(),
            equality_abstractions: HashMap::default(),
            equality_scratch: RefCell::new(EqualityScratch::default()),
            definition_polarities: None,
            lowered_definition_polarities: None,
            sat_truth_established: false,
            default_gates: BTreeSet::new(),
            semantic_terms: RefCell::new(SemanticTerms::default()),
            semantic_scratch: RefCell::new(SemanticScratch::default()),
            junction_scratch: RefCell::new(JunctionScratch::default()),
            encoding_operands: RefCell::new(Vec::new()),
            root_facts: RefCell::new(Vec::new()),
            #[cfg(test)]
            abstraction_builds: 0,
            orbit_restrictions: QfUfOrbitStateV1::default(),
            #[cfg(test)]
            peak_live: 0,
            state: StreamState::Open,
            certified: None,
            final_step: None,
        })
    }

    pub(crate) fn new_lemma(
        snapshot: &'a QuerySnapshot,
        binding: CheckBinding,
    ) -> Result<Self, CertificateError> {
        let mut checker = Self::new(snapshot, binding, UnsatEvidenceLevel::Lemma)?;
        checker.lrat = None;
        Ok(checker)
    }

    pub(crate) fn submit_consumed(&mut self, step: CertificateStep) -> CertificateOutcome {
        self.submit_consumed_ref(&step)
    }

    pub(crate) fn submit_consumed_with_control(
        &mut self,
        step: CertificateStep,
        control: &CheckControl,
    ) -> Result<CertificateOutcome, StopReason> {
        self.submit_consumed_ref_with_control(&step, control)
    }

    pub(crate) fn submit_consumed_ref(&mut self, step: &CertificateStep) -> CertificateOutcome {
        self.submit_step(step, false)
    }

    pub(crate) fn submit_consumed_ref_with_control(
        &mut self,
        step: &CertificateStep,
        control: &CheckControl,
    ) -> Result<CertificateOutcome, StopReason> {
        if let Err(reason) = control.poll() {
            self.end_theory_event();
            return Err(reason);
        }
        let outcome = self.submit_consumed_ref(step);
        if let Err(reason) = control.poll() {
            self.end_theory_event();
            return Err(reason);
        }
        Ok(outcome)
    }

    pub(crate) fn begin_theory_event(&mut self) {
        self.theory_event =
            (self.requested == UnsatEvidenceLevel::Lemma && self.lrat.is_none()).then_some(None);
    }

    pub(crate) fn end_theory_event(&mut self) {
        self.theory_event = None;
    }

    #[cfg(test)]
    pub(crate) fn theory_event_is_open(&self) -> bool {
        self.theory_event.is_some()
    }

    #[cfg(test)]
    pub(crate) fn theory_event_has_witness(&self) -> bool {
        self.theory_event.as_ref().is_some_and(Option::is_some)
    }

    #[cfg(test)]
    pub(crate) fn theory_event_payload(&self, clause: &Clause) -> Option<TheoryPayload> {
        self.theory_event
            .as_ref()?
            .as_ref()?
            .payload_for_clause(clause)
    }

    pub(crate) fn live_step_count(&self) -> usize {
        self.live.len()
    }

    #[cfg(test)]
    pub(crate) fn accepted_handle_for_test(&self, index: u32) -> Option<AcceptedStepId> {
        (index < self.next_step).then(|| AcceptedStepId::new(self.stream, StepId::new(index)))
    }

    pub(crate) fn emitted_step_count(&self) -> u32 {
        self.next_step
    }

    #[cfg(test)]
    pub(crate) fn sat_binding_count_for_test(&self) -> usize {
        self.sat_bindings.len()
    }

    #[cfg(test)]
    pub(crate) fn peak_live_step_count(&self) -> usize {
        self.peak_live
    }

    #[cfg(test)]
    pub(super) fn retained_step_record_count(&self) -> usize {
        self.live.recorded.len()
    }

    pub(crate) fn certified_level(&self) -> Option<UnsatEvidenceLevel> {
        self.certified
    }

    fn reject(&mut self, error: CertificateError) -> CertificateOutcome {
        self.end_theory_event();
        self.state = StreamState::Poisoned;
        CertificateOutcome::Rejected(error)
    }

    fn validate_step(
        &mut self,
        step: &CertificateStep,
        retain: bool,
    ) -> Result<CheckedStep, CertificateError> {
        #[cfg(test)]
        VALIDATED_STEPS.with(crate::check_control::test_work::Counter::step);
        match &step.rule {
            CertificateRule::SatDefaultEncoding {
                term,
                literal,
                direction,
                auxiliaries,
                clauses,
                scope,
            } => self.check_sat_default_encoding(
                *term,
                *literal,
                *direction,
                auxiliaries,
                clauses,
                *scope,
            ),
            CertificateRule::SatReflexiveEquality {
                left,
                right,
                literal,
            } => {
                if !self.same_sat_term(*left, *right)? || *literal != self.sat_truth()? {
                    return Err(CertificateError::InvalidDefinition);
                }
                Ok(CheckedStep::empty(
                    ClauseValidity::Scope(ScopeId::FULL),
                    Introduced::SatEquality(*left, *right, literal.variable),
                ))
            }
            CertificateRule::SatEqualityAlias {
                left,
                right,
                literal,
            } => {
                if !literal.positive {
                    return Err(CertificateError::InvalidDefinition);
                }
                let &(term, _) = self
                    .sat_bindings
                    .get(literal.variable as usize)
                    .ok_or(CertificateError::InvalidDefinition)?;
                let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
                if data.operator != Operator::Equal || data.arguments.len() != 2 {
                    return Err(CertificateError::InvalidDefinition);
                }
                let first = data.arguments.get(0).unwrap();
                let second = data.arguments.get(1).unwrap();
                if !(self.same_sat_term(*left, first)? && self.same_sat_term(*right, second)?
                    || self.same_sat_term(*left, second)? && self.same_sat_term(*right, first)?)
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                Ok(CheckedStep::empty(
                    ClauseValidity::Scope(ScopeId::FULL),
                    Introduced::SatEquality(*left, *right, literal.variable),
                ))
            }
            CertificateRule::SatEqualityAtom {
                variable,
                left,
                right,
            } => {
                let (term, _) = self
                    .sat_bindings
                    .get(*variable as usize)
                    .ok_or(CertificateError::InvalidDefinition)?;
                let data = self.term_data(*term).ok_or(CertificateError::UnknownTerm)?;
                if data.operator != Operator::Equal
                    || data.arguments.len() != 2
                    || data.arguments.get(0) != Some(*left)
                    || data.arguments.get(1) != Some(*right)
                    || self.term_data(*left).map(|d| d.sort) == Some(self.snapshot.bool_sort())
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                Ok(CheckedStep::empty(
                    ClauseValidity::Scope(ScopeId::FULL),
                    Introduced::SatEquality(*left, *right, *variable),
                ))
            }
            CertificateRule::SatAtom { variable, term } => self.check_sat_atom(*variable, *term),
            CertificateRule::SatDefinition {
                variable,
                term,
                direction,
                auxiliaries,
                clauses,
                scope,
            } => self.check_sat_definition(
                *variable,
                *term,
                *direction,
                auxiliaries,
                clauses,
                *scope,
            ),
            CertificateRule::SatTermIte {
                term,
                clauses,
                scope,
            } => self.check_sat_term_ite(*term, clauses, *scope),
            CertificateRule::SatProxy {
                variable,
                term,
                source,
                clauses,
                scope,
            } => self.check_sat_proxy(*variable, *term, *source, clauses, *scope),
            CertificateRule::SatLiteralAlias { term, literal } => {
                self.check_sat_alias(*term, *literal)
            }
            CertificateRule::SatRoot { occurrence, clause } => {
                self.check_sat_root(*occurrence, clause)
            }
            CertificateRule::SatRootLowering {
                occurrence,
                clauses,
            } => self.check_sat_root_lowering(*occurrence, clauses),
            CertificateRule::SatImpliedEquality {
                source,
                clause,
                scope,
            } => {
                let [literal] = clause.as_ref() else {
                    return Err(CertificateError::InvalidImpliedEquality);
                };
                if !literal.positive {
                    return Err(CertificateError::InvalidImpliedEquality);
                }
                let (term, _) = self
                    .sat_bindings
                    .get(literal.variable as usize)
                    .ok_or(CertificateError::InvalidImpliedEquality)?;
                let mut checked = self.check_implied_equality(*source, true, *term, *scope)?;
                checked.clauses = self.sat_clauses(std::slice::from_ref(clause), &[])?;
                Ok(checked)
            }
            CertificateRule::OriginalRoot { occurrence, term } => {
                self.check_original_root(*occurrence, *term)
            }
            CertificateRule::FreshTerm {
                id,
                sort,
                operator,
                arguments,
            } => self.check_fresh_term(*id, *sort, *operator, arguments),
            CertificateRule::DefinitionalCnf {
                defined,
                term,
                direction,
                clauses,
                scope,
            } => self.check_definition(*defined, *term, *direction, clauses, *scope),
            CertificateRule::Rewrite {
                rule,
                from,
                to,
                premises,
                scope,
            } => self.check_rewrite(step.id, *rule, *from, *to, premises, *scope),
            CertificateRule::GuardedScope {
                id,
                support,
                assumptions,
            } => self.check_guard(*id, support, assumptions),
            CertificateRule::TheoryLemma {
                clause,
                payload,
                scope,
            } => self.check_theory_lemma(clause, payload, *scope),
            CertificateRule::QfUfImpliedEquality {
                source,
                positive,
                equality,
                scope,
            } => self.check_implied_equality(*source, *positive, *equality, *scope),
            CertificateRule::QfUfOrbitRestrictionV1 { rule, restriction } => {
                self.check_orbit_restriction_v1(step.id, *rule, restriction)
            }
            CertificateRule::Rup {
                clause,
                hints,
                scope,
            } => self.check_rup(step.id, clause, hints, *scope),
            CertificateRule::TrustedLearnedClause { clause, scope } => {
                self.check_trusted_learned_clause(clause, *scope, retain)
            }
            #[cfg(test)]
            CertificateRule::LearnedLrat {
                clause,
                hints,
                scope,
            } => self.check_legacy_learned_lrat(step.id, clause, hints, *scope),
            CertificateRule::FinalConflict { premise, requested } => {
                self.check_final(step.id, *premise, *requested)
            }
            CertificateRule::Delete { steps } => self.check_delete(step.id, steps),
            CertificateRule::DeleteClauses { clauses } => {
                self.check_clause_delete(step.id, clauses)
            }
            CertificateRule::ConjunctElimination {
                premise,
                path,
                term,
            } => self.check_conjunct_elimination(step.id, *premise, path, *term),
        }
    }

    /// Reserves room for `additional` SAT bindings and aliases, so a prefix binding every
    /// variable does not regrow the binding tables.
    pub(crate) fn reserve_sat_bindings(
        &mut self,
        additional: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.sat_bindings.try_reserve(additional)?;
        self.sat_variables.try_reserve(additional)
    }

    fn check_sat_atom(
        &self,
        variable: u32,
        term: TermRef,
    ) -> Result<CheckedStep, CertificateError> {
        if variable != self.next_sat_variable || self.next_sat_variable == u32::MAX {
            return Err(CertificateError::InvalidDefinition);
        }
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if data.sort != self.snapshot.bool_sort() {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::SatAtom(variable, term),
        ))
    }

    fn sat_literal(
        &self,
        term: TermRef,
        positive: bool,
        scope: ScopeId,
        pending: &[(u32, TermRef, ScopeId)],
    ) -> Result<SatLiteral, CertificateError> {
        if let Some(&(variable, _, _)) = pending.iter().find(|(_, bound, _)| *bound == term) {
            return Ok(SatLiteral { variable, positive });
        }
        self.scope(scope)?;
        self.term_sort(term).ok_or(CertificateError::UnknownTerm)?;
        let literal = self
            .sat_variables
            .get(&term)
            .copied()
            .ok_or(CertificateError::InvalidDefinition)?;
        Ok(SatLiteral {
            variable: literal.variable,
            positive: literal.positive == positive,
        })
    }

    fn sat_equality_term(
        &self,
        left: TermRef,
        right: TermRef,
    ) -> Result<TermRef, CertificateError> {
        let variable = self
            .sat_equalities
            .get(&(left, right))
            .or_else(|| self.sat_equalities.get(&(right, left)))
            .ok_or(CertificateError::InvalidDefinition)?;
        Ok(self.sat_bindings[*variable as usize].0)
    }

    fn check_sat_alias(
        &self,
        term: TermRef,
        literal: SatLiteral,
    ) -> Result<CheckedStep, CertificateError> {
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if self.sat_variables.contains_key(&term) {
            return Err(CertificateError::InvalidDefinition);
        }
        let expected = match data.operator {
            Operator::Apply(_) => {
                let &(bound, _) = self
                    .sat_bindings
                    .get(literal.variable as usize)
                    .ok_or(CertificateError::InvalidDefinition)?;
                let bound_data = self.term_data(bound).ok_or(CertificateError::UnknownTerm)?;
                if !literal.positive
                    || bound_data.operator != data.operator
                    || bound_data.arguments.len() != data.arguments.len()
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                for (left, right) in data.arguments.iter().zip(bound_data.arguments.iter()) {
                    if !self.same_sat_term(left, right)? {
                        return Err(CertificateError::InvalidDefinition);
                    }
                }
                literal
            }
            Operator::And | Operator::Or if data.arguments.len() >= 2 => {
                let args = self.sat_junction_arguments(term)?;
                let first = self.sat_literal(args.get(0).unwrap(), true, ScopeId::FULL, &[])?;
                for arg in args.iter() {
                    if self.sat_literal(arg, true, ScopeId::FULL, &[])? != first {
                        return Err(CertificateError::InvalidDefinition);
                    }
                }
                first
            }
            Operator::Ite if data.arguments.len() == 3 => {
                let then =
                    self.sat_literal(data.arguments.get(1).unwrap(), true, ScopeId::FULL, &[])?;
                if self.sat_literal(data.arguments.get(2).unwrap(), true, ScopeId::FULL, &[])?
                    != then
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                then
            }
            Operator::Not if data.arguments.len() == 1 => {
                self.sat_literal(data.arguments.get(0).unwrap(), false, ScopeId::FULL, &[])?
            }
            Operator::Equal | Operator::Distinct if data.arguments.len() == 2 => {
                let left = data.arguments.get(0).unwrap();
                let right = data.arguments.get(1).unwrap();
                if self.term_data(left).map(|data| data.sort) == Some(self.snapshot.bool_sort()) {
                    return Err(CertificateError::InvalidDefinition);
                }
                self.sat_literal(
                    self.sat_equality_term(left, right)?,
                    data.operator == Operator::Equal,
                    ScopeId::FULL,
                    &[],
                )?
            }
            _ => return Err(CertificateError::InvalidDefinition),
        };
        if expected != literal {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::SatAlias(term, literal),
        ))
    }

    fn sat_junction_arguments(&self, term: TermRef) -> Result<TermArguments<'_>, CertificateError> {
        let root = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        let operator = root.operator;
        if !matches!(operator, Operator::And | Operator::Or) {
            return Err(CertificateError::InvalidDefinition);
        }
        let Some(first_unbound) = root
            .arguments
            .iter()
            .position(|child| !self.sat_variables.contains_key(&child))
        else {
            return Ok(root.arguments);
        };
        let mut scratch = self.junction_scratch.borrow_mut();
        let JunctionScratch {
            pending,
            expanded,
            epoch,
            arguments,
        } = &mut *scratch;
        pending.clear();
        *epoch = epoch.wrapping_add(1);
        if *epoch == 0 {
            *expanded = TermCache::default();
        }
        arguments.clear();
        let mut current = term;
        let mut data = root;
        loop {
            if data.operator != operator
                || data.sort != self.snapshot.bool_sort()
                || data.arguments.len() < 2
            {
                return Err(CertificateError::InvalidDefinition);
            }
            for (index, child) in data.arguments.iter().enumerate() {
                let child_data = self.term_data(child).ok_or(CertificateError::UnknownTerm)?;
                if child_data.sort != data.sort {
                    return Err(CertificateError::InvalidDefinition);
                }
                if child_data.operator == operator
                    && if current == term && index <= first_unbound {
                        index == first_unbound
                    } else {
                        !self.sat_variables.contains_key(&child)
                    }
                {
                    if expanded.get(child, self.snapshot.term_table()) == Some(*epoch) {
                        return Err(CertificateError::InvalidDefinition);
                    }
                    expanded.insert(child, self.snapshot.term_table(), *epoch);
                    pending.push(child);
                } else {
                    arguments.push(child);
                }
            }
            let Some(next) = pending.pop() else {
                break;
            };
            current = next;
            data = self
                .term_data(current)
                .ok_or(CertificateError::UnknownTerm)?;
        }
        Ok(TermArguments::Scratch(RefMut::map(scratch, |scratch| {
            &mut scratch.arguments
        })))
    }

    fn sat_truth(&self) -> Result<SatLiteral, CertificateError> {
        let literal = SatLiteral {
            variable: 0,
            positive: true,
        };
        let Some(&(term, _)) = self.sat_bindings.first() else {
            return Err(CertificateError::InvalidDefinition);
        };
        if !self.sat_truth_established
            || self.term_data(term).map(|data| data.operator) != Some(Operator::BoolConst(true))
        {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(literal)
    }

    fn same_sat_term(&self, left: TermRef, right: TermRef) -> Result<bool, CertificateError> {
        let left_data = self.term_data(left).ok_or(CertificateError::UnknownTerm)?;
        let right_data = self.term_data(right).ok_or(CertificateError::UnknownTerm)?;
        if left_data.sort != right_data.sort {
            return Ok(false);
        }
        if left == right {
            return Ok(true);
        }
        Ok(self.sat_semantic_identity(left)? == self.sat_semantic_identity(right)?)
    }

    fn sat_semantic_identity(&self, root: TermRef) -> Result<usize, CertificateError> {
        let mut semantic = self.semantic_terms.borrow_mut();
        if let Some(identity) = semantic.terms.get(root, self.snapshot.term_table()) {
            return Ok(identity);
        }
        let table = self.snapshot.term_table();
        let mut scratch = self.semantic_scratch.borrow_mut();
        scratch.reset();
        scratch.pending.push((root, false));
        while let Some((term, finish)) = scratch.pending.pop() {
            if scratch.get(term, table).is_some() {
                continue;
            }
            if let Some(identity) = semantic.terms.get(term, self.snapshot.term_table()) {
                scratch.insert(term, table, (identity, true));
                continue;
            }
            let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
            let arguments = data.arguments;
            let selected =
                if data.operator == Operator::Ite && data.sort != self.snapshot.bool_sort() {
                    if arguments.len() != 3 {
                        return Err(CertificateError::InvalidDefinition);
                    }
                    match self.sat_variables.get(&arguments.get(0).unwrap()) {
                        Some(condition) if condition.variable == 0 => {
                            self.sat_truth()?;
                            Some(
                                arguments
                                    .get(if condition.positive { 1 } else { 2 })
                                    .unwrap(),
                            )
                        }
                        _ => None,
                    }
                } else {
                    None
                };
            if !finish {
                scratch.pending.push((term, true));
                if let Some(branch) = selected {
                    scratch.pending.push((branch, false));
                } else if data.sort != self.snapshot.bool_sort() {
                    match data.operator {
                        Operator::Apply(_) => scratch.pending.extend(
                            (0..arguments.len())
                                .rev()
                                .map(|index| (arguments.get(index).unwrap(), false)),
                        ),
                        Operator::Ite => scratch.pending.extend(
                            (1..arguments.len())
                                .rev()
                                .map(|index| (arguments.get(index).unwrap(), false)),
                        ),
                        _ => {}
                    }
                }
                continue;
            }
            let get = |argument| {
                scratch
                    .get(argument, table)
                    .ok_or(CertificateError::InvalidDefinition)
            };
            let (identity, stable) = if data.sort == self.snapshot.bool_sort() {
                match self.sat_variables.get(&term) {
                    Some(literal) => (
                        semantic.intern(SemanticTerm::Boolean(literal.variable, literal.positive)),
                        true,
                    ),
                    None => (semantic.intern(SemanticTerm::Exact(term)), false),
                }
            } else if let Some(branch) = selected {
                get(branch)?
            } else {
                match data.operator {
                    Operator::Apply(_) => {
                        let mut stable = true;
                        let children = arguments
                            .iter()
                            .map(|argument| {
                                let (identity, child_stable) = get(argument)?;
                                stable &= child_stable;
                                Ok(identity)
                            })
                            .collect::<Result<Box<[_]>, CertificateError>>()?;
                        let key = SemanticTerm::Application(data.sort, data.operator, children);
                        (semantic.intern(key), stable)
                    }
                    Operator::Ite => {
                        let then = get(arguments.get(1).unwrap())?;
                        let otherwise = get(arguments.get(2).unwrap())?;
                        if then.0 == otherwise.0 {
                            (then.0, then.1 && otherwise.1)
                        } else {
                            (
                                semantic.intern(SemanticTerm::Exact(term)),
                                then.1
                                    && otherwise.1
                                    && self.sat_variables.contains_key(&arguments.get(0).unwrap()),
                            )
                        }
                    }
                    _ => (semantic.intern(SemanticTerm::Exact(term)), true),
                }
            };
            scratch.insert(term, table, (identity, stable));
            if stable {
                semantic
                    .terms
                    .insert(term, self.snapshot.term_table(), identity);
            }
        }
        scratch
            .get(root, table)
            .map(|(identity, _)| identity)
            .ok_or(CertificateError::InvalidDefinition)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_sat_default_encoding(
        &mut self,
        term: TermRef,
        literal: SatLiteral,
        direction: DefinitionDirection,
        auxiliaries: &[(u32, TermRef)],
        clauses: &[SatClause],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        self.ensure_lowered_definition_polarities(None)
            .expect("uncontrolled checking cannot stop");
        let required = match term {
            TermRef::Original(original) => self
                .snapshot
                .term_table()
                .find(original)
                .and_then(|id| {
                    self.lowered_definition_polarities
                        .as_ref()?
                        .get(id as usize)
                        .copied()
                })
                .unwrap_or(POLARITY_BOTH),
            TermRef::Fresh(_) => POLARITY_BOTH,
        };
        if self.sat_variables.contains_key(&term)
            || (direction == DefinitionDirection::Forward && required & POLARITY_NEGATIVE != 0)
            || (direction == DefinitionDirection::Reverse && required & POLARITY_POSITIVE != 0)
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if data.sort != self.snapshot.bool_sort() {
            return Err(CertificateError::InvalidDefinition);
        }
        let args = if matches!(data.operator, Operator::And | Operator::Or) {
            self.sat_junction_arguments(term)?
        } else {
            data.arguments
        };
        let mut check = DefaultEncodingCheck {
            checker: self,
            scope,
            truth: self.sat_truth()?,
            auxiliaries,
            used: 0,
            clauses,
            next_clause: 0,
        };
        let boolean_args = args
            .iter()
            .all(|arg| self.term_sort(arg) == Some(self.snapshot.bool_sort()));
        let mut operands = self.encoding_operands.borrow_mut();
        operands.clear();
        let expected = match data.operator {
            Operator::BoolConst(value) if args.len() == 0 => {
                if value {
                    check.truth
                } else {
                    sat_negate(check.truth)
                }
            }
            Operator::Not if args.len() == 1 && boolean_args => {
                self.sat_literal(args.get(0).unwrap(), false, scope, &[])?
            }
            Operator::And | Operator::Or if args.len() >= 2 && boolean_args => {
                for arg in args.iter() {
                    operands.push(self.sat_literal(arg, true, scope, &[])?);
                }
                if data.operator == Operator::Or {
                    operands
                        .iter_mut()
                        .for_each(|literal| *literal = sat_negate(*literal));
                    sat_negate(check.and(&mut operands, sat_flip_direction(direction))?)
                } else {
                    check.and(&mut operands, direction)?
                }
            }
            Operator::Implies if args.len() >= 2 && boolean_args => {
                for arg in args.iter() {
                    operands.push(self.sat_literal(arg, true, scope, &[])?);
                }
                let last = operands.last_mut().unwrap();
                *last = sat_negate(*last);
                sat_negate(check.and(&mut operands, sat_flip_direction(direction))?)
            }
            Operator::Xor if args.len() >= 2 && boolean_args => {
                let mut left = self.sat_literal(args.get(0).unwrap(), true, scope, &[])?;
                for arg in args.iter().skip(1) {
                    left = check.xor(left, self.sat_literal(arg, true, scope, &[])?)?;
                }
                left
            }
            Operator::Equal if args.len() >= 2 && boolean_args => {
                let equalities = &mut *operands;
                let mut left = self.sat_literal(args.get(0).unwrap(), true, scope, &[])?;
                for arg in args.iter().skip(1) {
                    let right = self.sat_literal(arg, true, scope, &[])?;
                    equalities.push(sat_negate(check.xor(left, right)?));
                    left = right;
                }
                check.and(equalities, direction)?
            }
            Operator::Distinct if args.len() >= 2 && boolean_args => {
                if args.len() > 2 {
                    sat_negate(check.truth)
                } else {
                    check.xor(
                        self.sat_literal(args.get(0).unwrap(), true, scope, &[])?,
                        self.sat_literal(args.get(1).unwrap(), true, scope, &[])?,
                    )?
                }
            }
            Operator::Equal | Operator::Distinct if args.len() >= 2 && !boolean_args => {
                let sort = self
                    .term_sort(args.get(0).unwrap())
                    .ok_or(CertificateError::UnknownTerm)?;
                if sort == self.snapshot.bool_sort()
                    || args.iter().any(|arg| self.term_sort(arg) != Some(sort))
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                if args.len() == 2 {
                    self.sat_literal(
                        self.sat_equality_term(args.get(0).unwrap(), args.get(1).unwrap())?,
                        data.operator == Operator::Equal,
                        scope,
                        &[],
                    )?
                } else {
                    let equalities = &mut *operands;
                    let mut equality = |left, right| -> Result<(), CertificateError> {
                        equalities.push(self.sat_literal(
                            self.sat_equality_term(left, right)?,
                            data.operator == Operator::Equal,
                            scope,
                            &[],
                        )?);
                        Ok(())
                    };
                    if data.operator == Operator::Equal {
                        for index in 1..args.len() {
                            equality(args.get(index - 1).unwrap(), args.get(index).unwrap())?;
                        }
                    } else {
                        for (index, left) in args.iter().enumerate() {
                            for right in args.iter().skip(index + 1) {
                                equality(left, right)?;
                            }
                        }
                    }
                    check.and(equalities, direction)?
                }
            }
            Operator::Ite if args.len() == 3 && boolean_args => check.ite(
                self.sat_literal(args.get(0).unwrap(), true, scope, &[])?,
                self.sat_literal(args.get(1).unwrap(), true, scope, &[])?,
                self.sat_literal(args.get(2).unwrap(), true, scope, &[])?,
                direction,
            )?,
            _ => return Err(CertificateError::InvalidDefinition),
        };
        if expected != literal
            || check.used != auxiliaries.len()
            || check.next_clause != clauses.len()
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let mut checked = CheckedStep::empty(
            ClauseValidity::Scope(scope),
            Introduced::SatDefaultAlias(
                term,
                literal,
                auxiliaries.iter().map(|&(variable, _)| variable).collect(),
            ),
        );
        checked.clauses = self.sat_clauses(clauses, &[])?;
        Ok(checked)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_sat_definition(
        &mut self,
        variable: u32,
        term: TermRef,
        direction: DefinitionDirection,
        auxiliaries: &[(u32, TermRef)],
        clauses: &[SatClause],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        if matches!(term, TermRef::Original(_)) {
            self.ensure_definition_polarities(None)
                .expect("uncontrolled checking cannot stop");
        }
        let required = match term {
            TermRef::Original(original) => self
                .snapshot
                .term_table()
                .find(original)
                .and_then(|id| {
                    self.definition_polarities
                        .as_ref()?
                        .get(id as usize)
                        .copied()
                })
                .unwrap_or(POLARITY_BOTH),
            TermRef::Fresh(_) => POLARITY_BOTH,
        };
        if (direction == DefinitionDirection::Forward && required & POLARITY_NEGATIVE != 0)
            || (direction == DefinitionDirection::Reverse && required & POLARITY_POSITIVE != 0)
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if data.sort != self.snapshot.bool_sort() {
            return Err(CertificateError::InvalidDefinition);
        }
        let args = if matches!(data.operator, Operator::And | Operator::Or) {
            self.sat_junction_arguments(term)?
                .iter()
                .collect::<Vec<_>>()
        } else {
            data.arguments.iter().collect::<Vec<_>>()
        };
        let boolean_args = args
            .iter()
            .all(|&arg| self.term_data(arg).is_some_and(|a| a.sort == data.sort));
        let mut bindings = vec![(variable, term, scope)];
        bindings.extend(
            auxiliaries
                .iter()
                .map(|&(variable, term)| (variable, term, scope)),
        );
        self.scope(scope)?;
        let mut variables = BTreeSet::new();
        for &(variable, term, _) in &bindings {
            if self
                .sat_bindings
                .get(variable as usize)
                .map(|(bound, _)| *bound)
                != Some(term)
                || !variables.insert(variable)
            {
                return Err(CertificateError::InvalidDefinition);
            }
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        let definition = term;
        let atom = |term| term;
        let mut forward = Vec::<Vec<(TermRef, bool)>>::new();
        let mut reverse = Vec::<Vec<(TermRef, bool)>>::new();
        let mut prefix = Vec::<Vec<(TermRef, bool)>>::new();
        let mut auxiliary_count = 0;
        match data.operator {
            Operator::BoolConst(value) if args.is_empty() => {
                if value {
                    reverse.push(vec![(definition, true)]);
                } else {
                    forward.push(vec![(definition, false)]);
                }
            }
            Operator::Not if args.len() == 1 && boolean_args => {
                forward.push(vec![(definition, false), (atom(args[0]), false)]);
                reverse.push(vec![(definition, true), (atom(args[0]), true)]);
            }
            Operator::And | Operator::Or if args.len() >= 2 && boolean_args => {
                let and = data.operator == Operator::And;
                if and {
                    sat_and_clauses(
                        definition,
                        args.iter().map(|&a| (atom(a), true)),
                        &mut forward,
                        &mut reverse,
                    );
                } else {
                    forward.push(
                        std::iter::once((definition, false))
                            .chain(args.iter().map(|&a| (atom(a), true)))
                            .collect(),
                    );
                    reverse.extend(
                        args.iter()
                            .map(|&a| vec![(definition, true), (atom(a), false)]),
                    );
                }
            }
            Operator::Implies if args.len() >= 2 && boolean_args => {
                let last = args.len() - 1;
                forward.push(
                    std::iter::once((definition, false))
                        .chain(args.iter().enumerate().map(|(i, &a)| (atom(a), i == last)))
                        .collect(),
                );
                reverse.extend(
                    args.iter()
                        .enumerate()
                        .map(|(i, &a)| vec![(definition, true), (atom(a), i != last)]),
                );
            }
            Operator::Xor if args.len() >= 2 && boolean_args => {
                auxiliary_count = args.len() - 2;
                let mut left = atom(args[0]);
                for (index, &arg) in args[1..].iter().enumerate() {
                    let result = if index == args.len() - 2 {
                        definition
                    } else {
                        auxiliaries
                            .get(index)
                            .ok_or(CertificateError::InvalidDefinition)?
                            .1
                    };
                    if result != definition {
                        self.require_sat_binary_term(result, Operator::Xor, left, arg)?;
                    }
                    let (f, r) = sat_binary_clauses(result, left, atom(arg), false);
                    if result == definition {
                        forward = f;
                        reverse = r;
                    } else {
                        prefix.extend(f);
                        prefix.extend(r);
                    }
                    left = result;
                }
            }
            Operator::Equal if args.len() >= 2 && boolean_args => {
                if args.len() == 2 {
                    (forward, reverse) =
                        sat_binary_clauses(definition, atom(args[0]), atom(args[1]), true);
                } else {
                    auxiliary_count = args.len() - 1;
                    for (index, pair) in args.windows(2).enumerate() {
                        let result = auxiliaries
                            .get(index)
                            .ok_or(CertificateError::InvalidDefinition)?
                            .1;
                        self.require_sat_binary_term(result, Operator::Equal, pair[0], pair[1])?;
                        let (f, r) = sat_binary_clauses(result, atom(pair[0]), atom(pair[1]), true);
                        prefix.extend(f);
                        prefix.extend(r);
                    }
                    sat_and_clauses(
                        definition,
                        (0..auxiliary_count).map(|i| (auxiliaries[i].1, true)),
                        &mut forward,
                        &mut reverse,
                    );
                }
            }
            Operator::Distinct if args.len() >= 2 && boolean_args => {
                if args.len() > 2 {
                    forward.push(vec![(definition, false)]);
                } else {
                    (forward, reverse) =
                        sat_binary_clauses(definition, atom(args[0]), atom(args[1]), false);
                }
            }
            Operator::Equal | Operator::Distinct if args.len() >= 2 && !boolean_args => {
                let sort = self
                    .term_data(args[0])
                    .ok_or(CertificateError::UnknownTerm)?
                    .sort;
                if sort == self.snapshot.bool_sort()
                    || args
                        .iter()
                        .any(|&a| self.term_data(a).map(|d| d.sort) != Some(sort))
                {
                    return Err(CertificateError::InvalidDefinition);
                }
                let mut operands = Vec::new();
                if data.operator == Operator::Equal {
                    for pair in args.windows(2) {
                        operands.push((self.sat_equality_term(pair[0], pair[1])?, true));
                    }
                } else {
                    for (i, &left) in args.iter().enumerate() {
                        for &right in &args[i + 1..] {
                            operands.push((self.sat_equality_term(left, right)?, false));
                        }
                    }
                }
                sat_and_clauses(definition, operands, &mut forward, &mut reverse);
            }
            Operator::Ite if args.len() == 3 && boolean_args => {
                forward.push(vec![
                    (definition, false),
                    (atom(args[0]), false),
                    (atom(args[1]), true),
                ]);
                forward.push(vec![
                    (definition, false),
                    (atom(args[0]), true),
                    (atom(args[2]), true),
                ]);
                reverse.push(vec![
                    (definition, true),
                    (atom(args[0]), false),
                    (atom(args[1]), false),
                ]);
                reverse.push(vec![
                    (definition, true),
                    (atom(args[0]), true),
                    (atom(args[2]), false),
                ]);
            }
            _ => return Err(CertificateError::InvalidDefinition),
        }
        if auxiliary_count != auxiliaries.len() {
            return Err(CertificateError::InvalidDefinition);
        }
        if direction != DefinitionDirection::Reverse {
            prefix.extend(forward);
        }
        if direction != DefinitionDirection::Forward {
            prefix.extend(reverse);
        }
        let expected = prefix
            .into_iter()
            .map(|clause| {
                clause
                    .into_iter()
                    .map(|(atom, sign)| self.sat_literal(atom, sign, scope, &bindings))
                    .collect::<Result<Vec<_>, _>>()
                    .map(Vec::into_boxed_slice)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if expected.as_slice() != clauses {
            return Err(CertificateError::InvalidDefinition);
        }
        checked.clauses = self.sat_clauses(clauses, &bindings)?;
        Ok(checked)
    }

    fn check_sat_term_ite(
        &self,
        term: TermRef,
        clauses: &[SatClause],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if data.operator != Operator::Ite
            || data.sort == self.snapshot.bool_sort()
            || data.arguments.len() != 3
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let condition = data.arguments.get(0).unwrap();
        let then = data.arguments.get(1).unwrap();
        let otherwise = data.arguments.get(2).unwrap();
        if self.term_data(condition).map(|d| d.sort) != Some(self.snapshot.bool_sort())
            || self.term_data(then).map(|d| d.sort) != Some(data.sort)
            || self.term_data(otherwise).map(|d| d.sort) != Some(data.sort)
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let expected = vec![
            vec![
                self.sat_literal(condition, false, scope, &[])?,
                self.sat_literal(self.sat_equality_term(term, then)?, true, scope, &[])?,
            ]
            .into_boxed_slice(),
            vec![
                self.sat_literal(condition, true, scope, &[])?,
                self.sat_literal(self.sat_equality_term(term, otherwise)?, true, scope, &[])?,
            ]
            .into_boxed_slice(),
        ];
        if expected.as_slice() != clauses {
            return Err(CertificateError::InvalidDefinition);
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        checked.clauses = self.sat_clauses(clauses, &[])?;
        Ok(checked)
    }

    fn require_sat_binary_term(
        &self,
        term: TermRef,
        operator: Operator,
        left: TermRef,
        right: TermRef,
    ) -> Result<(), CertificateError> {
        let TermRef::Fresh(_) = term else {
            return Err(CertificateError::InvalidDefinition);
        };
        let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
        if data.operator != operator
            || data.sort != self.snapshot.bool_sort()
            || data.arguments.len() != 2
            || data.arguments.get(0) != Some(left)
            || data.arguments.get(1) != Some(right)
        {
            return Err(CertificateError::InvalidDefinition);
        }
        Ok(())
    }

    fn check_sat_proxy(
        &self,
        variable: u32,
        term: TermRef,
        source: SatLiteral,
        clauses: &[SatClause],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        let expected_source = self.sat_literal(term, true, scope, &[])?;
        if source != expected_source
            || self
                .sat_bindings
                .get(variable as usize)
                .map(|(bound, _)| *bound)
                != Some(term)
            || variable == source.variable
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let expected = vec![
            vec![
                SatLiteral {
                    variable,
                    positive: false,
                },
                source,
            ]
            .into_boxed_slice(),
            vec![
                SatLiteral {
                    variable,
                    positive: true,
                },
                SatLiteral {
                    variable: source.variable,
                    positive: !source.positive,
                },
            ]
            .into_boxed_slice(),
        ];
        if expected.as_slice() != clauses {
            return Err(CertificateError::InvalidDefinition);
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        checked.clauses = self.sat_clauses(clauses, &[(variable, term, scope)])?;
        Ok(checked)
    }

    fn sat_clauses(
        &self,
        clauses: &[SatClause],
        pending: &[(u32, TermRef, ScopeId)],
    ) -> Result<Box<[Clause]>, CertificateError> {
        #[cfg(test)]
        let expected = self.sat_clauses_reference(clauses, pending);
        let result = self.sat_clauses_current(clauses, pending);
        #[cfg(test)]
        assert_eq!(
            result,
            expected.map(|clauses| {
                if self.lrat.is_some() || clauses.len() == 1 && clauses[0].is_empty() {
                    clauses
                } else {
                    Box::new([])
                }
            })
        );
        result
    }

    fn sat_clauses_current(
        &self,
        clauses: &[SatClause],
        pending: &[(u32, TermRef, ScopeId)],
    ) -> Result<Box<[Clause]>, CertificateError> {
        let bound = |literal: &SatLiteral| {
            pending
                .iter()
                .find(|(variable, _, _)| *variable == literal.variable)
                .map(|(_, term, _)| *term)
                .or_else(|| {
                    self.sat_bindings
                        .get(literal.variable as usize)
                        .map(|(term, _)| *term)
                })
                .ok_or(CertificateError::InvalidDefinition)
        };
        if self.lrat.is_none() && !(clauses.len() == 1 && clauses[0].is_empty()) {
            for clause in clauses {
                for literal in clause {
                    bound(literal)?;
                }
            }
            return Ok(Box::new([]));
        }
        clauses
            .iter()
            .map(|clause| {
                clause
                    .iter()
                    .map(|literal| {
                        let _term = bound(literal)?;
                        Ok(Literal {
                            atom: AtomRef::SatVariable(literal.variable),
                            positive: literal.positive,
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()
                    .map(Vec::into_boxed_slice)
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Vec::into_boxed_slice)
    }

    fn check_sat_root(
        &self,
        occurrence: InputOccurrence,
        clause: &[SatLiteral],
    ) -> Result<CheckedStep, CertificateError> {
        let (term, mut checked) = self.check_occurrence(occurrence)?;
        let expected = self.sat_literal(term, true, ScopeId::FULL, &[])?;
        if clause != [expected] {
            return Err(CertificateError::InvalidOriginalRoot);
        }
        checked.clauses = self.sat_clauses(&[clause.to_vec().into_boxed_slice()], &[])?;
        Ok(checked)
    }

    fn check_sat_root_lowering(
        &mut self,
        occurrence: InputOccurrence,
        clauses: &[SatClause],
    ) -> Result<CheckedStep, CertificateError> {
        let InputOccurrence::Assertion(_) = occurrence else {
            return Err(CertificateError::InvalidOriginalRoot);
        };
        let (root, mut checked) = self.check_occurrence(occurrence)?;
        let mut emitted = clauses.iter();
        if !self.check_bound_disjunction_root(root, &mut emitted)? {
            self.check_root_facts(root, &mut emitted)?;
        }
        if emitted.next().is_some() {
            return Err(CertificateError::InvalidOriginalRoot);
        }
        if self.lrat.is_none() {
            checked.clauses = self.sat_clauses(clauses, &[])?;
            return Ok(checked);
        }
        checked.prepared = Some(self.prepare_sat_clauses(clauses)?);
        Ok(checked)
    }

    /// The LRAT checker's packing of `clauses` over bound SAT variables, which is that of their
    /// [`Self::sat_clauses`] without building those.
    fn prepare_sat_clauses(
        &mut self,
        clauses: &[SatClause],
    ) -> Result<PreparedClauses, CertificateError> {
        #[cfg(test)]
        let expected = self.sat_clauses(clauses, &[]);
        let bound = clauses
            .iter()
            .flat_map(|clause| clause.iter())
            .all(|literal| self.sat_bindings.get(literal.variable as usize).is_some());
        if !bound {
            return Err(CertificateError::InvalidDefinition);
        }
        let lrat = self
            .lrat
            .as_mut()
            .expect("prepared clauses need the LRAT checker");
        let prepared = lrat.prepare_sat_clauses(clauses);
        #[cfg(test)]
        assert_eq!(
            prepared
                .as_ref()
                .ok()
                .map(|prepared| lrat.literals_for_test(prepared)),
            expected
                .and_then(|clauses| lrat.prepare_clauses(&clauses))
                .ok()
                .map(|prepared| lrat.literals_for_test(&prepared))
        );
        prepared
    }

    /// Checks the clauses `emitted` lowers `root` to, by the general walk over its facts.
    fn check_root_facts(
        &self,
        root: TermRef,
        emitted: &mut std::slice::Iter<'_, SatClause>,
    ) -> Result<(), CertificateError> {
        let mut operands = self.encoding_operands.borrow_mut();
        let mut facts = self.root_facts.borrow_mut();
        facts.clear();
        facts.push((root, true));
        while let Some((term, positive)) = facts.pop() {
            let data = self.term_data(term).ok_or(CertificateError::UnknownTerm)?;
            let args = data.arguments;
            let literal = |term, sign| self.sat_literal(term, sign, ScopeId::FULL, &[]);
            match data.operator {
                Operator::Not => facts.push((args.get(0).unwrap(), !positive)),
                Operator::And if positive => facts.extend(args.iter().map(|arg| (arg, true))),
                Operator::Or if !positive => facts.extend(args.iter().map(|arg| (arg, false))),
                Operator::Implies if !positive => {
                    let last = args
                        .len()
                        .checked_sub(1)
                        .ok_or(CertificateError::InvalidOriginalRoot)?;
                    facts.extend(args.iter().take(last).map(|arg| (arg, true)));
                    facts.push((args.get(last).unwrap(), false));
                }
                Operator::BoolConst(value) => {
                    if value != positive {
                        check_sat_root_clause(emitted, std::iter::empty())?;
                    }
                }
                Operator::And | Operator::Or => {
                    check_sat_root_clause(
                        emitted,
                        self.sat_junction_arguments(term)?
                            .iter()
                            .map(|arg| literal(arg, positive)),
                    )?;
                }
                Operator::Implies => {
                    let last = args.len() - 1;
                    check_sat_root_clause(
                        emitted,
                        args.iter()
                            .enumerate()
                            .map(|(i, arg)| literal(arg, i == last)),
                    )?;
                }
                Operator::Equal | Operator::Distinct
                    if self
                        .term_data(args.get(0).unwrap())
                        .is_some_and(|arg| arg.sort != self.snapshot.bool_sort()) =>
                {
                    operands.clear();
                    let mut pair = |left, right| -> Result<(), CertificateError> {
                        let eq = literal(
                            self.sat_equality_term(left, right)?,
                            data.operator == Operator::Equal,
                        )?;
                        if positive {
                            check_sat_root_clause(emitted, [Ok(eq)])?;
                        } else {
                            operands.push(SatLiteral {
                                positive: !eq.positive,
                                ..eq
                            });
                        }
                        Ok(())
                    };
                    if data.operator == Operator::Equal {
                        for index in 1..args.len() {
                            pair(args.get(index - 1).unwrap(), args.get(index).unwrap())?;
                        }
                    } else {
                        for (i, left) in args.iter().enumerate() {
                            for right in args.iter().skip(i + 1) {
                                pair(left, right)?;
                            }
                        }
                    }
                    if !positive {
                        check_sat_root_clause(emitted, operands.iter().copied().map(Ok))?;
                    }
                }
                _ => check_sat_root_clause(emitted, [literal(term, positive)])?,
            }
        }
        Ok(())
    }

    /// Checks the next clause of `emitted` when `root` is a disjunction whose arguments are all
    /// bound SAT terms, the shape `sat_junction_arguments` returns unexpanded and the general walk
    /// lowers to one clause of their bound literals. Returns false, consuming nothing, for any
    /// other root. The arguments of an original term are original terms, which always have a sort.
    fn check_bound_disjunction_root(
        &self,
        root: TermRef,
        emitted: &mut std::slice::Iter<'_, SatClause>,
    ) -> Result<bool, CertificateError> {
        let data = self.term_data(root).ok_or(CertificateError::UnknownTerm)?;
        if data.operator != Operator::Or {
            return Ok(false);
        }
        let mut literals = self.encoding_operands.borrow_mut();
        literals.clear();
        for argument in data.arguments.iter() {
            match self.sat_variables.get(&argument) {
                Some(&literal) => literals.push(literal),
                None => return Ok(false),
            }
        }
        let scoped = |literal: &SatLiteral| self.scope(ScopeId::FULL).map(|_| *literal);
        check_sat_root_clause(emitted, literals.iter().map(scoped))?;
        Ok(true)
    }

    fn check_original_root(
        &self,
        occurrence: InputOccurrence,
        term: TermRef,
    ) -> Result<CheckedStep, CertificateError> {
        let TermRef::Original(_) = term else {
            return Err(CertificateError::InvalidOriginalRoot);
        };
        let (input, mut checked) = self.check_occurrence(occurrence)?;
        if input != term {
            return Err(CertificateError::InvalidOriginalRoot);
        }
        if self.lrat.is_some() {
            checked.clauses = vec![vec![Literal::positive(AtomRef::Term(term))].into_boxed_slice()]
                .into_boxed_slice();
        }
        Ok(checked)
    }

    /// The input term of `occurrence` and its original-root step, without the root clause that the
    /// SAT root rules replace with their own clauses.
    fn check_occurrence(
        &self,
        occurrence: InputOccurrence,
    ) -> Result<(TermRef, CheckedStep), CertificateError> {
        let (term, member) = self
            .input_member(occurrence)
            .ok_or(CertificateError::InvalidOriginalRoot)?;
        let term = TermRef::Original(term);
        let mut checked = CheckedStep::empty(ClauseValidity::Occurrence(member), Introduced::None);
        checked.formula = Some(term);
        Ok((term, checked))
    }

    /// The input term of `occurrence` and its scope member, from one lookup of a positional binding.
    fn input_member(&self, occurrence: InputOccurrence) -> Option<(Term, ScopeMemberId)> {
        match occurrence {
            InputOccurrence::Assertion(id) if self.positional_members => self
                .positional_assertion(id)
                .map(|(position, term)| (term, ScopeMemberId::new(position))),
            _ => Some((
                self.binding.input_term(occurrence)?,
                self.occurrence_member(occurrence)?,
            )),
        }
    }

    /// The position and term of assertion `id` in a positional binding.
    fn positional_assertion(&self, id: AssertionId) -> Option<(usize, Term)> {
        let found = self.binding.assertion_near(id, self.next_assertion.get());
        if let Some((position, _)) = found {
            self.next_assertion.set(position + 1);
        }
        found
    }

    /// The scope member of `occurrence`: its position among the bound assertions, then the bound
    /// assumptions.
    fn occurrence_member(&self, occurrence: InputOccurrence) -> Option<ScopeMemberId> {
        if !self.positional_members {
            return self.occurrence_members.get(&occurrence).copied();
        }
        match occurrence {
            InputOccurrence::Assertion(id) => self
                .positional_assertion(id)
                .map(|(position, _)| ScopeMemberId::new(position)),
            InputOccurrence::Assumption(ordinal) => self
                .binding
                .assumption(ordinal)
                .map(|_| ScopeMemberId::new(self.binding.assertion_count() + ordinal as usize)),
        }
    }

    fn check_fresh_term(
        &self,
        id: FreshTermId,
        sort: Sort,
        operator: Operator,
        arguments: &[TermRef],
    ) -> Result<CheckedStep, CertificateError> {
        if id.index() != self.next_fresh_term {
            return Err(CertificateError::FreshTermOutOfOrder {
                expected: self.next_fresh_term,
                actual: id.index(),
            });
        }
        let argument_sorts = arguments
            .iter()
            .map(|&argument| {
                self.term_data(argument)
                    .map(|data| data.sort)
                    .ok_or(CertificateError::UnknownTerm)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if !self.valid_term_shape(operator, sort, &argument_sorts) {
            return Err(CertificateError::InvalidFreshTerm);
        }
        let term = CheckedTerm {
            operator,
            sort,
            arguments: arguments.to_vec().into_boxed_slice(),
        };
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::FreshTermData(id, term),
        ))
    }

    fn valid_term_shape(&self, operator: Operator, sort: Sort, arguments: &[Sort]) -> bool {
        let bool_sort = self.snapshot.bool_sort();
        match operator {
            Operator::BitVector(_) => false,
            Operator::BoolConst(_) => arguments.is_empty() && sort == bool_sort,
            Operator::Apply(declaration) => self
                .snapshot
                .declaration(declaration)
                .is_some_and(|view| view.arguments == arguments && view.result == sort),
            Operator::Equal => {
                arguments.len() == 2 && arguments[0] == arguments[1] && sort == bool_sort
            }
            Operator::Distinct => {
                arguments.len() >= 2
                    && arguments.windows(2).all(|pair| pair[0] == pair[1])
                    && sort == bool_sort
            }
            Operator::Not => arguments == [bool_sort] && sort == bool_sort,
            Operator::And | Operator::Or => {
                arguments.len() >= 2
                    && arguments.iter().all(|&argument| argument == bool_sort)
                    && sort == bool_sort
            }
            Operator::Implies | Operator::Xor => {
                arguments == [bool_sort, bool_sort] && sort == bool_sort
            }
            Operator::Ite => {
                arguments.len() == 3
                    && arguments[0] == bool_sort
                    && arguments[1] == arguments[2]
                    && sort == arguments[1]
            }
        }
    }

    fn check_definition(
        &self,
        defined: FreshAtomId,
        term: TermRef,
        direction: DefinitionDirection,
        clauses: &[Clause],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        if defined.index() != self.next_fresh_atom {
            return Err(CertificateError::FreshAtomOutOfOrder {
                expected: self.next_fresh_atom,
                actual: defined.index(),
            });
        }
        let expected = self
            .definition_clauses(defined, term, direction)
            .ok_or(CertificateError::InvalidDefinition)?;
        if expected.as_slice() != clauses {
            return Err(CertificateError::InvalidDefinition);
        }
        let mut checked =
            CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::FreshAtom(defined));
        if self.lrat.is_some() {
            checked.clauses = clauses.to_vec().into_boxed_slice();
        }
        Ok(checked)
    }

    fn definition_clauses(
        &self,
        defined: FreshAtomId,
        term: TermRef,
        direction: DefinitionDirection,
    ) -> Option<Vec<Clause>> {
        let data = self.term_data(term)?;
        if data.sort != self.snapshot.bool_sort() {
            return None;
        }
        let arguments = data.arguments.iter().collect::<Vec<_>>();
        if arguments
            .iter()
            .any(|&argument| self.term_data(argument).map(|data| data.sort) != Some(data.sort))
        {
            return None;
        }
        let definition = AtomRef::Fresh(defined);
        let atom = |term| AtomRef::Term(term);
        let clause = |literals: Vec<Literal>| literals.into_boxed_slice();
        let mut forward = Vec::new();
        let mut reverse = Vec::new();
        match data.operator {
            Operator::BoolConst(value) if arguments.is_empty() => {
                let literal = if value {
                    Literal::positive(definition)
                } else {
                    Literal::negative(definition)
                };
                if value {
                    reverse.push(clause(vec![literal]));
                } else {
                    forward.push(clause(vec![literal]));
                }
            }
            Operator::Not if arguments.len() == 1 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                ]));
            }
            Operator::And if arguments.len() >= 2 => {
                for &argument in &arguments {
                    forward.push(clause(vec![
                        Literal::negative(definition),
                        Literal::positive(atom(argument)),
                    ]));
                }
                let mut literals = Vec::with_capacity(arguments.len() + 1);
                literals.push(Literal::positive(definition));
                literals.extend(
                    arguments
                        .iter()
                        .map(|&argument| Literal::negative(atom(argument))),
                );
                reverse.push(clause(literals));
            }
            Operator::Or if arguments.len() >= 2 => {
                let mut literals = Vec::with_capacity(arguments.len() + 1);
                literals.push(Literal::negative(definition));
                literals.extend(
                    arguments
                        .iter()
                        .map(|&argument| Literal::positive(atom(argument))),
                );
                forward.push(clause(literals));
                for &argument in &arguments {
                    reverse.push(clause(vec![
                        Literal::positive(definition),
                        Literal::negative(atom(argument)),
                    ]));
                }
            }
            Operator::Implies if arguments.len() == 2 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::negative(atom(arguments[1])),
                ]));
            }
            Operator::Xor if arguments.len() == 2 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
            }
            Operator::Equal if arguments.len() == 2 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
            }
            Operator::Distinct if arguments.len() == 2 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
            }
            Operator::Distinct if arguments.len() > 2 => {
                forward.push(clause(vec![Literal::negative(definition)]));
            }
            Operator::Ite if arguments.len() == 3 => {
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::positive(atom(arguments[1])),
                ]));
                forward.push(clause(vec![
                    Literal::negative(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::positive(atom(arguments[2])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::negative(atom(arguments[0])),
                    Literal::negative(atom(arguments[1])),
                ]));
                reverse.push(clause(vec![
                    Literal::positive(definition),
                    Literal::positive(atom(arguments[0])),
                    Literal::negative(atom(arguments[2])),
                ]));
            }
            _ => return None,
        }
        Some(match direction {
            DefinitionDirection::Forward => forward,
            DefinitionDirection::Reverse => reverse,
            DefinitionDirection::Both => {
                for clause in reverse {
                    if !forward.contains(&clause) {
                        forward.push(clause);
                    }
                }
                forward
            }
        })
    }

    fn check_rewrite(
        &self,
        current: StepId,
        rule: RewriteRuleId,
        from: TermRef,
        to: TermRef,
        premises: &[AcceptedStepId],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        if !premises.is_empty() {
            return Err(CertificateError::InvalidRewrite);
        }
        let valid = match rule.raw() {
            raw if raw == RewriteRuleId::DOUBLE_NEGATION.raw() => {
                self.term_data(from)
                    .filter(|data| data.operator == Operator::Not && data.arguments.len() == 1)
                    .and_then(|data| data.arguments.get(0))
                    .and_then(|inner| {
                        self.term_data(inner)
                            .filter(|data| {
                                data.operator == Operator::Not && data.arguments.len() == 1
                            })
                            .and_then(|data| data.arguments.get(0))
                    })
                    == Some(to)
            }
            raw if raw == RewriteRuleId::REFLEXIVE_EQUALITY.raw() => {
                self.equality_sides(from)
                    .is_some_and(|(left, right)| left == right)
                    && self
                        .term_data(to)
                        .is_some_and(|data| data.operator == Operator::BoolConst(true))
            }
            raw if raw == RewriteRuleId::EQUALITY_SYMMETRY.raw() => self
                .equality_sides(from)
                .zip(self.equality_sides(to))
                .is_some_and(|((left, right), (new_left, new_right))| {
                    left == new_right && right == new_left
                }),
            _ => return Err(CertificateError::UnknownRewriteRule),
        };
        if !valid {
            return Err(CertificateError::InvalidRewrite);
        }
        let _ = current;
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(scope),
            Introduced::None,
        ))
    }

    fn check_guard(
        &self,
        id: ScopeId,
        support: &[AssertionId],
        assumptions: &[BoundAssumption],
    ) -> Result<CheckedStep, CertificateError> {
        if id.index() != self.next_scope {
            return Err(CertificateError::ScopeOutOfOrder {
                expected: self.next_scope,
                actual: id.index(),
            });
        }
        let mut support_seen = BTreeSet::new();
        if support.iter().any(|&assertion| {
            !support_seen.insert(assertion) || self.binding.assertion_term(assertion).is_none()
        }) {
            return Err(CertificateError::InvalidGuard);
        }
        let mut assumption_seen = BTreeSet::new();
        if assumptions.iter().any(|assumption| {
            !assumption_seen.insert(assumption.ordinal)
                || self.binding.assumption(assumption.ordinal) != Some(*assumption)
        }) {
            return Err(CertificateError::InvalidGuard);
        }
        let members = support
            .iter()
            .copied()
            .map(InputOccurrence::Assertion)
            .chain(
                assumptions
                    .iter()
                    .map(|assumption| InputOccurrence::Assumption(assumption.ordinal)),
            )
            .map(|occurrence| {
                self.occurrence_member(occurrence)
                    .ok_or(CertificateError::InvalidGuard)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let scope = CheckedScope::from_members(self.scope_member_words, members);
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::ScopeData(id, scope),
        ))
    }

    fn check_implied_equality(
        &mut self,
        source: InputOccurrence,
        positive: bool,
        equality: TermRef,
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        let (root, expected_positive) = self
            .implied_equality_source(source)
            .ok_or(CertificateError::InvalidImpliedEquality)?;
        let source_member = self
            .occurrence_member(source)
            .ok_or(CertificateError::InvalidImpliedEquality)?;
        if positive != expected_positive || !self.scope(scope)?.contains(source_member) {
            return Err(CertificateError::InvalidImpliedEquality);
        }
        let sides = self
            .equality_sides(equality)
            .ok_or(CertificateError::InvalidImpliedEquality)?;
        let sides = (
            self.abstraction_term_key(sides.0).0,
            self.abstraction_term_key(sides.1).0,
        );
        self.ensure_equality_abstraction(root, positive, None)
            .expect("uncontrolled checking cannot stop");
        let classes = &self.equality_abstractions[&(root, positive)].classes;
        if sides.0 != sides.1
            && classes
                .get(&sides.0)
                .zip(classes.get(&sides.1))
                .is_none_or(|(left, right)| left != right)
        {
            return Err(CertificateError::InvalidImpliedEquality);
        }
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(scope),
            Introduced::None,
        ))
    }

    fn check_theory_lemma(
        &mut self,
        clause: &Clause,
        payload: &TheoryPayload,
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        if !self.valid_clause(clause) {
            return Err(CertificateError::InvalidTheoryLemma);
        }
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        let reusable = self
            .theory_event
            .as_ref()
            .and_then(Option::as_ref)
            .is_some_and(|proof| proof.matches(clause, literals, steps, scope));
        if !reusable {
            self.check_qf_uf_ordered(clause, literals, steps)?;
        }
        #[cfg(test)]
        if reusable {
            self.recheck_qf_uf_ordered(clause, literals, steps);
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        if self.lrat.is_some() {
            checked.clauses = vec![clause.clone()].into_boxed_slice();
        }
        Ok(checked)
    }

    fn congruence_arguments<'view>(
        &'view self,
        left: TermData<'view>,
        right: TermData<'view>,
    ) -> Result<(TermArguments<'view>, TermArguments<'view>), CertificateError> {
        let left_data = self.congruence_application(left)?;
        let right_data = self.congruence_application(right)?;
        let (Operator::Apply(left_declaration), Operator::Apply(right_declaration)) =
            (left_data.operator, right_data.operator)
        else {
            return Err(CertificateError::InvalidQfUfWitness);
        };
        if left_declaration != right_declaration
            || left_data.arguments.len() != right_data.arguments.len()
        {
            return Err(CertificateError::InvalidQfUfWitness);
        }
        Ok((left_data.arguments, right_data.arguments))
    }

    fn congruence_application<'view>(
        &'view self,
        mut data: TermData<'view>,
    ) -> Result<TermData<'view>, CertificateError> {
        loop {
            if matches!(data.operator, Operator::Apply(_)) {
                return Ok(data);
            }
            if data.sort == self.snapshot.bool_sort() {
                let literal = self
                    .sat_variables
                    .get(&data.term)
                    .ok_or(CertificateError::InvalidQfUfWitness)?;
                let &(bound, _) = self
                    .sat_bindings
                    .get(literal.variable as usize)
                    .ok_or(CertificateError::InvalidQfUfWitness)?;
                let bound_data = self
                    .term_data(bound)
                    .ok_or(CertificateError::InvalidQfUfWitness)?;
                if !matches!(bound_data.operator, Operator::Apply(_))
                    || !self.same_sat_term(data.term, bound)?
                {
                    return Err(CertificateError::InvalidQfUfWitness);
                }
                return Ok(bound_data);
            }
            if data.operator != Operator::Ite || data.arguments.len() != 3 {
                return Err(CertificateError::InvalidQfUfWitness);
            }
            let condition = data.arguments.get(0).unwrap();
            let then = data.arguments.get(1).unwrap();
            let otherwise = data.arguments.get(2).unwrap();
            let term = match self.sat_variables.get(&condition) {
                Some(literal) if literal.variable == 0 => {
                    self.sat_truth()?;
                    if literal.positive {
                        then
                    } else {
                        otherwise
                    }
                }
                _ if self.same_sat_term(then, otherwise)? => then,
                _ => return Err(CertificateError::InvalidQfUfWitness),
            };
            data = self
                .term_data(term)
                .ok_or(CertificateError::InvalidQfUfWitness)?;
        }
    }

    fn atom_term(&self, atom: AtomRef) -> Option<TermRef> {
        match atom {
            AtomRef::Term(term) => Some(term),
            AtomRef::SatVariable(variable) => self
                .sat_bindings
                .get(variable as usize)
                .map(|&(term, _)| term),
            AtomRef::Fresh(_) => None,
        }
    }

    fn qf_uf_literal_value(
        &self,
        clause: &Clause,
        slot: u32,
        node: QfUfNode,
    ) -> Result<(QfUfNode, QfUfNode), CertificateError> {
        let literal = clause
            .get(slot as usize)
            .ok_or(CertificateError::InvalidQfUfWitness)?;
        if let QfUfNode::Term(term) = node {
            let bound_literal = match literal.atom {
                AtomRef::SatVariable(variable) => Some(SatLiteral {
                    variable,
                    positive: literal.positive,
                }),
                AtomRef::Term(term) => self
                    .sat_literal(term, literal.positive, ScopeId::FULL, &[])
                    .ok(),
                AtomRef::Fresh(_) => None,
            };
            if let (Some(alias), Some(bound_literal)) =
                (self.sat_variables.get(&term), bound_literal)
            {
                if alias.variable == bound_literal.variable {
                    return Ok((
                        node,
                        QfUfNode::Bool(alias.positive != bound_literal.positive),
                    ));
                }
            }
        }
        let mut term = self
            .atom_term(literal.atom)
            .ok_or(CertificateError::InvalidQfUfWitness)?;
        let mut value = !literal.positive;
        loop {
            let data = self
                .term_data(term)
                .ok_or(CertificateError::InvalidQfUfWitness)?;
            if data.sort != self.snapshot.bool_sort() {
                return Err(CertificateError::InvalidQfUfWitness);
            }
            if Some(node) == self.qf_uf_node(term) {
                return Ok((node, QfUfNode::Bool(value)));
            }
            if let QfUfNode::Equality(arguments) = node {
                if matches!(data.operator, Operator::Equal | Operator::Distinct)
                    && data.arguments.len() == 2
                {
                    let left = self.qf_uf_node(data.arguments.get(0).unwrap());
                    let right = self.qf_uf_node(data.arguments.get(1).unwrap());
                    if left.zip(right).is_some_and(|sides| {
                        self.qf_uf_term_node(arguments[0])
                            .zip(self.qf_uf_term_node(arguments[1]))
                            .is_some_and(|target| {
                                let same = |a, b| match (a, b) {
                                    (QfUfNode::Term(a), QfUfNode::Term(b)) => {
                                        a == b || self.same_sat_term(a, b).unwrap_or(false)
                                    }
                                    _ => a == b,
                                };
                                same(sides.0, target.0) && same(sides.1, target.1)
                                    || same(sides.0, target.1) && same(sides.1, target.0)
                            })
                    }) {
                        return Ok((
                            node,
                            QfUfNode::Bool(value != (data.operator == Operator::Distinct)),
                        ));
                    }
                }
            }
            if data.operator != Operator::Not || data.arguments.len() != 1 {
                return Err(CertificateError::InvalidQfUfWitness);
            }
            term = data.arguments.get(0).unwrap();
            value = !value;
        }
    }

    fn check_conjunct_elimination(
        &self,
        current: StepId,
        premise: AcceptedStepId,
        path: &[u32],
        term: TermRef,
    ) -> Result<CheckedStep, CertificateError> {
        let premise = self.resolve(premise, current)?;
        let root = premise
            .formula
            .ok_or(CertificateError::InvalidConjunctElimination)?;
        super::conjunct::check(
            root,
            path,
            term,
            |selected, index| {
                let data = self
                    .term_data(selected)
                    .ok_or(CertificateError::UnknownTerm)?;
                Ok::<_, CertificateError>(super::conjunct::Hop {
                    is_and: data.operator == Operator::And,
                    arity: data.arguments.len(),
                    child: usize::try_from(index)
                        .ok()
                        .and_then(|index| data.arguments.get(index)),
                })
            },
            || Ok::<_, std::convert::Infallible>(()),
        )
        .map_err(|error| match error {
            super::conjunct::PathError::Lookup(error) => error,
            super::conjunct::PathError::Control(error) => match error {},
            _ => CertificateError::InvalidConjunctElimination,
        })?;
        let mut checked = CheckedStep::empty(premise.validity, Introduced::None);
        checked.formula = Some(term);
        if self.lrat.is_some() {
            checked.clauses = vec![vec![Literal::positive(AtomRef::Term(term))].into_boxed_slice()]
                .into_boxed_slice();
        }
        Ok(checked)
    }

    fn check_orbit_restriction_v1(
        &self,
        current: StepId,
        rule: OrbitRuleId,
        restriction: &QfUfOrbitRestrictionV1,
    ) -> Result<CheckedStep, CertificateError> {
        if rule.raw() != OrbitRuleId::QF_UF_ORBIT_RESTRICTION_V1.raw() {
            return Err(CertificateError::UnknownOrbitRule);
        }
        let range = self
            .resolve(restriction.range_premise, current)?
            .formula
            .ok_or(CertificateError::InvalidSymmetryWitness)?;
        let transition = self.orbit_restrictions.check(
            &self.binding,
            restriction,
            range,
            self.snapshot.bool_sort(),
            |term| self.orbit_term(term),
        )?;
        let mut checked = CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::OrbitRestriction(transition),
        );
        if self.lrat.is_some() {
            let clause = restriction
                .clause
                .iter()
                .map(|&literal| {
                    let AtomRef::Term(term) = literal.atom else {
                        return literal;
                    };
                    match self.sat_variables.get(&term) {
                        Some(binding) => Literal {
                            atom: AtomRef::SatVariable(binding.variable),
                            positive: binding.positive == literal.positive,
                        },
                        None => literal,
                    }
                })
                .collect::<Vec<_>>()
                .into_boxed_slice();
            checked.clauses = vec![clause].into_boxed_slice();
        }
        Ok(checked)
    }

    fn orbit_term(
        &self,
        term: TermRef,
    ) -> Option<OrbitTerm<impl Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator + '_>>
    {
        let (operator, sort, table, original, fresh) = match term {
            TermRef::Original(term) => {
                let table = self.snapshot.term_table();
                let id = table.find(term)?;
                let node = table.node(id);
                (
                    node.operator,
                    node.sort,
                    Some(table),
                    table.args(id),
                    &[][..],
                )
            }
            TermRef::Fresh(id) => {
                let term = self.fresh_terms.get(id.index() as usize)?.as_ref()?;
                (term.operator, term.sort, None, &[][..], &term.arguments[..])
            }
        };
        Some(OrbitTerm {
            operator,
            sort,
            arguments: (0..original.len() + fresh.len()).map(move |index| match table {
                Some(table) => TermRef::Original(table.node(original[index]).term),
                None => fresh[index],
            }),
        })
    }

    fn check_rup(
        &mut self,
        current: StepId,
        clause: &Clause,
        hints: &[AcceptedClauseId],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        #[cfg(test)]
        {
            self.rup_scope_queries = 0;
            self.lrat
                .as_ref()
                .expect("RUP is admitted only at Full evidence")
                .reset_work();
        }
        self.scope(scope)?;
        if !self.valid_clause(clause) {
            return Err(CertificateError::InvalidRupClause);
        }
        for &hint in hints {
            #[cfg(test)]
            {
                self.rup_scope_queries += 1;
            }
            let validity = self
                .lrat
                .as_ref()
                .expect("RUP is admitted only at Full evidence")
                .hint_validity(hint, current)?;
            if !self.validity_in_scope(validity, scope) {
                return Err(CertificateError::RupHintScopeMismatch);
            }
        }
        let prepared = self
            .lrat
            .as_mut()
            .expect("RUP is admitted only at Full evidence")
            .check_rup(current, clause, hints)?;
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        checked.prepared = Some(prepared);
        Ok(checked)
    }

    fn check_trusted_learned_clause(
        &self,
        clause: &Clause,
        scope: ScopeId,
        retain: bool,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        if !self.valid_clause(clause) {
            return Err(CertificateError::InvalidTrustedLearnedClause);
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        if retain {
            checked.clauses = vec![clause.clone()].into_boxed_slice();
        }
        Ok(checked)
    }

    #[cfg(test)]
    fn check_legacy_learned_lrat(
        &mut self,
        current: StepId,
        clause: &Clause,
        hints: &[super::schema::LratHint],
        scope: ScopeId,
    ) -> Result<CheckedStep, CertificateError> {
        self.scope(scope)?;
        if !self.valid_clause(clause) || hints.is_empty() {
            return Err(CertificateError::InvalidTrustedLearnedClause);
        }
        for hint in hints {
            let validity = self
                .lrat
                .as_ref()
                .expect("legacy LRAT fixture is test-only")
                .hint_validity(AcceptedClauseId::new(hint.premise, 0), current)?;
            if !self.validity_in_scope(validity, scope) {
                return Err(CertificateError::RupHintScopeMismatch);
            }
        }
        let mut checked = CheckedStep::empty(ClauseValidity::Scope(scope), Introduced::None);
        checked.clauses = vec![clause.clone()].into_boxed_slice();
        Ok(checked)
    }

    fn valid_clause(&self, clause: &Clause) -> bool {
        clause.iter().all(|literal| match literal.atom {
            AtomRef::Term(term) => self.term_sort(term) == Some(self.snapshot.bool_sort()),
            AtomRef::Fresh(atom) => self.fresh_atoms.contains_key(&atom),
            AtomRef::SatVariable(variable) => self.sat_bindings.get(variable as usize).is_some(),
        })
    }

    fn check_final(
        &mut self,
        current: StepId,
        premise: AcceptedStepId,
        requested: UnsatEvidenceLevel,
    ) -> Result<CheckedStep, CertificateError> {
        if requested != self.requested {
            return Err(CertificateError::EvidenceLevelMismatch);
        }
        let validity = if let Some(lrat) = &self.lrat {
            lrat.empty_clause_validity(AcceptedClauseId::new(premise, 0), current)?
        } else {
            let premise = self.resolve(premise, current)?;
            if premise.clauses.len() != 1 || !premise.clauses[0].is_empty() {
                return Err(CertificateError::FinalConflictExpected);
            }
            premise.validity
        };
        if !self.validity_in_scope(validity, ScopeId::FULL) {
            return Err(CertificateError::FinalConflictExpected);
        }
        Ok(CheckedStep::empty(validity, Introduced::Final(requested)))
    }

    fn check_delete(
        &self,
        current: StepId,
        steps: &[AcceptedStepId],
    ) -> Result<CheckedStep, CertificateError> {
        let mut unique = BTreeSet::new();
        for &step in steps {
            self.resolve(step, current)?;
            if !unique.insert(step) {
                return Err(CertificateError::DuplicateDeletion);
            }
        }
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::Delete(steps.to_vec().into_boxed_slice()),
        ))
    }

    fn check_clause_delete(
        &self,
        current: StepId,
        clauses: &[AcceptedClauseId],
    ) -> Result<CheckedStep, CertificateError> {
        let mut unique = BTreeSet::new();
        for &clause in clauses {
            self.lrat
                .as_ref()
                .expect("clause deletion is admitted only at Full evidence")
                .hint_validity(clause, current)?;
            if !unique.insert(clause) {
                return Err(CertificateError::DuplicateDeletion);
            }
        }
        Ok(CheckedStep::empty(
            ClauseValidity::Scope(ScopeId::FULL),
            Introduced::DeleteClauses(clauses.to_vec().into_boxed_slice()),
        ))
    }

    #[inline]
    fn term_sort(&self, term: TermRef) -> Option<Sort> {
        match term {
            TermRef::Original(term) => {
                let table = self.snapshot.term_table();
                Some(table.node(table.find(term)?).sort)
            }
            TermRef::Fresh(id) => Some(self.fresh_terms.get(id.index() as usize)?.as_ref()?.sort),
        }
    }

    #[inline(always)]
    fn term_data(&self, term: TermRef) -> Option<TermData<'_>> {
        match term {
            TermRef::Original(term) => {
                let table = self.snapshot.term_table();
                let id = table.find(term)?;
                let node = table.node(id);
                Some(TermData {
                    term: TermRef::Original(term),
                    operator: node.operator,
                    sort: node.sort,
                    arguments: TermArguments::Original(table, table.args(id)),
                })
            }
            TermRef::Fresh(id) => {
                let term = self.fresh_terms.get(id.index() as usize)?.as_ref()?;
                Some(TermData {
                    term: TermRef::Fresh(id),
                    operator: term.operator,
                    sort: term.sort,
                    arguments: TermArguments::Fresh(&term.arguments),
                })
            }
        }
    }

    #[inline]
    fn qf_uf_node(&self, term: TermRef) -> Option<QfUfNode> {
        match self.term_data(term)?.operator {
            Operator::BoolConst(value) => Some(QfUfNode::Bool(value)),
            _ => Some(QfUfNode::Term(term)),
        }
    }

    fn normalized_qf_uf_node(&self, term: TermRef) -> Result<QfUfNode, CertificateError> {
        {
            let semantic = self.semantic_terms.borrow();
            if let Some((epoch, node)) = semantic.normalized.get(term, self.snapshot.term_table()) {
                if epoch == semantic.normalization_epoch {
                    return Ok(node.node(self.snapshot.term_table()));
                }
            }
        }
        let node = self.normalize_qf_uf_node(term)?;
        let cached = CachedQfUfTerm::from_node(node, self.snapshot.term_table())?;
        let mut semantic = self.semantic_terms.borrow_mut();
        let epoch = semantic.normalization_epoch;
        semantic
            .normalized
            .insert(term, self.snapshot.term_table(), (epoch, cached));
        Ok(node)
    }

    fn normalize_qf_uf_node(&self, term: TermRef) -> Result<QfUfNode, CertificateError> {
        let mut term = term;
        loop {
            let data = self
                .term_data(term)
                .ok_or(CertificateError::InvalidQfUfWitness)?;
            if let Operator::BoolConst(value) = data.operator {
                return Ok(QfUfNode::Bool(value));
            }
            if data.sort == self.snapshot.bool_sort() {
                if let Some(literal) = self.sat_variables.get(&term) {
                    if literal.variable == 0 && self.sat_truth_established {
                        self.sat_truth()?;
                        return Ok(QfUfNode::Bool(literal.positive));
                    }
                }
            } else if data.operator == Operator::Ite && data.arguments.len() == 3 {
                let condition = data.arguments.get(0).unwrap();
                let then = data.arguments.get(1).unwrap();
                let otherwise = data.arguments.get(2).unwrap();
                term = match self.sat_variables.get(&condition) {
                    Some(literal) if literal.variable == 0 => {
                        self.sat_truth()?;
                        if literal.positive {
                            then
                        } else {
                            otherwise
                        }
                    }
                    _ if self.same_sat_term(then, otherwise)? => then,
                    _ => return Ok(QfUfNode::Term(term)),
                };
                continue;
            }
            return Ok(QfUfNode::Term(term));
        }
    }

    fn qf_uf_term_node(&self, term: QfUfTerm) -> Option<QfUfNode> {
        match term {
            QfUfTerm::Term(term) => self.normalized_qf_uf_node(term).ok(),
            QfUfTerm::Bool(value) => Some(QfUfNode::Bool(value)),
        }
    }

    fn ordered_term_key(&self, term: TermRef) -> Result<ordered::TermKey, CertificateError> {
        {
            let semantic = self.semantic_terms.borrow();
            if let Some((epoch, key)) = semantic.ordered_terms.get(term, self.snapshot.term_table())
            {
                if epoch == semantic.normalization_epoch {
                    return Ok(key);
                }
            }
        }
        let node = self.normalized_qf_uf_node(term)?;
        let key = match node {
            QfUfNode::Term(term)
                if self
                    .term_data(term)
                    .ok_or(CertificateError::InvalidQfUfWitness)?
                    .sort
                    != self.snapshot.bool_sort()
                    || self
                        .sat_variables
                        .get(&term)
                        .is_some_and(|lit| lit.variable != 0) =>
            {
                ordered::TermKey::Semantic(self.sat_semantic_identity(term)?)
            }
            _ => QfUfTerm::try_from(node)
                .map(ordered::TermKey::from)
                .map_err(|_| CertificateError::InvalidQfUfWitness)?,
        };
        let mut semantic = self.semantic_terms.borrow_mut();
        let epoch = semantic.normalization_epoch;
        semantic
            .ordered_terms
            .insert(term, self.snapshot.term_table(), (epoch, key));
        Ok(key)
    }

    #[inline]
    fn valid_qf_uf_target(&self, target: (QfUfNode, QfUfNode)) -> bool {
        let sort = |node| match node {
            QfUfNode::Term(term) => self.term_data(term).map(|data| data.sort),
            QfUfNode::Bool(_) => Some(self.snapshot.bool_sort()),
            QfUfNode::Equality(arguments) => self
                .valid_qf_uf_target((arguments[0].into(), arguments[1].into()))
                .then_some(self.snapshot.bool_sort()),
        };
        sort(target.0)
            .zip(sort(target.1))
            .is_some_and(|(a, b)| a == b)
    }

    fn implied_equality_source(&self, source: InputOccurrence) -> Option<(TermRef, bool)> {
        match source {
            InputOccurrence::Assertion(id) => self
                .binding
                .assertion_term(id)
                .map(|root| (TermRef::Original(root), true)),
            InputOccurrence::Assumption(ordinal) => self
                .binding
                .assumption(ordinal)
                .map(|assumption| (TermRef::Original(assumption.atom), !assumption.negated)),
        }
    }

    fn ensure_equality_abstraction(
        &mut self,
        root: TermRef,
        positive: bool,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        if !self.equality_abstractions.contains_key(&(root, positive)) {
            let partition = self.equality_abstraction(root, positive, control)?;
            if let Some(control) = control {
                control.poll()?;
            }
            self.equality_abstractions
                .insert((root, positive), partition);
            #[cfg(test)]
            {
                self.abstraction_builds += 1;
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn ensure_definition_polarities(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        if self.definition_polarities.is_some() {
            return Ok(());
        }
        self.definition_polarities = Some(self.compute_definition_polarities(false, control)?);
        Ok(())
    }

    #[inline(always)]
    fn ensure_lowered_definition_polarities(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        if self.lowered_definition_polarities.is_none() {
            self.lowered_definition_polarities =
                Some(self.compute_definition_polarities(true, control)?);
        }
        Ok(())
    }

    fn compute_definition_polarities(
        &self,
        lowered: bool,
        control: Option<&CheckControl>,
    ) -> Result<Box<[u8]>, StopReason> {
        let terms = self.snapshot.term_table();
        let bool_sort = self.snapshot.bool_sort();
        let mut polarities = vec![0; terms.query_len()];
        let mut expanded = vec![0; terms.query_len()];
        for &root in terms.assertion_nodes() {
            if let Some(control) = control {
                control.poll()?;
            }
            let mut facts = vec![(root, true)];
            while let Some((id, positive)) = facts.pop() {
                if let Some(control) = control {
                    control.poll()?;
                }
                let polarity = if positive {
                    POLARITY_POSITIVE
                } else {
                    POLARITY_NEGATIVE
                };
                if expanded[id as usize] & polarity != 0 {
                    continue;
                }
                expanded[id as usize] |= polarity;
                let node = terms.node(id);
                let args = terms.args(id);
                if lowered {
                    match node.operator {
                        Operator::Not => {
                            facts.push((args[0], !positive));
                            continue;
                        }
                        Operator::And if positive => {
                            facts.extend(args.iter().map(|&arg| (arg, true)));
                            continue;
                        }
                        Operator::Or if !positive => {
                            facts.extend(args.iter().map(|&arg| (arg, false)));
                            continue;
                        }
                        Operator::Implies if !positive => {
                            if let Some((&last, antecedents)) = args.split_last() {
                                facts.extend(antecedents.iter().map(|&arg| (arg, true)));
                                facts.push((last, false));
                                continue;
                            }
                        }
                        Operator::BoolConst(_) => continue,
                        Operator::Or => {
                            for &child in args {
                                polarities[child as usize] |= POLARITY_POSITIVE;
                            }
                            continue;
                        }
                        Operator::And => {
                            for &child in args {
                                polarities[child as usize] |= POLARITY_NEGATIVE;
                            }
                            continue;
                        }
                        Operator::Implies => {
                            if let Some((&last, antecedents)) = args.split_last() {
                                for &child in antecedents {
                                    polarities[child as usize] |= POLARITY_NEGATIVE;
                                }
                                polarities[last as usize] |= POLARITY_POSITIVE;
                                continue;
                            }
                        }
                        Operator::Equal | Operator::Distinct
                            if args
                                .first()
                                .is_some_and(|&child| terms.node(child).sort != bool_sort) =>
                        {
                            continue
                        }
                        _ => {}
                    }
                }
                polarities[id as usize] |= if positive {
                    POLARITY_POSITIVE
                } else {
                    POLARITY_NEGATIVE
                };
            }
        }
        for &(term, atom) in terms.assumption_nodes() {
            if let Some(control) = control {
                control.poll()?;
            }
            polarities[term as usize] |= POLARITY_BOTH;
            polarities[atom as usize] |= POLARITY_BOTH;
        }
        for id in (0..terms.query_len() as u32).rev() {
            if let Some(control) = control {
                control.poll()?;
            }
            let node = terms.node(id);
            let polarity = polarities[id as usize];
            if lowered && node.sort == bool_sort && polarity == 0 {
                continue;
            }
            for (position, &child) in terms.args(id).iter().enumerate() {
                if let Some(control) = control {
                    control.poll()?;
                }
                if terms.node(child).sort != bool_sort {
                    continue;
                }
                let required = if node.sort != bool_sort {
                    POLARITY_BOTH
                } else {
                    match node.operator {
                        Operator::Not => flip_polarity(polarity),
                        Operator::And | Operator::Or => polarity,
                        Operator::Implies if position + 1 == terms.args(id).len() => polarity,
                        Operator::Implies => flip_polarity(polarity),
                        Operator::Ite if position != 0 => polarity,
                        Operator::Ite
                        | Operator::Xor
                        | Operator::Equal
                        | Operator::Distinct
                        | Operator::Apply(_) => POLARITY_BOTH,
                        Operator::BitVector(_) => POLARITY_BOTH,
                        Operator::BoolConst(_) => 0,
                    }
                };
                polarities[child as usize] |= required;
            }
        }
        if let Some(control) = control {
            control.poll()?;
        }
        Ok(polarities.into_boxed_slice())
    }

    pub(crate) fn take_disposal(&mut self) -> impl Send + 'static {
        self.end_theory_event();
        self.state = StreamState::Poisoned;
        // Members are then found in the emptied table, as for a checker that kept one.
        self.positional_members = false;
        (
            std::mem::take(&mut self.live),
            self.lrat.take(),
            std::mem::take(&mut self.occurrence_members),
            std::mem::take(&mut self.scopes),
            std::mem::take(&mut self.scope_subsets),
            std::mem::take(&mut self.fresh_terms),
            std::mem::take(&mut self.fresh_atoms),
            std::mem::take(&mut self.sat_bindings),
            std::mem::take(&mut self.sat_variables),
            std::mem::take(&mut self.sat_equalities),
            self.definition_polarities.take(),
            self.lowered_definition_polarities.take(),
            std::mem::take(&mut self.default_gates),
            std::mem::take(self.semantic_terms.get_mut()),
            std::mem::take(self.semantic_scratch.get_mut()),
            std::mem::take(self.junction_scratch.get_mut()),
            std::mem::take(self.encoding_operands.get_mut()),
            std::mem::take(self.root_facts.get_mut()),
            std::mem::take(&mut self.orbit_restrictions),
        )
    }

    pub(crate) fn submit_with_control(
        &mut self,
        step: CertificateStep,
        control: &CheckControl,
    ) -> Result<CertificateOutcome, StopReason> {
        self.submit_ref_with_control(&step, control)
    }

    #[inline(always)]
    pub(crate) fn submit_ref_with_control(
        &mut self,
        step: &CertificateStep,
        control: &CheckControl,
    ) -> Result<CertificateOutcome, StopReason> {
        let result = {
            #[inline(always)]
            || {
                control.poll()?;
                if matches!(
                    &step.rule,
                    CertificateRule::SatDefinition {
                        term: TermRef::Original(_),
                        ..
                    }
                ) {
                    self.ensure_definition_polarities(Some(control))?;
                }
                if matches!(&step.rule, CertificateRule::SatDefaultEncoding { .. }) {
                    self.ensure_lowered_definition_polarities(Some(control))?;
                }
                let source = match &step.rule {
                    CertificateRule::SatImpliedEquality { source, .. }
                    | CertificateRule::QfUfImpliedEquality { source, .. } => Some(*source),
                    _ => None,
                };
                if let Some((root, positive)) =
                    source.and_then(|source| self.implied_equality_source(source))
                {
                    self.ensure_equality_abstraction(root, positive, Some(control))?;
                }
                let outcome = self.submit_ref(step);
                control.poll()?;
                Ok(outcome)
            }
        }();
        if result.is_err() {
            self.end_theory_event();
        }
        result
    }

    fn equality_abstraction(
        &self,
        root: TermRef,
        positive: bool,
        control: Option<&CheckControl>,
    ) -> Result<CachedEqualityPartition, StopReason> {
        let mut work = self.equality_scratch.borrow_mut();
        let EqualityScratch {
            memo,
            pending: stack,
            partition: scratch,
            #[cfg(test)]
            nodes,
        } = &mut *work;
        stack.clear();
        stack.push((root, positive, false));
        while let Some((term, polarity, expanded)) = stack.pop() {
            if let Some(control) = control {
                control.poll()?;
            }
            if memo.contains_key(&(term, polarity)) {
                continue;
            }
            if !expanded {
                stack.push((term, polarity, true));
                self.enqueue_abstraction_needs(term, polarity, memo, stack, control)?;
            } else {
                scratch.normalization_stable = true;
                let partition = self.combine_abstraction(term, polarity, memo, scratch, control)?;
                memo.insert((term, polarity), (partition, scratch.normalization_stable));
                #[cfg(test)]
                {
                    *nodes += 1;
                }
            }
        }
        let (partition, stable) = memo
            .get(&(root, positive))
            .expect("completed abstraction root");
        Ok(CachedEqualityPartition {
            classes: partition.classes.clone(),
            normalization_stable: *stable,
        })
    }

    fn enqueue_abstraction_needs(
        &self,
        term: TermRef,
        positive: bool,
        memo: &HashMap<(TermRef, bool), (EqualityPartition, bool)>,
        stack: &mut Vec<(TermRef, bool, bool)>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let Some(data) = self.term_data(term) else {
            return Ok(());
        };
        let arguments = &data.arguments;
        let argument = |index| arguments.get(index).expect("bounded argument index");
        let mut push = |child, polarity| -> Result<(), StopReason> {
            poll_partition(control)?;
            if !memo.contains_key(&(child, polarity)) {
                stack.push((child, polarity, false));
            }
            Ok(())
        };
        match data.operator {
            Operator::Not if arguments.len() == 1 => push(argument(0), !positive)?,
            Operator::And | Operator::Or => {
                for index in (0..arguments.len()).rev() {
                    push(argument(index), positive)?;
                }
            }
            Operator::Implies if arguments.len() == 2 => {
                push(argument(1), positive)?;
                push(argument(0), !positive)?;
            }
            Operator::Equal | Operator::Xor
                if arguments.len() == 2
                    && self
                        .term_data(argument(0))
                        .is_some_and(|argument| argument.sort == self.snapshot.bool_sort()) =>
            {
                push(argument(1), true)?;
                push(argument(1), false)?;
                push(argument(0), true)?;
                push(argument(0), false)?;
            }
            Operator::Ite if arguments.len() == 3 && data.sort == self.snapshot.bool_sort() => {
                push(argument(2), positive)?;
                push(argument(1), positive)?;
                push(argument(0), true)?;
                push(argument(0), false)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn combine_abstraction(
        &self,
        term: TermRef,
        positive: bool,
        memo: &HashMap<(TermRef, bool), (EqualityPartition, bool)>,
        scratch: &mut PartitionScratch,
        control: Option<&CheckControl>,
    ) -> Result<EqualityPartition, StopReason> {
        let Some(data) = self.term_data(term) else {
            return Ok(scratch.empty.clone());
        };
        let arguments = &data.arguments;
        let argument = |index| arguments.get(index).expect("bounded argument index");
        let empty = scratch.empty.clone();
        // Both partition folds consume all arguments, so each lookup
        // contributes to stability without a separate pass over the memo.
        let stable = Cell::new(true);
        let get = |term, polarity| {
            memo.get(&(term, polarity))
                .map(|(partition, child_stable)| {
                    stable.set(stable.get() && *child_stable);
                    partition
                })
                .unwrap_or(&empty)
        };
        let result = match data.operator {
            Operator::Not if arguments.len() == 1 => Ok(get(argument(0), !positive).clone()),
            Operator::Or if positive => EqualityPartition::common_all(
                arguments.iter().map(|argument| get(argument, true)),
                scratch,
                control,
            ),
            Operator::And if !positive => EqualityPartition::common_all(
                arguments.iter().map(|argument| get(argument, false)),
                scratch,
                control,
            ),
            Operator::And | Operator::Or => EqualityPartition::closure_all(
                arguments.iter().map(|argument| get(argument, positive)),
                scratch,
                control,
            ),
            Operator::Implies if arguments.len() == 2 => {
                let parts = [get(argument(0), !positive), get(argument(1), positive)];
                if positive {
                    EqualityPartition::common_all(parts, scratch, control)
                } else {
                    EqualityPartition::closure_all(parts, scratch, control)
                }
            }
            Operator::Equal | Operator::Xor
                if arguments.len() == 2
                    && self
                        .term_data(argument(0))
                        .is_some_and(|argument| argument.sort == self.snapshot.bool_sort()) =>
            {
                let same = (data.operator == Operator::Equal) == positive;
                EqualityPartition::case_split(
                    (get(argument(0), true), get(argument(0), false)),
                    get(argument(1), same),
                    get(argument(1), !same),
                    scratch,
                    control,
                )
            }
            Operator::Ite if arguments.len() == 3 && data.sort == self.snapshot.bool_sort() => {
                EqualityPartition::case_split(
                    (get(argument(0), true), get(argument(0), false)),
                    get(argument(1), positive),
                    get(argument(2), positive),
                    scratch,
                    control,
                )
            }
            Operator::Equal | Operator::Distinct
                if (data.operator == Operator::Equal) == positive && arguments.len() == 2 =>
            {
                let sides = [argument(0), argument(1)].map(|term| self.abstraction_term_key(term));
                scratch.normalization_stable &= sides.iter().all(|&(_, stable)| stable);
                Ok(EqualityPartition::class(&sides.map(|(key, _)| key)))
            }
            _ => Ok(empty.clone()),
        };
        scratch.normalization_stable &= stable.get();
        result
    }

    fn abstraction_term_key(&self, term: TermRef) -> (ordered::TermKey, bool) {
        let key = self
            .ordered_term_key(term)
            .unwrap_or_else(|_| ordered::TermKey::from(QfUfTerm::Term(term)));
        let stable = match key {
            ordered::TermKey::Semantic(identity) => {
                self.semantic_terms
                    .borrow()
                    .terms
                    .get(term, self.snapshot.term_table())
                    == Some(identity)
            }
            ordered::TermKey::Bool(_) => true,
            ordered::TermKey::Original(_) | ordered::TermKey::Fresh(_) => false,
        };
        (key, stable)
    }

    fn equality_sides(&self, term: TermRef) -> Option<(TermRef, TermRef)> {
        let data = self.term_data(term)?;
        (data.operator == Operator::Equal && data.arguments.len() == 2).then(|| {
            (
                data.arguments.get(0).expect("binary equality"),
                data.arguments.get(1).expect("binary equality"),
            )
        })
    }

    fn resolve(
        &self,
        premise: AcceptedStepId,
        current: StepId,
    ) -> Result<ResolvedStep<'_>, CertificateError> {
        if premise.stream() != self.stream {
            return Err(CertificateError::CrossStreamPremise);
        }
        if premise.step().index() >= current.index() {
            return Err(CertificateError::ForwardPremise);
        }
        self.live
            .get(premise.step())
            .ok_or(CertificateError::DeletedPremise)
    }

    fn scope(&self, id: ScopeId) -> Result<&CheckedScope, CertificateError> {
        usize::try_from(id.index())
            .ok()
            .and_then(|index| self.scopes.get(index))
            .and_then(Option::as_ref)
            .ok_or(CertificateError::AlienScope)
    }

    fn valid_in_scope(&self, premise: &RetainedStep, target: ScopeId) -> bool {
        self.validity_in_scope(premise.validity, target)
    }

    fn validity_in_scope(&self, source: ClauseValidity, target: ScopeId) -> bool {
        let Some(target_index) = usize::try_from(target.index()).ok() else {
            return false;
        };
        let Some(target_scope) = self.scopes.get(target_index).and_then(Option::as_ref) else {
            return false;
        };
        match source {
            ClauseValidity::Occurrence(member) => target_scope.contains(member),
            ClauseValidity::Scope(source) => {
                usize::try_from(source.index())
                    .ok()
                    .is_some_and(|source_index| {
                        self.scopes
                            .get(source_index)
                            .and_then(Option::as_ref)
                            .is_some_and(|source_scope| match &self.scope_subsets {
                                ScopeSubsets::Chain(_) => {
                                    source_scope.member_count <= target_scope.member_count
                                }
                                ScopeSubsets::Matrix(rows) => rows
                                    .get(source_index)
                                    .and_then(|row| row.get(target_index))
                                    .copied()
                                    .unwrap_or(false),
                            })
                    })
            }
        }
    }

    fn insert_scope(&mut self, id: ScopeId, scope: CheckedScope) {
        let index = usize::try_from(id.index()).expect("scope identity fits usize");
        assert_eq!(index, self.scopes.len(), "scope storage lost stream order");

        if let ScopeSubsets::Chain(chain) = &mut self.scope_subsets {
            let position = chain.partition_point(|&other| {
                self.scopes[other]
                    .as_ref()
                    .expect("live chain scope")
                    .member_count
                    < scope.member_count
            });
            let below = position == 0
                || self.scopes[chain[position - 1]]
                    .as_ref()
                    .expect("live chain scope")
                    .is_subset_of(&scope);
            let above = position == chain.len()
                || scope.is_subset_of(
                    self.scopes[chain[position]]
                        .as_ref()
                        .expect("live chain scope"),
                );
            if below && above {
                chain.insert(position, index);
                self.scopes.push(Some(scope));
                return;
            }
            self.scope_subsets = ScopeSubsets::Matrix(
                self.scopes
                    .iter()
                    .map(|source| {
                        self.scopes
                            .iter()
                            .map(|target| match (source, target) {
                                (Some(source), Some(target)) => {
                                    source.member_count <= target.member_count
                                }
                                _ => false,
                            })
                            .collect()
                    })
                    .collect(),
            );
        }

        let ScopeSubsets::Matrix(rows) = &mut self.scope_subsets else {
            unreachable!("incomparable scopes require a matrix");
        };
        let mut new_row = vec![false; index + 1];
        for (other_index, other) in self.scopes.iter().enumerate() {
            rows[other_index].push(false);
            let Some(other) = other else {
                continue;
            };
            rows[other_index][index] = other.is_subset_of(&scope);
            new_row[other_index] = scope.is_subset_of(other);
        }
        new_row[index] = true;
        self.scopes.push(Some(scope));
        rows.push(new_row);
    }

    fn invalidate_normalization(&mut self, retain_stable: bool) {
        self.equality_scratch.get_mut().memo.clear();
        let semantic = self.semantic_terms.get_mut();
        semantic.invalidate_normalization();
        if retain_stable && semantic.normalization_epoch != 0 {
            self.equality_abstractions
                .retain(|_, partition| partition.normalization_stable);
        } else {
            self.equality_abstractions.clear();
        }
    }

    fn apply_introduction(
        &mut self,
        handle: AcceptedStepId,
        checked: &mut CheckedStep,
    ) -> RetainedIntroduction {
        let mut retained = RetainedIntroduction::None;
        match std::mem::replace(&mut checked.introduced, Introduced::None) {
            Introduced::None => {}
            Introduced::SatAtom(variable, atom) => {
                self.invalidate_normalization(true);
                debug_assert_eq!(variable as usize, self.sat_bindings.len());
                self.sat_bindings.push((atom, ScopeId::FULL));
                self.next_sat_variable += 1;
                self.sat_variables.entry(atom).or_insert(SatLiteral {
                    variable,
                    positive: true,
                });
            }
            Introduced::SatEquality(left, right, variable) => {
                self.sat_equalities.entry((left, right)).or_insert(variable);
            }
            Introduced::SatAlias(term, literal) => {
                self.invalidate_normalization(true);
                self.sat_variables.insert(term, literal);
            }
            Introduced::SatDefaultAlias(term, literal, gates) => {
                self.invalidate_normalization(true);
                self.sat_variables.insert(term, literal);
                self.default_gates.extend(gates);
            }
            Introduced::FreshTermData(id, term) => {
                debug_assert_eq!(id.index() as usize, self.fresh_terms.len());
                self.fresh_terms.push(Some(term));
                self.next_fresh_term += 1;
                retained = RetainedIntroduction::FreshTerm(id);
            }
            Introduced::FreshAtom(id) => {
                self.fresh_atoms.insert(id, handle.step());
                self.next_fresh_atom += 1;
                retained = RetainedIntroduction::FreshAtom(id);
            }
            Introduced::ScopeData(id, scope) => {
                self.insert_scope(id, scope);
                self.next_scope += 1;
                retained = RetainedIntroduction::Scope(id);
            }
            Introduced::OrbitRestriction(transition) => {
                self.orbit_restrictions.commit(transition);
            }
            Introduced::Delete(steps) => {
                for step in &steps {
                    if let Some(lrat) = &mut self.lrat {
                        lrat.delete_step(step.step());
                    }
                    if let Some(introduced) = self.live.remove(step.step()) {
                        self.remove_introduction(introduced);
                    }
                }
            }
            Introduced::DeleteClauses(clauses) => {
                self.lrat
                    .as_mut()
                    .expect("clause deletion is admitted only at Full evidence")
                    .delete_clauses(&clauses);
            }
            Introduced::Final(level) => {
                self.certified = Some(level);
                self.final_step = Some(handle);
                self.state = StreamState::Finalized;
            }
        }
        retained
    }

    fn remove_introduction(&mut self, introduced: RetainedIntroduction) {
        match introduced {
            RetainedIntroduction::FreshTerm(id) => {
                self.fresh_terms[id.index() as usize] = None;
                self.orbit_restrictions.invalidate_terms();
                *self.semantic_terms.get_mut() = SemanticTerms::default();
                self.equality_abstractions.clear();
                self.equality_scratch.get_mut().memo.clear();
            }
            RetainedIntroduction::FreshAtom(id) => {
                self.fresh_atoms.remove(&id);
            }
            RetainedIntroduction::Scope(id) => {
                if let ScopeSubsets::Chain(chain) = &mut self.scope_subsets {
                    chain.retain(|&index| index != id.index() as usize);
                }
                if let Some(scope) = usize::try_from(id.index())
                    .ok()
                    .and_then(|index| self.scopes.get_mut(index))
                {
                    *scope = None;
                }
            }
            RetainedIntroduction::None => {}
        }
    }

    #[cfg(test)]
    pub(super) fn future_handle_for_test(&self) -> AcceptedStepId {
        AcceptedStepId::new(self.stream, StepId::new(self.next_step + 1))
    }

    #[cfg(test)]
    pub(super) fn last_rup_work_for_test(&self) -> RupWork {
        let mut work = self.lrat.as_ref().expect("test checker owns LRAT").work();
        work.scope_queries = self.rup_scope_queries;
        work
    }

    #[cfg(test)]
    pub(crate) fn retained_lrat_literals_for_test(&self) -> usize {
        self.lrat
            .as_ref()
            .expect("test checker owns LRAT")
            .retained_literal_count()
    }

    #[cfg(test)]
    pub(super) fn retained_raw_literals_for_test(&self) -> usize {
        self.live
            .recorded
            .values()
            .flat_map(|step| step.clauses.iter())
            .map(|clause| clause.len())
            .sum()
    }
}

fn sat_and_clauses(
    definition: TermRef,
    operands: impl IntoIterator<Item = (TermRef, bool)>,
    forward: &mut Vec<Vec<(TermRef, bool)>>,
    reverse: &mut Vec<Vec<(TermRef, bool)>>,
) {
    let mut clause = vec![(definition, true)];
    for (atom, sign) in operands {
        forward.push(vec![(definition, false), (atom, sign)]);
        clause.push((atom, !sign));
    }
    reverse.push(clause);
}

fn sat_negate(literal: SatLiteral) -> SatLiteral {
    SatLiteral {
        positive: !literal.positive,
        ..literal
    }
}

fn sat_flip_direction(direction: DefinitionDirection) -> DefinitionDirection {
    match direction {
        DefinitionDirection::Forward => DefinitionDirection::Reverse,
        DefinitionDirection::Reverse => DefinitionDirection::Forward,
        DefinitionDirection::Both => DefinitionDirection::Both,
    }
}

fn check_sat_root_clause(
    clauses: &mut std::slice::Iter<'_, SatClause>,
    literals: impl IntoIterator<Item = Result<SatLiteral, CertificateError>>,
) -> Result<(), CertificateError> {
    let mut clause = clauses
        .next()
        .ok_or(CertificateError::InvalidOriginalRoot)?
        .iter();
    for literal in literals {
        if clause.next() != Some(&literal?) {
            return Err(CertificateError::InvalidOriginalRoot);
        }
    }
    if clause.next().is_some() {
        return Err(CertificateError::InvalidOriginalRoot);
    }
    Ok(())
}

struct DefaultEncodingCheck<'a, 's> {
    checker: &'a CertificateChecker<'s>,
    scope: ScopeId,
    truth: SatLiteral,
    auxiliaries: &'a [(u32, TermRef)],
    used: usize,
    clauses: &'a [SatClause],
    next_clause: usize,
}

impl DefaultEncodingCheck<'_, '_> {
    fn gate(
        &mut self,
        operator: Operator,
        operands: &[SatLiteral],
    ) -> Result<SatLiteral, CertificateError> {
        let &(variable, term) = self
            .auxiliaries
            .get(self.used)
            .ok_or(CertificateError::InvalidDefinition)?;
        if !matches!(term, TermRef::Fresh(_))
            || self.checker.default_gates.contains(&variable)
            || self
                .checker
                .sat_bindings
                .get(variable as usize)
                .map(|&(bound, _)| bound)
                != Some(term)
            || self.used > 0 && self.auxiliaries[self.used - 1].0 >= variable
        {
            return Err(CertificateError::InvalidDefinition);
        }
        let data = self
            .checker
            .term_data(term)
            .ok_or(CertificateError::UnknownTerm)?;
        if data.operator != operator || data.arguments.len() != operands.len() {
            return Err(CertificateError::InvalidDefinition);
        }
        for (arg, &operand) in data.arguments.iter().zip(operands) {
            if self.checker.sat_literal(arg, true, self.scope, &[])? != operand {
                return Err(CertificateError::InvalidDefinition);
            }
        }
        let literal = SatLiteral {
            variable,
            positive: true,
        };
        if self.checker.sat_variables.get(&term) != Some(&literal) {
            return Err(CertificateError::InvalidDefinition);
        }
        self.used += 1;
        Ok(literal)
    }

    fn clause(
        &mut self,
        literals: impl IntoIterator<Item = SatLiteral>,
    ) -> Result<(), CertificateError> {
        let clause = self
            .clauses
            .get(self.next_clause)
            .ok_or(CertificateError::InvalidDefinition)?;
        if !clause.iter().copied().eq(literals) {
            return Err(CertificateError::InvalidDefinition);
        }
        self.next_clause += 1;
        Ok(())
    }

    fn and(
        &mut self,
        operands: &mut Vec<SatLiteral>,
        direction: DefinitionDirection,
    ) -> Result<SatLiteral, CertificateError> {
        if operands.contains(&sat_negate(self.truth)) {
            return Ok(sat_negate(self.truth));
        }
        operands.retain(|&literal| literal != self.truth);
        operands.sort_unstable_by_key(|literal| (literal.variable, !literal.positive));
        operands.dedup();
        if operands
            .windows(2)
            .any(|pair| pair[0].variable == pair[1].variable)
        {
            return Ok(sat_negate(self.truth));
        }
        match operands.as_slice() {
            [] => return Ok(self.truth),
            [literal] => return Ok(*literal),
            _ => {}
        }
        let literal = self.gate(Operator::And, operands)?;
        if direction != DefinitionDirection::Reverse {
            for &operand in operands.iter() {
                self.clause([sat_negate(literal), operand])?;
            }
        }
        if direction != DefinitionDirection::Forward {
            self.clause(std::iter::once(literal).chain(operands.iter().copied().map(sat_negate)))?;
        }
        Ok(literal)
    }

    fn xor(&mut self, left: SatLiteral, right: SatLiteral) -> Result<SatLiteral, CertificateError> {
        if left == right {
            return Ok(sat_negate(self.truth));
        }
        if left == sat_negate(right) {
            return Ok(self.truth);
        }
        if left.variable == self.truth.variable {
            return Ok(if left.positive {
                sat_negate(right)
            } else {
                right
            });
        }
        if right.variable == self.truth.variable {
            return Ok(if right.positive {
                sat_negate(left)
            } else {
                left
            });
        }
        let literal = self.gate(Operator::Xor, &[left, right])?;
        self.clause([sat_negate(literal), left, right])?;
        self.clause([sat_negate(literal), sat_negate(left), sat_negate(right)])?;
        self.clause([literal, sat_negate(left), right])?;
        self.clause([literal, left, sat_negate(right)])?;
        Ok(literal)
    }

    fn ite(
        &mut self,
        condition: SatLiteral,
        then: SatLiteral,
        otherwise: SatLiteral,
        direction: DefinitionDirection,
    ) -> Result<SatLiteral, CertificateError> {
        if condition.variable == self.truth.variable {
            return Ok(if condition.positive { then } else { otherwise });
        }
        if then == otherwise {
            return Ok(then);
        }
        let literal = self.gate(Operator::Ite, &[condition, then, otherwise])?;
        if direction != DefinitionDirection::Reverse {
            self.clause([sat_negate(literal), sat_negate(condition), then])?;
            self.clause([sat_negate(literal), condition, otherwise])?;
        }
        if direction != DefinitionDirection::Forward {
            self.clause([literal, sat_negate(condition), sat_negate(then)])?;
            self.clause([literal, condition, sat_negate(otherwise)])?;
        }
        Ok(literal)
    }
}

type SatSymbolicClauses = Vec<Vec<(TermRef, bool)>>;

fn sat_binary_clauses(
    definition: TermRef,
    left: TermRef,
    right: TermRef,
    equal: bool,
) -> (SatSymbolicClauses, SatSymbolicClauses) {
    (
        vec![
            vec![(definition, false), (left, !equal), (right, true)],
            vec![(definition, false), (left, equal), (right, false)],
        ],
        vec![
            vec![(definition, true), (left, !equal), (right, false)],
            vec![(definition, true), (left, equal), (right, true)],
        ],
    )
}

impl CertificateSink for CertificateChecker<'_> {
    fn submit(&mut self, step: CertificateStep) -> CertificateOutcome {
        self.submit_ref(&step)
    }
}

impl CertificateChecker<'_> {
    pub(crate) fn submit_ref(&mut self, step: &CertificateStep) -> CertificateOutcome {
        self.submit_step(step, true)
    }

    fn submit_step(&mut self, step: &CertificateStep, retain: bool) -> CertificateOutcome {
        if !matches!(step.rule, CertificateRule::TheoryLemma { .. }) {
            self.end_theory_event();
        }
        match self.state {
            StreamState::Poisoned => {
                return CertificateOutcome::Rejected(CertificateError::StreamPoisoned)
            }
            StreamState::Finalized => {
                return CertificateOutcome::Rejected(CertificateError::AlreadyFinalized)
            }
            StreamState::Open => {}
        }
        if !self.binding.capture().same_identity(&step.check) {
            return self.reject(CertificateError::CheckMismatch);
        }
        if step.id.index() != self.next_step {
            return self.reject(CertificateError::StepOutOfOrder {
                expected: self.next_step,
                actual: step.id.index(),
            });
        }
        let Some(next_step) = self.next_step.checked_add(1) else {
            return self.reject(CertificateError::StepIdentityExhausted);
        };
        if !retain
            && (self.requested != UnsatEvidenceLevel::Lemma
                || self.lrat.is_some()
                || !matches!(
                    &step.rule,
                    CertificateRule::TheoryLemma { .. }
                        | CertificateRule::TrustedLearnedClause { .. }
                ))
        {
            return self.reject(CertificateError::EvidenceLevelMismatch);
        }
        let trusted_learned = matches!(&step.rule, CertificateRule::TrustedLearnedClause { .. });
        #[cfg(test)]
        let trusted_learned =
            trusted_learned || matches!(&step.rule, CertificateRule::LearnedLrat { .. });
        if self.requested == UnsatEvidenceLevel::Full && trusted_learned {
            return self.reject(CertificateError::TrustedLearnedClauseAtFull);
        }
        if self.requested != UnsatEvidenceLevel::Full
            && matches!(
                &step.rule,
                CertificateRule::Rup { .. } | CertificateRule::DeleteClauses { .. }
            )
        {
            return self.reject(CertificateError::EvidenceLevelMismatch);
        }
        let mut checked = match self.validate_step(step, retain) {
            Ok(checked) => checked,
            Err(error) => return self.reject(error),
        };
        let packed_clauses = match (&mut self.lrat, checked.prepared.take()) {
            (Some(_), Some(prepared)) => Some(prepared),
            (Some(lrat), None) => match lrat.prepare_clauses(&checked.clauses) {
                Ok(clauses) => Some(clauses),
                Err(error) => return self.reject(error),
            },
            (None, _) => None,
        };
        if packed_clauses.is_some() || checked.clauses.len() != 1 || !checked.clauses[0].is_empty()
        {
            checked.clauses = Box::new([]);
        }
        let handle = AcceptedStepId::new(self.stream, step.id);
        let introduced = self.apply_introduction(handle, &mut checked);
        if let CertificateRule::SatDefinition {
            variable: 0,
            term,
            clauses,
            ..
        } = &step.rule
        {
            if self.term_data(*term).map(|data| data.operator) == Some(Operator::BoolConst(true))
                && clauses.as_ref()
                    == [vec![SatLiteral {
                        variable: 0,
                        positive: true,
                    }]
                    .into_boxed_slice()]
                && !self.sat_truth_established
            {
                self.invalidate_normalization(false);
                self.sat_truth_established = true;
            }
        }
        let validity = checked.validity;
        if let (Some(lrat), Some(clauses)) = (&mut self.lrat, packed_clauses) {
            lrat.register_step(step.id, clauses, validity);
        }
        if retain
            && !matches!(
                &step.rule,
                CertificateRule::Delete { .. } | CertificateRule::DeleteClauses { .. }
            )
        {
            self.live.insert(
                step.id,
                RetainedStep {
                    validity: checked.validity,
                    formula: checked.formula,
                    clauses: checked.clauses,
                    introduced,
                },
            );
        }
        self.next_step = next_step;
        if let Some(proof @ None) = &mut self.theory_event {
            if let CertificateRule::TheoryLemma {
                clause,
                payload,
                scope,
            } = &step.rule
            {
                let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
                *proof = ordered::EventProof::new(clause, literals, steps, *scope);
            }
        }
        #[cfg(test)]
        {
            self.peak_live = self.peak_live.max(self.live.len());
        }
        CertificateOutcome::Accepted(handle)
    }
}

#[cfg(test)]
mod partition_tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;
    use std::cell::Cell;
    use std::time::Duration;

    include!("partition_behavior_tests.rs");

    fn terms(count: usize) -> Vec<ordered::TermKey> {
        let mut session = Session::new();
        let sort = session.declare_sort("PartitionU").unwrap();
        (0..count)
            .map(|index| {
                let declaration = session.declare(format!("p{index}"), &[], sort).unwrap();
                ordered::TermKey::from(QfUfTerm::Term(TermRef::Original(
                    session.apply(declaration, &[]).unwrap(),
                )))
            })
            .collect()
    }

    fn relation(part: &EqualityPartition, terms: &[ordered::TermKey]) -> Vec<Vec<bool>> {
        terms
            .iter()
            .map(|left| {
                terms
                    .iter()
                    .map(|right| {
                        left == right
                            || part
                                .classes
                                .get(left)
                                .zip(part.classes.get(right))
                                .is_some_and(|(a, b)| a == b)
                    })
                    .collect()
            })
            .collect()
    }

    #[test]
    fn partition_materialization_uses_term_order_for_representatives() {
        let terms = terms(6);
        let first = EqualityPartition {
            classes: Rc::new(
                terms
                    .iter()
                    .enumerate()
                    .rev()
                    .map(|(i, &term)| (term, i / 2))
                    .collect(),
            ),
        };
        let second = EqualityPartition {
            classes: Rc::new([(terms[1], 0), (terms[2], 0)].into_iter().collect()),
        };
        let mut scratch = PartitionScratch::default();
        let joined = EqualityPartition::closure_all([&first, &second], &mut scratch, None).unwrap();
        assert!(terms
            .iter()
            .enumerate()
            .all(|(index, term)| scratch.indices[term] == index));
        assert!(joined.classes.keys().copied().eq(terms.iter().copied()));
        assert_eq!(
            joined.classes.values().copied().collect::<Vec<_>>(),
            [0, 0, 0, 0, 4, 4]
        );
        let common = first.common(&first.clone(), &mut scratch, None).unwrap();
        assert!(common.classes.keys().copied().eq(terms.iter().copied()));
        let distinct = EqualityPartition {
            classes: Rc::new((*first.classes).clone()),
        };
        let common = first.common(&distinct, &mut scratch, None).unwrap();
        assert_eq!(
            common.classes.values().copied().collect::<Vec<_>>(),
            [0, 0, 1, 1, 2, 2]
        );
    }

    #[test]
    fn partition_anchors_accept_sparse_class_labels_and_reset_between_parts() {
        let terms = terms(4);
        for class in [0, 1, 4096] {
            let first = EqualityPartition {
                classes: Rc::new([(terms[0], class), (terms[1], class)].into_iter().collect()),
            };
            let second = EqualityPartition {
                classes: Rc::new([(terms[2], class), (terms[3], class)].into_iter().collect()),
            };
            let joined = EqualityPartition::closure_all(
                [&first, &second],
                &mut PartitionScratch::default(),
                None,
            )
            .unwrap();
            assert_eq!(
                relation(&joined, &terms),
                relation(&first, &terms)
                    .iter()
                    .zip(relation(&second, &terms))
                    .map(|(a, b)| a.iter().zip(b).map(|(a, b)| *a || b).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn checker_identity_tables_use_internal_identity_hashing() {
        use crate::certify::CertificateBuilder;
        use std::hash::BuildHasher;

        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let builder = CertificateBuilder::new(&snapshot).unwrap();
        let checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Full,
        )
        .unwrap();
        assert_eq!(checker.occurrence_members.hasher().hash_one(0u64), 0);
        assert_eq!(checker.sat_variables.hasher().hash_one(0u64), 0);
        assert_eq!(checker.sat_equalities.hasher().hash_one(0u64), 0);
        assert_eq!(checker.equality_abstractions.hasher().hash_one(0u64), 0);
        assert_eq!(
            checker
                .semantic_terms
                .borrow()
                .identities
                .hasher()
                .hash_one(0u64),
            0
        );
        let scratch = checker.equality_scratch.borrow();
        assert_eq!(scratch.memo.hasher().hash_one(0u64), 0);
        assert_eq!(scratch.partition.indices.hasher().hash_one(0u64), 0);
        assert_eq!(scratch.partition.intersections.hasher().hash_one(0u64), 0);
    }

    fn join(left: &[Vec<bool>], right: &[Vec<bool>]) -> Vec<Vec<bool>> {
        let mut result = left.to_vec();
        for i in 0..result.len() {
            for j in 0..result.len() {
                result[i][j] |= right[i][j];
            }
        }
        for k in 0..result.len() {
            for i in 0..result.len() {
                for j in 0..result.len() {
                    result[i][j] |= result[i][k] && result[k][j];
                }
            }
        }
        result
    }

    fn meet(left: &[Vec<bool>], right: &[Vec<bool>]) -> Vec<Vec<bool>> {
        left.iter()
            .zip(right)
            .map(|(a, b)| a.iter().zip(b).map(|(a, b)| *a && *b).collect())
            .collect()
    }

    #[test]
    fn partition_algebra_matches_pairwise_closure() {
        let terms = terms(4);
        let mut partitions = Vec::new();
        for a in 0..=0 {
            for b in 0..=a + 1 {
                for c in 0..=b.max(a) + 1 {
                    for d in 0..=c.max(b).max(a) + 1 {
                        let labels = [a, b, c, d];
                        let classes = terms
                            .iter()
                            .enumerate()
                            .filter_map(|(i, &term)| {
                                (labels.iter().filter(|&&label| label == labels[i]).count() > 1)
                                    .then_some((term, labels[i]))
                            })
                            .collect();
                        partitions.push(EqualityPartition {
                            classes: Rc::new(classes),
                        });
                    }
                }
            }
        }
        assert_eq!(partitions.len(), 15);
        let mut scratch = PartitionScratch::default();
        for left in &partitions {
            for right in &partitions {
                let a = relation(left, &terms);
                let b = relation(right, &terms);
                assert_eq!(
                    relation(
                        &EqualityPartition::closure_all([left, right], &mut scratch, None).unwrap(),
                        &terms
                    ),
                    join(&a, &b)
                );
                assert_eq!(
                    relation(&left.common(right, &mut scratch, None).unwrap(), &terms),
                    meet(&a, &b)
                );
                for then_part in &partitions {
                    let c = relation(then_part, &terms);
                    let expected = join(
                        &join(&meet(&b, &c), &meet(&a, &b)),
                        &meet(&join(&a, &c), &b),
                    );
                    let actual = EqualityPartition::case_split(
                        (left, right),
                        then_part,
                        right,
                        &mut scratch,
                        None,
                    )
                    .unwrap();
                    assert_eq!(relation(&actual, &terms), expected);
                }
            }
        }
    }

    fn stopping_control(polls: Rc<Cell<usize>>, limit: usize) -> CheckControl {
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(1)),
                ..CheckLimits::default()
            },
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= limit {
                    Duration::from_millis(1)
                } else {
                    Duration::ZERO
                }
            },
        )
    }

    #[test]
    fn partition_union_and_intersection_stop_inside_construction() {
        let terms = terms(2048);
        let left = EqualityPartition {
            classes: Rc::new(terms.iter().copied().map(|term| (term, 0)).collect()),
        };
        let right = EqualityPartition {
            classes: Rc::new(terms.iter().copied().map(|term| (term, 0)).collect()),
        };
        let mut scratch = PartitionScratch::default();
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(polls.clone(), 128);
        assert!(matches!(
            EqualityPartition::closure_all([&left, &right], &mut scratch, Some(&control)),
            Err(StopReason::TimedOut)
        ));
        assert_eq!(polls.get(), 128);
        assert!(!scratch.parents.is_empty());
        assert!(scratch.parents.len() < terms.len());
        let recovered =
            EqualityPartition::closure_all([&left, &right], &mut scratch, None).unwrap();
        assert_eq!(recovered.classes.len(), terms.len());
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(polls.clone(), 128);
        assert!(matches!(
            left.common(&right, &mut scratch, Some(&control)),
            Err(StopReason::TimedOut)
        ));
        assert_eq!(polls.get(), 128);
        assert!(!scratch.intersections.is_empty());
        assert_eq!(
            left.common(&right, &mut scratch, None)
                .unwrap()
                .classes
                .len(),
            terms.len()
        );
    }

    #[test]
    fn consumed_lemma_steps_reject_active_lrat() {
        use crate::certify::CertificateBuilder;
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for theory in [false, true] {
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker = CertificateChecker::new(
                &snapshot,
                builder.binding().clone(),
                UnsatEvidenceLevel::Lemma,
            )
            .unwrap();
            assert!(checker.lrat.is_some());
            let step = if theory {
                builder.theory_lemma(
                    Box::new([]),
                    TheoryPayload::QfUfOrderedConflict {
                        literals: Box::new([]),
                        steps: Box::new([]),
                    },
                    ScopeId::FULL,
                )
            } else {
                builder.trusted_learned_clause(Box::new([]), ScopeId::FULL)
            };
            assert_eq!(
                checker.submit_consumed(step),
                CertificateOutcome::Rejected(CertificateError::EvidenceLevelMismatch)
            );
            assert_eq!(checker.emitted_step_count(), 0);
            assert_eq!(checker.live_step_count(), 0);
            assert_eq!(checker.certified_level(), None);
            assert_eq!(
                checker.submit(builder.trusted_learned_clause(Box::new([]), ScopeId::FULL)),
                CertificateOutcome::Rejected(CertificateError::StreamPoisoned)
            );
        }
    }
    #[test]
    fn lowered_root_clauses_preserve_order_multiplicity_and_exhaustion() {
        let mut session = Session::new();
        let [p, q] = ["root-p", "root-q"].map(|name| {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let root = session.construct(Operator::Or, &[p, p, q]).unwrap();
        let occurrence = session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let literal = |variable| SatLiteral {
            variable,
            positive: true,
        };
        for mutation in 0..8 {
            let (mut builder, mut checker) =
                crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q]);
            let mut clauses = vec![vec![literal(1), literal(1), literal(2)]];
            match mutation {
                1 => {
                    clauses[0].pop();
                }
                2 => clauses[0].push(literal(2)),
                3 => clauses[0].swap(0, 2),
                4 => {
                    clauses[0].remove(0);
                }
                5 => clauses[0][0].positive = false,
                6 => clauses.push(clauses[0].clone()),
                7 => clauses.clear(),
                _ => {}
            }
            let before = checker.live_step_count();
            let outcome = checker.submit(builder.step(CertificateRule::SatRootLowering {
                occurrence: InputOccurrence::Assertion(occurrence),
                clauses: clauses.into_iter().map(Vec::into_boxed_slice).collect(),
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                mutation == 0
            );
            if mutation != 0 {
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidOriginalRoot)
                );
                assert_eq!(checker.live_step_count(), before);
            }
        }
    }

    #[test]
    fn bound_disjunction_roots_lower_as_the_general_walk_does() {
        let mut session = Session::new();
        let [p, q, r, s] = ["flat-p", "flat-q", "flat-r", "flat-s"].map(|name| {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_s = session.construct(Operator::Not, &[s]).unwrap();
        let pp = session.construct(Operator::Or, &[p, p]).unwrap();
        let qr = session.construct(Operator::Or, &[q, r]).unwrap();
        // No root is an empty disjunction: construction refuses it.
        assert!(session.construct(Operator::Or, &[]).is_err());
        let roots = [
            (session.construct(Operator::Or, &[p, q, r]).unwrap(), true),
            (session.construct(Operator::Or, &[not_p, q]).unwrap(), true),
            (session.construct(Operator::Or, &[p, p, q]).unwrap(), true),
            (
                session.construct(Operator::Or, &[q, not_p, not_p]).unwrap(),
                true,
            ),
            (session.construct(Operator::Or, &[pp, r]).unwrap(), true),
            (session.construct(Operator::Or, &[qr, p]).unwrap(), false),
            (session.construct(Operator::Or, &[p, not_s]).unwrap(), false),
            (session.construct(Operator::And, &[p, q]).unwrap(), false),
            (not_p, false),
            (q, false),
        ];
        for &(root, _) in &roots {
            session.assert(root, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q, r, s]);
        for (term, variable, positive) in [(not_p, 1, false), (pp, 1, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        let clause = |literals: &[i32]| -> SatClause {
            literals
                .iter()
                .map(|&literal| SatLiteral {
                    variable: literal.unsigned_abs(),
                    positive: literal > 0,
                })
                .collect()
        };
        let single = |literals: &[i32]| vec![clause(literals)];
        let candidates = [
            single(&[1, 2, 3]),
            single(&[-1, 2]),
            single(&[1, 1, 2]),
            single(&[2, -1, -1]),
            single(&[1, 3]),
            single(&[]),
            single(&[1, 2]),
            single(&[2, 1]),
            single(&[1, 2, 3, 3]),
            single(&[-1, -2]),
            single(&[1, -3]),
            single(&[2, 3, 1]),
            vec![clause(&[1, 3]), clause(&[1, 3])],
            vec![clause(&[1, 2, 3]), clause(&[])],
            Vec::new(),
        ];
        let mut fast_hits = 0;
        for &(root, flat) in &roots {
            let root = TermRef::Original(root);
            let mut accepted = 0;
            for clauses in &candidates {
                let mut fast_emitted = clauses.iter();
                let fast = checker
                    .check_bound_disjunction_root(root, &mut fast_emitted)
                    .map(|hit| hit.then(|| fast_emitted.next().is_none()));
                let mut general_emitted = clauses.iter();
                let general = checker
                    .check_root_facts(root, &mut general_emitted)
                    .map(|()| general_emitted.next().is_none());
                if fast == Ok(None) {
                    assert!(!flat, "{root:?} {clauses:?}");
                    assert_eq!(fast_emitted.len(), clauses.len());
                } else {
                    assert!(flat, "{root:?} {clauses:?}");
                    fast_hits += 1;
                    assert_eq!(fast, general.map(Some), "{root:?} {clauses:?}");
                }
                accepted += usize::from(general == Ok(true));
            }
            if flat {
                assert_eq!(accepted, 1, "{root:?}");
            }
        }
        assert_eq!(fast_hits, 5 * candidates.len());
    }

    #[test]
    fn equality_abstraction_reuses_signed_children_and_recovers_after_stop() {
        let mut session = Session::new();
        let sort = session.declare_sort("SharedPartitionU").unwrap();
        let [a, b, c] = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let bc = session.construct(Operator::Equal, &[b, c]).unwrap();
        let ac = session.construct(Operator::Equal, &[a, c]).unwrap();
        let shared = session.construct(Operator::And, &[ab, bc]).unwrap();
        let root = session.construct(Operator::And, &[shared, ac]).unwrap();
        let first = session.assert(shared, None).unwrap();
        let second = session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (_, mut checker) = crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[]);
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(polls.clone(), 8);
        assert!(matches!(
            checker.ensure_equality_abstraction(TermRef::Original(root), true, Some(&control)),
            Err(StopReason::TimedOut)
        ));
        assert_eq!(polls.get(), 8);
        assert!(!checker
            .equality_abstractions
            .contains_key(&(TermRef::Original(root), true)));
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(first),
                true,
                TermRef::Original(ac),
                ScopeId::FULL,
            )
            .is_ok());
        let before = checker.equality_scratch.borrow().nodes;
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(second),
                true,
                TermRef::Original(ac),
                ScopeId::FULL,
            )
            .is_ok());
        assert_eq!(checker.equality_scratch.borrow().nodes - before, 2);
        let control = stopping_control(Rc::new(Cell::new(0)), 1);
        assert!(matches!(
            checker.equality_abstraction(TermRef::Original(shared), true, Some(&control)),
            Err(StopReason::TimedOut)
        ));
        let before = checker.equality_scratch.borrow().nodes;
        let negative = checker
            .equality_abstraction(TermRef::Original(shared), false, None)
            .unwrap();
        assert!(negative.classes.is_empty());
        assert!(checker.equality_scratch.borrow().nodes > before);
        checker.invalidate_normalization(false);
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(second),
                true,
                TermRef::Original(ac),
                ScopeId::FULL,
            )
            .is_ok());
    }

    #[test]
    fn implied_partition_cannot_reuse_semantic_ids_after_deletion() {
        for restore_epoch in [false, true] {
            let mut s = Session::new();
            let u = s.declare_sort("PartitionU").unwrap();
            let [a, b, c, d] = ["a", "b", "c", "d"].map(|n| {
                let dec = s.declare(n, &[], u).unwrap();
                s.apply(dec, &[]).unwrap()
            });
            let pd = s.declare("p", &[], s.bool_sort()).unwrap();
            let p = s.apply(pd, &[]).unwrap();
            let np = s.construct(Operator::Not, &[p]).unwrap();
            let nnp = s.construct(Operator::Not, &[np]).unwrap();
            let nnnp = s.construct(Operator::Not, &[nnp]).unwrap();
            let ab = s.construct(Operator::Equal, &[a, b]).unwrap();
            let cd = s.construct(Operator::Equal, &[c, d]).unwrap();
            let source = s.assert(ab, None).unwrap();
            for root in [cd, nnnp] {
                s.assert(root, None).unwrap();
            }
            let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) =
                crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p]);
            let old_epoch = checker.semantic_terms.borrow().normalization_epoch;
            assert_eq!(old_epoch, 3);
            assert!(matches!(
                checker.submit(builder.qf_uf_implied_equality(
                    InputOccurrence::Assertion(source),
                    true,
                    TermRef::Original(ab),
                    ScopeId::FULL
                )),
                CertificateOutcome::Accepted(_)
            ));
            let (_, fresh) = builder.fresh_term(
                snapshot.bool_sort(),
                Operator::BoolConst(false),
                Box::new([]),
            );
            let CertificateOutcome::Accepted(handle) = checker.submit(fresh) else {
                panic!("fresh");
            };
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::Delete {
                    steps: vec![handle].into_boxed_slice()
                })),
                CertificateOutcome::Accepted(_)
            ));
            if restore_epoch {
                for (term, positive) in [(np, false), (nnp, true), (nnnp, false)] {
                    assert!(matches!(
                        checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                            term: TermRef::Original(term),
                            literal: SatLiteral {
                                variable: 1,
                                positive
                            }
                        })),
                        CertificateOutcome::Accepted(_)
                    ));
                }
                assert_eq!(
                    checker.semantic_terms.borrow().normalization_epoch,
                    old_epoch
                );
            }
            assert_eq!(
                checker.submit(builder.qf_uf_implied_equality(
                    InputOccurrence::Assertion(source),
                    true,
                    TermRef::Original(cd),
                    ScopeId::FULL
                )),
                CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
            );
        }
    }
    #[test]
    fn implied_partition_rechecks_truth_establishment() {
        let mut session = Session::new();
        let sort = session.declare_sort("TruthPartitionU").unwrap();
        let truth = session.bool_const(true).unwrap();
        let [a, b, c] = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let conditional = session.construct(Operator::Ite, &[truth, a, b]).unwrap();
        let source_term = session
            .construct(Operator::Equal, &[conditional, c])
            .unwrap();
        let source = session.assert(source_term, None).unwrap();
        let good = session.construct(Operator::Equal, &[a, c]).unwrap();
        let bad = session.construct(Operator::Equal, &[b, c]).unwrap();
        for term in [good, bad] {
            let negative = session.construct(Operator::Not, &[term]).unwrap();
            let tautology = session.construct(Operator::Or, &[term, negative]).unwrap();
            session.assert(tautology, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = crate::certify::CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Full,
        )
        .unwrap();
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(truth),
            })),
            CertificateOutcome::Accepted(_)
        ));
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(good),
                ScopeId::FULL,
            )
            .is_err());
        assert!(matches!(
            checker.submit(
                builder.step(CertificateRule::SatDefinition {
                    variable: 0,
                    term: TermRef::Original(truth),
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: vec![vec![SatLiteral {
                        variable: 0,
                        positive: true,
                    }]
                    .into_boxed_slice()]
                    .into_boxed_slice(),
                    scope: ScopeId::FULL,
                })
            ),
            CertificateOutcome::Accepted(_)
        ));
        assert!(matches!(
            checker.submit(builder.qf_uf_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(good),
                ScopeId::FULL,
            )),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            checker.submit(builder.qf_uf_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(bad),
                ScopeId::FULL,
            )),
            CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
        );
    }

    #[test]
    fn implied_stable_partition_survives_unrelated_checked_bindings() {
        let mut session = Session::new();
        let sort = session.declare_sort("StablePartitionU").unwrap();
        let [a, b, c] = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let equality = session.construct(Operator::Equal, &[a, b]).unwrap();
        let source = session.assert(equality, None).unwrap();
        let unrelated = session.construct(Operator::Equal, &[a, c]).unwrap();
        session.assert(unrelated, None).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let mut atoms = Vec::new();
        for name in ["stable-p", "stable-q"] {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            let atom = session.apply(declaration, &[]).unwrap();
            let negative = session.construct(Operator::Not, &[atom]).unwrap();
            let positive = session.construct(Operator::Not, &[negative]).unwrap();
            let default_alias = session.construct(Operator::Or, &[falsity, atom]).unwrap();
            session.assert(positive, None).unwrap();
            session.assert(default_alias, None).unwrap();
            atoms.push((atom, negative, positive, default_alias));
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[]);
        let check = |checker: &mut CertificateChecker<'_>| {
            assert!(checker
                .check_implied_equality(
                    InputOccurrence::Assertion(source),
                    true,
                    TermRef::Original(equality),
                    ScopeId::FULL,
                )
                .is_ok());
            assert!(checker
                .check_implied_equality(
                    InputOccurrence::Assertion(source),
                    true,
                    TermRef::Original(unrelated),
                    ScopeId::FULL,
                )
                .is_err());
            assert_eq!(checker.abstraction_builds, 1);
        };
        check(&mut checker);
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(falsity),
                literal: SatLiteral {
                    variable: 0,
                    positive: false
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: Box::new([]),
                scope: ScopeId::FULL,
            })),
            CertificateOutcome::Accepted(_)
        ));
        check(&mut checker);
        for (index, (atom, negative, positive, default_alias)) in atoms.into_iter().enumerate() {
            let variable = index as u32 + 1;
            for rule in [
                CertificateRule::SatAtom {
                    variable,
                    term: TermRef::Original(atom),
                },
                CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(negative),
                    literal: SatLiteral {
                        variable,
                        positive: false,
                    },
                },
                CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(positive),
                    literal: SatLiteral {
                        variable,
                        positive: true,
                    },
                },
                CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(default_alias),
                    literal: SatLiteral {
                        variable,
                        positive: true,
                    },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                },
            ] {
                assert!(matches!(
                    checker.submit(builder.step(rule)),
                    CertificateOutcome::Accepted(_)
                ));
                check(&mut checker);
            }
        }
    }

    #[test]
    fn implied_partition_tracks_unstable_endpoints_removed_by_intersection() {
        let mut session = Session::new();
        let sort = session.declare_sort("IntersectionPartitionU").unwrap();
        let declaration = session
            .declare("intersection-p", &[], session.bool_sort())
            .unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let alias = session.construct(Operator::Or, &[falsity, p]).unwrap();
        let [a, b] = ["a", "b"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let f = session
            .declare("intersection-f", &[session.bool_sort()], sort)
            .unwrap();
        let fp = session.apply(f, &[p]).unwrap();
        let fa = session.apply(f, &[alias]).unwrap();
        let good = session.construct(Operator::Equal, &[fp, a]).unwrap();
        let aliased = session.construct(Operator::Equal, &[fa, a]).unwrap();
        let disjunction = session.construct(Operator::Or, &[good, aliased]).unwrap();
        let source = session.assert(disjunction, None).unwrap();
        let bad = session.construct(Operator::Equal, &[fp, b]).unwrap();
        session.assert(bad, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p]);
        let warm = checker
            .equality_abstraction(TermRef::Original(disjunction), true, None)
            .unwrap();
        assert!(!warm.normalization_stable);
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(good),
                ScopeId::FULL,
            )
            .is_err());
        assert_eq!(checker.abstraction_builds, 1);
        for (term, variable, positive) in [(falsity, 0, false), (alias, 1, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(good),
                ScopeId::FULL,
            )
            .is_ok());
        assert!(checker
            .check_implied_equality(
                InputOccurrence::Assertion(source),
                true,
                TermRef::Original(bad),
                ScopeId::FULL,
            )
            .is_err());
        assert_eq!(checker.abstraction_builds, 2);
    }

    #[test]
    fn implied_partition_rechecks_late_aliases_and_epoch_wrap() {
        for (wrap, composite) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut s = Session::new();
            let u = s.declare_sort("LatePartitionU").unwrap();
            let pd = s.declare("p", &[], s.bool_sort()).unwrap();
            let p = s.apply(pd, &[]).unwrap();
            let np = s.construct(Operator::Not, &[p]).unwrap();
            let nnp = s.construct(Operator::Not, &[np]).unwrap();
            let ad = s.declare("a", &[], u).unwrap();
            let a = s.apply(ad, &[]).unwrap();
            let f = s.declare("f", &[s.bool_sort()], u).unwrap();
            let fp = s.apply(f, &[p]).unwrap();
            let fnp = s.apply(f, &[np]).unwrap();
            let fa = s.apply(f, &[nnp]).unwrap();
            let source_leaf = s.construct(Operator::Equal, &[fa, a]).unwrap();
            let source_term = if composite {
                let negative = s.construct(Operator::Not, &[source_leaf]).unwrap();
                s.construct(Operator::Not, &[negative]).unwrap()
            } else {
                source_leaf
            };
            let good = s.construct(Operator::Equal, &[fp, a]).unwrap();
            let bad = s.construct(Operator::Equal, &[fnp, a]).unwrap();
            let source = s.assert(source_term, None).unwrap();
            for root in [good, bad] {
                s.assert(root, None).unwrap();
            }
            let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) =
                crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p]);
            let warm = checker
                .equality_abstraction(TermRef::Original(source_leaf), true, None)
                .unwrap();
            assert!(!warm.normalization_stable);
            for _ in 0..2 {
                assert!(checker
                    .check_implied_equality(
                        InputOccurrence::Assertion(source),
                        true,
                        TermRef::Original(good),
                        ScopeId::FULL
                    )
                    .is_err());
            }
            for (term, positive) in [(np, false), (nnp, true)] {
                if wrap {
                    checker.semantic_terms.get_mut().normalization_epoch = u64::MAX;
                }
                assert!(matches!(
                    checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                        term: TermRef::Original(term),
                        literal: SatLiteral {
                            variable: 1,
                            positive
                        }
                    })),
                    CertificateOutcome::Accepted(_)
                ));
            }
            for _ in 0..2 {
                assert!(checker
                    .check_implied_equality(
                        InputOccurrence::Assertion(source),
                        true,
                        TermRef::Original(good),
                        ScopeId::FULL
                    )
                    .is_ok());
                assert!(checker
                    .check_implied_equality(
                        InputOccurrence::Assertion(source),
                        true,
                        TermRef::Original(bad),
                        ScopeId::FULL
                    )
                    .is_err());
            }
        }
    }
    #[test]
    fn implied_semantic_applications_preserve_variable_order_and_declaration() {
        let mut s = Session::new();
        let u = s.declare_sort("ApplicationsReviewU").unwrap();
        let [p, q] = ["p", "q"].map(|n| {
            let d = s.declare(n, &[], s.bool_sort()).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let np = s.construct(Operator::Not, &[p]).unwrap();
        let nnp = s.construct(Operator::Not, &[np]).unwrap();
        let ad = s.declare("a", &[], u).unwrap();
        let a = s.apply(ad, &[]).unwrap();
        let f = s.declare("f", &[s.bool_sort(), s.bool_sort()], u).unwrap();
        let g = s.declare("g", &[s.bool_sort(), s.bool_sort()], u).unwrap();
        let src = s.apply(f, &[nnp, q]).unwrap();
        let source_term = s.construct(Operator::Equal, &[src, a]).unwrap();
        let source = s.assert(source_term, None).unwrap();
        let mut cases = Vec::new();
        for (decl, args, expected) in [
            (f, [p, q], true),
            (f, [np, q], false),
            (f, [q, p], false),
            (f, [p, p], false),
            (g, [p, q], false),
        ] {
            let app = s.apply(decl, &args).unwrap();
            let target = s.construct(Operator::Equal, &[app, a]).unwrap();
            s.assert(target, None).unwrap();
            cases.push((target, expected));
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q]);
        for (term, positive) in [(np, false), (nnp, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(term),
                    literal: SatLiteral {
                        variable: 1,
                        positive
                    }
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        for (target, expected) in cases {
            assert_eq!(
                checker
                    .check_implied_equality(
                        InputOccurrence::Assertion(source),
                        true,
                        TermRef::Original(target),
                        ScopeId::FULL
                    )
                    .is_ok(),
                expected,
                "target {target:?}"
            );
        }
    }
}

#[cfg(test)]
mod encoding_scratch_tests {
    use super::super::CertificateBuilder;
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;

    #[test]
    fn congruence_application_requires_checked_positive_boolean_aliases() {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let p = session.declare("alias-p", &[], sort).unwrap();
        let q = session.declare("alias-q", &[], sort).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let q = session.apply(q, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let alias = session.construct(Operator::Not, &[not_p]).unwrap();
        let gate = session.construct(Operator::And, &[p, q]).unwrap();
        let gate_alias = session.construct(Operator::Or, &[gate, gate]).unwrap();
        for root in [alias, gate_alias] {
            session.assert(root, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q, gate]);
        let term = TermRef::Original;
        assert!(checker
            .congruence_application(checker.term_data(term(alias)).unwrap())
            .is_err());
        for (root, variable, positive) in
            [(not_p, 1, false), (alias, 1, true), (gate_alias, 3, true)]
        {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                    term: term(root),
                    literal: SatLiteral { variable, positive },
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        assert_eq!(
            checker
                .congruence_application(checker.term_data(term(alias)).unwrap())
                .unwrap()
                .operator,
            snapshot.term(p).unwrap().operator
        );
        for root in [not_p, gate_alias] {
            assert!(matches!(
                checker.congruence_application(checker.term_data(term(root)).unwrap()),
                Err(CertificateError::InvalidQfUfWitness)
            ));
        }
        assert!(checker
            .congruence_arguments(
                checker.term_data(term(alias)).unwrap(),
                checker.term_data(term(q)).unwrap(),
            )
            .is_err());
        let mut foreign = Session::new();
        assert!(checker
            .term_data(term(foreign.bool_const(true).unwrap()))
            .is_none());
    }

    #[test]
    fn negative_boolean_application_alias_cannot_prove_false_lemma() {
        for requested in [UnsatEvidenceLevel::Lemma, UnsatEvidenceLevel::Full] {
            let mut session = Session::new();
            let sort = session.bool_sort();
            let p = session.declare("negative-p", &[], sort).unwrap();
            let p = session.apply(p, &[]).unwrap();
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            session.assert(not_p, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker =
                CertificateChecker::new(&snapshot, builder.binding().clone(), requested).unwrap();
            let term = TermRef::Original;
            for rule in [
                CertificateRule::SatAtom {
                    variable: 0,
                    term: term(p),
                },
                CertificateRule::SatLiteralAlias {
                    term: term(not_p),
                    literal: SatLiteral {
                        variable: 0,
                        positive: false,
                    },
                },
            ] {
                assert!(matches!(
                    checker.submit(builder.step(rule)),
                    CertificateOutcome::Accepted(_)
                ));
            }
            let nodes = [QfUfNode::Term(term(p)), QfUfNode::Term(term(not_p))];
            let step = builder.step(CertificateRule::TheoryLemma {
                clause: vec![
                    Literal::positive(AtomRef::SatVariable(0)),
                    Literal::positive(AtomRef::SatVariable(0)),
                ]
                .into_boxed_slice(),
                payload: super::super::TheoryPayload::QfUfOrderedConflict {
                    literals: nodes.to_vec().into_boxed_slice(),
                    steps: vec![super::super::QfUfOrderedStep::Congruence {
                        left: nodes[1],
                        right: nodes[0],
                        swapped: false,
                    }]
                    .into_boxed_slice(),
                },
                scope: ScopeId::FULL,
            });
            assert_eq!(
                checker.submit(step),
                CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
            );
        }
    }

    #[test]
    fn semantic_scratch_recomputes_unbound_aliases_and_wraps_epoch() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("scratch-U").unwrap();
        let p = session.declare("scratch-p", &[], bool_sort).unwrap();
        let q = session.declare("scratch-q", &[], bool_sort).unwrap();
        let f = session.declare("scratch-f", &[bool_sort], sort).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let q = session.apply(q, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let alias = session.construct(Operator::Not, &[not_p]).unwrap();
        let left = session.apply(f, &[p]).unwrap();
        let right = session.apply(f, &[alias]).unwrap();
        let different = session.apply(f, &[q]).unwrap();
        for sides in [[left, right], [right, different]] {
            let equality = session.construct(Operator::Equal, &sides).unwrap();
            session.assert(equality, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Lemma,
        )
        .unwrap();
        let term = TermRef::Original;
        assert!(!checker.same_sat_term(term(left), term(right)).unwrap());
        let wrong_identity = checker.sat_semantic_identity(term(right)).unwrap();
        {
            let mut scratch = checker.semantic_scratch.borrow_mut();
            scratch.epoch = 0;
            scratch.insert(
                term(different),
                snapshot.term_table(),
                (wrong_identity, false),
            );
            scratch.epoch = u64::MAX;
        }
        assert_ne!(
            checker.sat_semantic_identity(term(different)).unwrap(),
            wrong_identity
        );
        for (variable, atom) in [(0, p), (1, q)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatAtom {
                    variable,
                    term: term(atom)
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        assert!(!checker.same_sat_term(term(left), term(right)).unwrap());
        for (alias, positive) in [(not_p, false), (alias, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                    term: term(alias),
                    literal: SatLiteral {
                        variable: 0,
                        positive
                    }
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        assert!(checker.same_sat_term(term(left), term(right)).unwrap());
        assert!(!checker.same_sat_term(term(right), term(different)).unwrap());
    }

    #[test]
    fn junction_scratch_preserves_bound_prefix_order_and_binding_changes() {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let mut atoms = Vec::new();
        for name in ["scratch-a", "scratch-b", "scratch-c", "scratch-d"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            atoms.push(session.apply(declaration, &[]).unwrap());
        }
        let inner = session
            .construct(Operator::And, &[atoms[1], atoms[2]])
            .unwrap();
        let root = session
            .construct(Operator::And, &[atoms[0], inner, atoms[3]])
            .unwrap();
        let other = session
            .construct(Operator::And, &[atoms[2], atoms[1]])
            .unwrap();
        for source in [root, other] {
            session.assert(source, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Lemma,
        )
        .unwrap();
        let term = TermRef::Original;
        for (variable, &atom) in atoms.iter().enumerate() {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatAtom {
                    variable: variable as u32,
                    term: term(atom)
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        for source in [root, other, root] {
            let expected = if source == root {
                vec![atoms[0], atoms[3], atoms[1], atoms[2]]
            } else {
                vec![atoms[2], atoms[1]]
            };
            assert_eq!(
                checker
                    .sat_junction_arguments(term(source))
                    .unwrap()
                    .iter()
                    .collect::<Vec<_>>(),
                expected.into_iter().map(term).collect::<Vec<_>>()
            );
        }
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::SatAtom {
                variable: 4,
                term: term(inner)
            })),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            checker
                .sat_junction_arguments(term(root))
                .unwrap()
                .iter()
                .collect::<Vec<_>>(),
            [atoms[0], inner, atoms[3]].map(term)
        );
    }
}

#[cfg(test)]
#[path = "orbit_alias_verify_tests.rs"]
mod orbit_alias_verify_tests;

#[cfg(test)]
mod retained_step_tests {
    use super::*;

    #[test]
    fn retained_steps_return_exactly_what_each_step_retained() {
        let full = ClauseValidity::Scope(ScopeId::FULL);
        let scoped = ClauseValidity::Scope(ScopeId::new(3));
        let member = ClauseValidity::Occurrence(ScopeMemberId::new(0));
        let formula = TermRef::Fresh(FreshTermId::new(7));
        let shapes = [
            (0, full, None, 0, None),
            (1, scoped, None, 0, None),
            (2, member, None, 0, None),
            (64, full, Some(formula), 0, None),
            (65, full, None, 1, None),
            (130, full, None, 0, Some(FreshAtomId::new(2))),
            (1_000, full, None, 0, None),
        ];
        let mut steps = RetainedSteps::default();
        for &(id, validity, formula, clauses, atom) in &shapes {
            steps.insert(
                StepId::new(id),
                RetainedStep {
                    validity,
                    formula,
                    clauses: vec![Clause::default(); clauses].into_boxed_slice(),
                    introduced: atom.map_or(RetainedIntroduction::None, |atom| {
                        RetainedIntroduction::FreshAtom(atom)
                    }),
                },
            );
        }
        assert_eq!(steps.len(), shapes.len());
        assert_eq!(steps.recorded.len(), shapes.len() - 2);
        for absent in [3, 63, 66, 129, 999, 1_001, 1_000_000] {
            assert!(steps.get(StepId::new(absent)).is_none());
            assert!(steps.remove(StepId::new(absent)).is_none());
        }
        for (removed, &(id, validity, formula, clauses, atom)) in shapes.iter().enumerate() {
            let id = StepId::new(id);
            let step = steps.get(id).unwrap();
            assert_eq!(step.validity, validity);
            assert_eq!(step.formula, formula);
            assert_eq!(step.clauses.len(), clauses);
            let introduced = steps.remove(id).unwrap();
            match atom {
                Some(atom) => assert!(
                    matches!(introduced, RetainedIntroduction::FreshAtom(other) if other == atom)
                ),
                None => assert!(matches!(introduced, RetainedIntroduction::None)),
            }
            assert!(steps.get(id).is_none());
            assert!(steps.remove(id).is_none());
            assert_eq!(steps.len(), shapes.len() - removed - 1);
        }
        assert_eq!(steps.recorded.len(), 0);
    }
}

// Compiled for tests until session dispatch reaches the lemma import, its one caller.
#[cfg(test)]
#[path = "theory_lemma_preflight.rs"]
mod theory_lemma_preflight;

#[path = "checker_capture.rs"]
mod checker_capture;
pub(crate) use checker_capture::AcceptedFinal;
