use crate::conflict::{CheckedTheoryTransport, RetainedTheoryTransport};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
#[cfg(test)]
use std::sync::Weak;

use crate::check_control::{CheckControl, ProducerFailure, ResourceKind, StopReason};
#[cfg(feature = "proofs")]
use crate::conflict::ProofStore;
use crate::conflict::{check_certificate_controlled, AnalyzedConflict, ConflictError};
use crate::encoding::{Clause, ClauseId, Literal, Variable};
use crate::encoding_check::CheckedEncoding;
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::query::QueryCaptureIdentity;
use crate::theory_clause::CheckedTheoryClause;

static NEXT_KERNEL: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct KernelId(u64);

impl KernelId {
    fn allocate_from(counter: &AtomicU64) -> Result<Self, KernelError> {
        counter
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .map(Self)
            .map_err(|_| KernelError::IdentityExhausted)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum KernelError {
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CaptureRebindError {
    WrongCapture,
    ChangedSource,
    ChangedProofOrigins,
    RetainedTheoryUnsupported,
}

#[derive(Clone, Debug)]
pub(crate) struct KernelIdentity {
    id: KernelId,
    snapshot: QueryCaptureIdentity,
}

impl KernelIdentity {
    pub(crate) fn same_kernel(&self, other: &Self) -> bool {
        self.id == other.id
    }

    pub(crate) fn id(&self) -> KernelId {
        self.id
    }

    pub(crate) fn same_capture(&self, checked: &CheckedEncoding) -> bool {
        self.snapshot.same_capture(checked.encoding().snapshot())
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum SatClauseId {
    Source(ClauseId),
    Learned(u64),
    DelayedTheory(u64),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct OccurrenceId(u64);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AssignmentError {
    NoDecisionLevel,
    AlreadyAssigned(OccurrenceId),
    Contradiction(OccurrenceId),
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BacktrackError {
    UnknownLevel,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReasonError {
    StaleOccurrence,
    InvalidPrefix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Propagation {
    FixedPoint,
    Conflict(SatClauseId),
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PropagationStep {
    Assigned(AssignmentEvent),
    FixedPoint,
    Conflict(SatClauseId),
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LearnError {
    InvalidCertificate(ConflictError),
    NotAsserting,
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheoryRegisterError {
    WrongCapture,
    WrongSource,
    WrongPrefix,
    InvalidClause,
    IdentityExhausted,
    InvalidProof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheoryClauseStatus {
    Satisfied,
    Open,
    Unit(OccurrenceId),
    Conflict,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseEvaluation {
    Satisfied,
    Open,
    Unit(Literal),
    Conflict,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TheoryRegistration {
    pub id: SatClauseId,
    pub status: TheoryClauseStatus,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LearnedEvent {
    pub id: SatClauseId,
    pub occurrence: OccurrenceId,
    pub backjump_level: usize,
    pub backtrack: BacktrackEvent,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AssignmentEvent {
    pub kernel: KernelId,
    pub occurrence: OccurrenceId,
    pub literal: Literal,
    pub level: usize,
    pub reason: Option<SatClauseId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BacktrackEvent {
    pub level: usize,
    pub removed: Vec<AssignmentEvent>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ReasonEvidence<'a> {
    pub clause: SatClauseId,
    pub raw_clause: Option<&'a Clause>,
    pub operational_clause: &'a [Literal],
    pub earlier_false: Vec<OccurrenceId>,
    #[cfg(feature = "proofs")]
    pub proof_source: Option<ClauseId>,
}

enum ClauseBody {
    Source(Clause),
    Learned(Vec<Literal>),
    Theory(Arc<CheckedTheoryClause>),
    #[cfg(test)]
    Test(Vec<Literal>),
}

impl ClauseBody {
    fn literals(&self) -> &[Literal] {
        match self {
            Self::Source(clause) => &clause.literals,
            Self::Learned(literals) => literals,
            Self::Theory(clause) => clause.body(),
            #[cfg(test)]
            Self::Test(literals) => literals,
        }
    }

    fn source(&self) -> Option<&Clause> {
        match self {
            Self::Source(clause) => Some(clause),
            Self::Learned(_) => None,
            Self::Theory(_) => None,
            #[cfg(test)]
            Self::Test(_) => None,
        }
    }

    fn theory(&self) -> Option<&Arc<CheckedTheoryClause>> {
        match self {
            Self::Theory(clause) => Some(clause),
            _ => None,
        }
    }
}

pub(crate) struct ClauseOrigin {
    id: SatClauseId,
    body: ClauseBody,
    operational: Option<Vec<Literal>>,
    #[cfg(feature = "proofs")]
    proof_source: Option<ClauseId>,
    transport: Option<Arc<RetainedTheoryTransport>>,
}

#[derive(Clone)]
pub(crate) struct RetainedClause(Arc<ClauseOrigin>);

#[cfg(test)]
pub(crate) struct ClauseOwnershipProbe {
    origin: Weak<ClauseOrigin>,
    transport: Option<Weak<RetainedTheoryTransport>>,
}

#[cfg(test)]
impl ClauseOwnershipProbe {
    pub(crate) fn live(&self) -> (usize, usize) {
        (
            usize::from(self.origin.strong_count() > 0),
            usize::from(
                self.transport
                    .as_ref()
                    .is_some_and(|transport| transport.strong_count() > 0),
            ),
        )
    }
}

impl RetainedClause {
    #[cfg(test)]
    pub(crate) fn theory_for_test(id: u64, theory: Arc<CheckedTheoryClause>) -> Self {
        Self(Arc::new(ClauseOrigin {
            id: SatClauseId::DelayedTheory(id),
            operational: Some(theory.body().to_vec()),
            body: ClauseBody::Theory(theory),
            proof_source: None,
            transport: None,
        }))
    }

    pub(crate) fn into_theory(self) -> Option<Arc<CheckedTheoryClause>> {
        let origin = Arc::into_inner(self.0)?;
        match origin.body {
            ClauseBody::Theory(theory) => Some(theory),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn forged_source_for_test(
        id: ClauseId,
        source: Clause,
        #[cfg(feature = "proofs")] proof_source: Option<ClauseId>,
    ) -> Self {
        Self(Arc::new(ClauseOrigin {
            id: SatClauseId::Source(id),
            body: ClauseBody::Source(source),
            operational: None,
            #[cfg(feature = "proofs")]
            proof_source,
            transport: None,
        }))
    }

    #[cfg(test)]
    pub(crate) fn ownership_probe(&self) -> ClauseOwnershipProbe {
        ClauseOwnershipProbe {
            origin: Arc::downgrade(&self.0),
            transport: self.0.transport.as_ref().map(Arc::downgrade),
        }
    }

    pub fn id(&self) -> SatClauseId {
        self.0.id
    }

    pub fn source(&self) -> Option<&Clause> {
        self.0.body.source()
    }

    pub fn is_checked_learned(&self) -> bool {
        matches!(self.0.body, ClauseBody::Learned(_))
    }

    pub(crate) fn checked_theory(&self) -> Option<&Arc<CheckedTheoryClause>> {
        self.0.body.theory()
    }

    pub fn literals(&self) -> &[Literal] {
        self.0.body.literals()
    }

    pub fn operational(&self) -> Option<&[Literal]> {
        self.0.operational.as_deref()
    }

    pub fn same_origin(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn transported_to(&self, checked: &CheckedEncoding) -> bool {
        self.0.transport.as_ref().is_some_and(|transport| {
            transport.same_receiving_capture(checked)
                && transport.matches_clause(self)
                && transport.matches_origin(&self.0)
        })
    }

    #[cfg(feature = "proofs")]
    pub fn proof_source(&self) -> Option<ClauseId> {
        self.0.proof_source
    }
}

struct ClauseState {
    origin: Arc<ClauseOrigin>,
    watched: [usize; 2],
}

#[derive(Clone, Copy)]
struct Watch {
    clause: SatClauseId,
    slot: usize,
}

struct PendingWatches {
    source_index: usize,
    false_literal: Literal,
    pending: Vec<Watch>,
    retained: Vec<Watch>,
}

struct TrailEntry {
    event: AssignmentEvent,
    reason: Option<Arc<ClauseOrigin>>,
}

pub(crate) struct SatKernel {
    identity: KernelIdentity,
    clauses: HashMap<SatClauseId, ClauseState>,
    clause_order: Vec<SatClauseId>,
    watches: HashMap<Literal, Vec<Watch>>,
    units: Vec<SatClauseId>,
    empties: Vec<SatClauseId>,
    trail: Vec<TrailEntry>,
    assigned: HashMap<Variable, usize>,
    occurrences: HashMap<OccurrenceId, usize>,
    level_starts: Vec<usize>,
    propagation_head: usize,
    unit_head: usize,
    pending_watches: Option<PendingWatches>,
    next_occurrence: Option<u64>,
    next_learned: Option<u64>,
    next_theory: Option<u64>,
    discard_only: Option<StopReason>,
    #[cfg(test)]
    watch_visits: usize,
}

impl SatKernel {
    pub fn new(checked: &CheckedEncoding) -> Self {
        Self::try_new(checked).expect("SAT kernel identity exhausted")
    }

    pub(crate) fn try_new(checked: &CheckedEncoding) -> Result<Self, KernelError> {
        match Self::try_new_inner(checked, None) {
            Ok(kernel) => Ok(kernel),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded construction cannot stop"),
        }
    }

    pub(crate) fn try_new_controlled(
        checked: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<KernelError>> {
        Self::try_new_inner(checked, Some(control))
    }

    fn try_new_inner(
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<KernelError>> {
        poll(control).map_err(ProducerFailure::Stopped)?;
        let id = KernelId::allocate_from(&NEXT_KERNEL).map_err(|error| match control {
            Some(control) => ProducerFailure::Stopped(
                control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
            ),
            None => ProducerFailure::Invalid(error),
        })?;
        let mut kernel = Self {
            identity: KernelIdentity {
                id,
                snapshot: checked.encoding().snapshot().capture_identity(),
            },
            clauses: HashMap::new(),
            clause_order: Vec::new(),
            watches: HashMap::new(),
            units: Vec::new(),
            empties: Vec::new(),
            trail: Vec::new(),
            assigned: HashMap::new(),
            occurrences: HashMap::new(),
            level_starts: Vec::new(),
            propagation_head: 0,
            unit_head: 0,
            pending_watches: None,
            next_occurrence: Some(1),
            next_learned: Some(1),
            next_theory: Some(1),
            discard_only: None,
            #[cfg(test)]
            watch_visits: 0,
        };
        #[cfg(feature = "proofs")]
        let mut origins = checked
            .checked_origins()
            .map(|source| source.iter().copied());
        for clause in checked.encoding().clauses() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            kernel
                .insert_source(
                    clause.clone(),
                    #[cfg(feature = "proofs")]
                    origins.as_mut().and_then(Iterator::next),
                    control,
                )
                .map_err(ProducerFailure::Stopped)?;
        }
        Ok(kernel)
    }

    fn insert_source(
        &mut self,
        raw: Clause,
        #[cfg(feature = "proofs")] proof_source: Option<ClauseId>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let id = SatClauseId::Source(raw.id);
        self.insert_clause_inner(
            id,
            ClauseBody::Source(raw),
            #[cfg(feature = "proofs")]
            proof_source,
            control,
        )
    }

    fn insert_clause(
        &mut self,
        id: SatClauseId,
        body: ClauseBody,
        #[cfg(feature = "proofs")] proof_source: Option<ClauseId>,
    ) {
        self.insert_clause_inner(
            id,
            body,
            #[cfg(feature = "proofs")]
            proof_source,
            None,
        )
        .expect("unbounded insertion cannot stop");
    }

    fn insert_clause_inner(
        &mut self,
        id: SatClauseId,
        body: ClauseBody,
        #[cfg(feature = "proofs")] proof_source: Option<ClauseId>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        self.assert_live();
        let (origin, watched) = self.prepare_clause(
            id,
            body,
            #[cfg(feature = "proofs")]
            proof_source,
            self.trail.len(),
            control,
        )?;
        self.commit_clause(origin, watched);
        Ok(())
    }

    fn prepare_clause(
        &self,
        id: SatClauseId,
        body: ClauseBody,
        #[cfg(feature = "proofs")] proof_source: Option<ClauseId>,
        trail_cut: usize,
        control: Option<&CheckControl>,
    ) -> Result<(Arc<ClauseOrigin>, [usize; 2]), StopReason> {
        let operational = normalize_inner(body.literals(), control)?;
        let origin = Arc::new(ClauseOrigin {
            id,
            body,
            operational,
            #[cfg(feature = "proofs")]
            proof_source,
            transport: None,
        });
        let watched = if let Some(literals) = origin
            .operational
            .as_ref()
            .filter(|lits| lits.len() > 1 && trail_cut != 0)
        {
            let rank = |index: usize| {
                let literal = literals[index];
                let assigned = self
                    .assignment_index(literal.variable)
                    .filter(|&index| index < trail_cut);
                (
                    assigned.is_none_or(|index| self.trail[index].event.literal == literal),
                    assigned.unwrap_or(0),
                )
            };
            let mut first = 0;
            for index in 1..literals.len() {
                poll(control)?;
                if rank(index) >= rank(first) {
                    first = index;
                }
            }
            let mut second = if first == 0 { 1 } else { 0 };
            for index in 0..literals.len() {
                poll(control)?;
                if index != first && rank(index) >= rank(second) {
                    second = index;
                }
            }
            [first, second]
        } else {
            [0, 1]
        };
        Ok((origin, watched))
    }

    fn commit_clause(&mut self, origin: Arc<ClauseOrigin>, watched: [usize; 2]) {
        let id = origin.id;
        let len = origin.operational.as_ref().map(Vec::len);
        match len {
            Some(0) => self.empties.push(id),
            Some(1) => self.units.push(id),
            Some(_) => {
                let literals = origin.operational.as_ref().expect("active clause");
                for (slot, &position) in watched.iter().enumerate() {
                    let literal = literals[position];
                    self.watches
                        .entry(literal)
                        .or_default()
                        .push(Watch { clause: id, slot });
                }
            }
            None => {}
        }
        assert!(
            self.clauses
                .insert(id, ClauseState { origin, watched })
                .is_none(),
            "checked clause identity must be unique"
        );
        self.clause_order.push(id);
    }

    #[cfg(test)]
    pub fn insert_test_clause(&mut self, id: SatClauseId, literals: Vec<Literal>) {
        self.insert_clause(
            id,
            ClauseBody::Test(literals),
            #[cfg(feature = "proofs")]
            None,
        );
    }

    pub fn raw_clause(&self, id: SatClauseId) -> Option<&Clause> {
        self.assert_live();
        self.clauses.get(&id)?.origin.body.source()
    }

    pub fn retain_clause(&self, id: SatClauseId) -> Option<RetainedClause> {
        self.assert_live();
        self.clauses
            .get(&id)
            .map(|state| RetainedClause(Arc::clone(&state.origin)))
    }

    pub(crate) fn retained_theory_clauses(&self) -> Vec<RetainedClause> {
        self.clause_order
            .iter()
            .filter(|id| matches!(id, SatClauseId::DelayedTheory(_)))
            .filter_map(|&id| self.retain_clause(id))
            .collect()
    }

    pub(crate) fn retained_theory_clauses_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<Vec<RetainedClause>, StopReason> {
        let mut retained = Vec::new();
        for &id in &self.clause_order {
            control.poll()?;
            if matches!(id, SatClauseId::DelayedTheory(_)) {
                retained.push(self.retain_clause(id).expect("registered theory clause"));
            }
        }
        Ok(retained)
    }

    pub(crate) fn active_clause_count(&self) -> usize {
        self.assert_live();
        self.clauses.len()
    }

    pub(crate) fn reduce_learned(&mut self, candidates: &[SatClauseId]) -> Vec<SatClauseId> {
        self.reduce_learned_inner(candidates, None)
            .expect("uncontrolled reduction cannot stop")
    }

    pub(crate) fn reduce_learned_controlled(
        &mut self,
        candidates: &[SatClauseId],
        control: &CheckControl,
    ) -> Result<Vec<SatClauseId>, StopReason> {
        self.reduce_learned_inner(candidates, Some(control))
    }

    fn reduce_learned_inner(
        &mut self,
        candidates: &[SatClauseId],
        control: Option<&CheckControl>,
    ) -> Result<Vec<SatClauseId>, StopReason> {
        self.poll_live(control)?;
        if self.pending_watches.is_some() {
            return Ok(Vec::new());
        }
        let mut locked = HashSet::new();
        for entry in &self.trail {
            poll(control)?;
            if let Some(reason) = &entry.reason {
                locked.insert(reason.id);
            }
        }
        let mut retired = Vec::new();
        let mut selected = HashSet::new();
        let mut watch_literals = HashSet::new();
        for &id in candidates {
            poll(control)?;
            if !matches!(id, SatClauseId::Learned(_))
                || locked.contains(&id)
                || selected.contains(&id)
            {
                continue;
            }
            let Some(state) = self.clauses.get(&id) else {
                continue;
            };
            let literals = state.origin.operational.as_ref().expect("learned clause");
            if literals.len() > 1 {
                watch_literals.insert(literals[state.watched[0]]);
                watch_literals.insert(literals[state.watched[1]]);
            }
            selected.insert(id);
            retired.push(id);
        }
        if retired.is_empty() {
            return Ok(retired);
        }
        for literal in watch_literals {
            self.remove_learned_watches(literal, &selected, control)?;
        }
        self.remove_learned_ids(&selected, control)?;
        for &id in &retired {
            self.poll_reduction(control)?;
            self.clauses
                .remove(&id)
                .expect("selected active learned clause");
        }
        Ok(retired)
    }

    fn poll_reduction(&mut self, control: Option<&CheckControl>) -> Result<(), StopReason> {
        if let Err(reason) = poll(control) {
            self.discard_only = Some(reason);
            return Err(reason);
        }
        Ok(())
    }

    fn remove_learned_watches(
        &mut self,
        literal: Literal,
        selected: &HashSet<SatClauseId>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let Some(watches) = self.watches.remove(&literal) else {
            return Ok(());
        };
        let mut kept = Vec::with_capacity(watches.len());
        for watch in watches {
            self.poll_reduction(control)?;
            if !selected.contains(&watch.clause) {
                kept.push(watch);
            }
        }
        if !kept.is_empty() {
            self.watches.insert(literal, kept);
        }
        Ok(())
    }

    fn remove_learned_ids(
        &mut self,
        selected: &HashSet<SatClauseId>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let order = std::mem::take(&mut self.clause_order);
        for entry in order {
            self.poll_reduction(control)?;
            if !selected.contains(&entry) {
                self.clause_order.push(entry);
            }
        }
        let units = std::mem::take(&mut self.units);
        let prior_head = self.unit_head;
        self.unit_head = 0;
        for (index, entry) in units.into_iter().enumerate() {
            self.poll_reduction(control)?;
            if !selected.contains(&entry) {
                if index < prior_head {
                    self.unit_head += 1;
                }
                self.units.push(entry);
            }
        }
        let empties = std::mem::take(&mut self.empties);
        for entry in empties {
            self.poll_reduction(control)?;
            if !selected.contains(&entry) {
                self.empties.push(entry);
            }
        }
        Ok(())
    }

    pub(crate) fn checked_theory_status(&self, id: SatClauseId) -> Option<ClauseEvaluation> {
        self.assert_live();
        let clause = self.retain_clause(id)?;
        clause.checked_theory()?;
        Some(self.evaluate_clause(clause.literals()))
    }

    pub(crate) fn checked_theory_status_controlled(
        &self,
        id: SatClauseId,
        control: &CheckControl,
    ) -> Result<Option<ClauseEvaluation>, StopReason> {
        self.poll_live(Some(control))?;
        let Some(clause) = self.retain_clause(id) else {
            return Ok(None);
        };
        if clause.checked_theory().is_none() {
            return Ok(None);
        }
        self.evaluate_clause_inner(clause.literals(), Some(control))
            .map(Some)
    }

    pub(crate) fn activate_theory_clause(
        &mut self,
        id: SatClauseId,
    ) -> Result<TheoryClauseStatus, TheoryRegisterError> {
        unbounded(self.activate_theory_clause_inner(id, None))
    }

    pub(crate) fn activate_theory_clause_controlled(
        &mut self,
        id: SatClauseId,
        control: &CheckControl,
    ) -> Result<TheoryClauseStatus, ProducerFailure<TheoryRegisterError>> {
        self.activate_theory_clause_inner(id, Some(control))
    }

    fn activate_theory_clause_inner(
        &mut self,
        id: SatClauseId,
        control: Option<&CheckControl>,
    ) -> Result<TheoryClauseStatus, ProducerFailure<TheoryRegisterError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        let origin = Arc::clone(
            &self
                .clauses
                .get(&id)
                .filter(|state| state.origin.body.theory().is_some())
                .ok_or(TheoryRegisterError::InvalidClause)?
                .origin,
        );
        let evaluation = self
            .evaluate_clause_inner(origin.body.literals(), control)
            .map_err(ProducerFailure::Stopped)?;
        self.apply_theory_evaluation(origin, evaluation, control)
    }

    fn apply_theory_evaluation(
        &mut self,
        origin: Arc<ClauseOrigin>,
        evaluation: ClauseEvaluation,
        control: Option<&CheckControl>,
    ) -> Result<TheoryClauseStatus, ProducerFailure<TheoryRegisterError>> {
        Ok(match evaluation {
            ClauseEvaluation::Satisfied => TheoryClauseStatus::Satisfied,
            ClauseEvaluation::Open => TheoryClauseStatus::Open,
            ClauseEvaluation::Conflict => TheoryClauseStatus::Conflict,
            ClauseEvaluation::Unit(literal) => TheoryClauseStatus::Unit(
                self.enqueue(literal, Some(origin))
                    .map_err(|_| identity_failure(control))?,
            ),
        })
    }

    fn evaluate_clause(&self, literals: &[Literal]) -> ClauseEvaluation {
        self.evaluate_clause_inner(literals, None)
            .expect("unbounded evaluation cannot stop")
    }

    fn evaluate_clause_inner(
        &self,
        literals: &[Literal],
        control: Option<&CheckControl>,
    ) -> Result<ClauseEvaluation, StopReason> {
        let mut unassigned = None;
        let mut open = false;
        for &literal in literals {
            poll(control)?;
            match self.assignment_index(literal.variable) {
                Some(index) if self.trail[index].event.literal == literal => {
                    return Ok(ClauseEvaluation::Satisfied);
                }
                Some(_) => {}
                None if unassigned.is_some() => open = true,
                None => unassigned = Some(literal),
            }
        }
        if open {
            Ok(ClauseEvaluation::Open)
        } else if let Some(literal) = unassigned {
            Ok(ClauseEvaluation::Unit(literal))
        } else {
            Ok(ClauseEvaluation::Conflict)
        }
    }

    pub(crate) fn register_theory_clause(
        &mut self,
        checked: &CheckedEncoding,
        clause: CheckedTheoryClause,
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
    ) -> Result<TheoryRegistration, TheoryRegisterError> {
        unbounded(self.register_theory_clause_inner(
            checked,
            clause,
            #[cfg(feature = "proofs")]
            proof_store,
            None,
        ))
    }

    pub(crate) fn register_theory_clause_controlled(
        &mut self,
        checked: &CheckedEncoding,
        clause: CheckedTheoryClause,
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
        control: &CheckControl,
    ) -> Result<TheoryRegistration, ProducerFailure<TheoryRegisterError>> {
        self.register_theory_clause_inner(
            checked,
            clause,
            #[cfg(feature = "proofs")]
            proof_store,
            Some(control),
        )
    }

    fn register_theory_clause_inner(
        &mut self,
        checked: &CheckedEncoding,
        clause: CheckedTheoryClause,
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
        control: Option<&CheckControl>,
    ) -> Result<TheoryRegistration, ProducerFailure<TheoryRegisterError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        if !self.identity.same_capture(checked)
            || !std::ptr::eq(clause.evidence().checked(), checked)
            || !clause.prefix().same_capture(checked)
            || !clause.prefix().same_kernel(self)
        {
            return Err(TheoryRegisterError::WrongCapture.into());
        }
        let certificate = match control {
            Some(control) => clause.check_certificate_controlled(control),
            None => clause.check_certificate().map_err(ProducerFailure::Invalid),
        };
        if let Err(error) = certificate {
            return Err(match error {
                ProducerFailure::Invalid(_) => TheoryRegisterError::InvalidClause.into(),
                ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            });
        }
        let mut source_count = 0;
        for id in &self.clause_order {
            poll(control).map_err(ProducerFailure::Stopped)?;
            source_count += usize::from(matches!(id, SatClauseId::Source(_)));
        }
        if source_count != checked.encoding().clauses().len() {
            return Err(TheoryRegisterError::WrongSource.into());
        }
        for source in checked.encoding().clauses() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !same_source(
                self.raw_clause(SatClauseId::Source(source.id)),
                source,
                control,
            )
            .map_err(ProducerFailure::Stopped)?
            {
                return Err(TheoryRegisterError::WrongSource.into());
            }
        }
        #[cfg(feature = "proofs")]
        if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
            let origins = checked
                .checked_origins()
                .ok_or(TheoryRegisterError::WrongSource)?;
            if origins.len() != checked.encoding().clauses().len() {
                return Err(TheoryRegisterError::WrongSource.into());
            }
            for (source, origin) in checked.encoding().clauses().iter().zip(origins) {
                poll(control).map_err(ProducerFailure::Stopped)?;
                if source.id != *origin
                    || self.proof_source(SatClauseId::Source(source.id)) != Some(*origin)
                {
                    return Err(TheoryRegisterError::WrongSource.into());
                }
            }
        }
        let prefix = clause.prefix().events();
        if prefix.len() > self.trail.len() {
            return Err(TheoryRegisterError::WrongPrefix.into());
        }
        for (expected, actual) in prefix.iter().zip(&self.trail) {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if *expected != actual.event {
                return Err(TheoryRegisterError::WrongPrefix.into());
            }
        }
        for premise in clause.evidence().premises() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if premise.origin().index >= prefix.len() {
                return Err(TheoryRegisterError::WrongPrefix.into());
            }
        }
        let number = self.next_theory.ok_or_else(|| identity_failure(control))?;
        let id = SatClauseId::DelayedTheory(number);
        if self.clauses.contains_key(&id) {
            return Err(identity_failure(control));
        }
        let evaluation = self
            .evaluate_clause_inner(clause.body(), control)
            .map_err(ProducerFailure::Stopped)?;
        if matches!(evaluation, ClauseEvaluation::Unit(_)) && self.next_occurrence.is_none() {
            return Err(identity_failure(control));
        }
        let clause = Arc::new(clause);
        let (origin, watched) = self
            .prepare_clause(
                id,
                ClauseBody::Theory(Arc::clone(&clause)),
                #[cfg(feature = "proofs")]
                None,
                self.trail.len(),
                control,
            )
            .map_err(ProducerFailure::Stopped)?;
        #[cfg(feature = "proofs")]
        let prepared_proof =
            if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
                let store = proof_store
                    .as_deref()
                    .ok_or(TheoryRegisterError::InvalidProof)?;
                let prepared = match control {
                    Some(control) => store
                        .prepare_theory_controlled(id, Arc::clone(&clause), checked, control)
                        .map_err(|failure| match failure {
                            ProducerFailure::Invalid(_) => {
                                ProducerFailure::Invalid(TheoryRegisterError::InvalidProof)
                            }
                            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                        })?,
                    None => store
                        .prepare_theory(id, Arc::clone(&clause), checked)
                        .map_err(|_| TheoryRegisterError::InvalidProof)?,
                };
                Some(prepared)
            } else {
                None
            };
        poll(control).map_err(ProducerFailure::Stopped)?;
        self.commit_clause(origin, watched);
        self.next_theory = number.checked_add(1);
        let status = self
            .apply_theory_evaluation(Arc::clone(&self.clauses[&id].origin), evaluation, None)
            .expect("prevalidated theory status");
        #[cfg(feature = "proofs")]
        if let Some(proof) = prepared_proof {
            proof_store
                .expect("prevalidated proof store")
                .commit_theory(proof);
        }
        Ok(TheoryRegistration { id, status })
    }

    pub fn trail_len(&self) -> usize {
        self.assert_live();
        self.trail.len()
    }

    pub fn trail_event_at(&self, index: usize) -> Option<AssignmentEvent> {
        self.assert_live();
        self.trail.get(index).map(|entry| entry.event)
    }

    pub fn occurrence_index(&self, occurrence: OccurrenceId) -> Option<usize> {
        self.assert_live();
        self.occurrences.get(&occurrence).copied()
    }

    pub fn assignment_index(&self, variable: Variable) -> Option<usize> {
        self.assert_live();
        self.assigned.get(&variable).copied()
    }

    pub fn validated_reason(
        &self,
        occurrence: OccurrenceId,
    ) -> Result<Option<RetainedClause>, ReasonError> {
        self.assert_live();
        Ok(self
            .checked_reason(occurrence)?
            .map(|(_, origin)| RetainedClause(Arc::clone(origin))))
    }

    pub(crate) fn validated_reason_controlled(
        &self,
        occurrence: OccurrenceId,
        control: &CheckControl,
    ) -> Result<Option<RetainedClause>, ProducerFailure<ReasonError>> {
        self.poll_live(Some(control))
            .map_err(ProducerFailure::Stopped)?;
        Ok(self
            .checked_reason_inner(occurrence, Some(control))?
            .map(|(_, origin)| RetainedClause(Arc::clone(origin))))
    }

    #[cfg(feature = "proofs")]
    pub fn proof_source(&self, id: SatClauseId) -> Option<ClauseId> {
        self.assert_live();
        self.clauses.get(&id)?.origin.proof_source
    }

    pub fn level(&self) -> usize {
        self.assert_live();
        self.level_starts.len()
    }

    pub(crate) fn identity(&self) -> KernelIdentity {
        self.assert_live();
        self.identity.clone()
    }

    pub(crate) fn rebind_capture(
        &mut self,
        old: &CheckedEncoding,
        next: &CheckedEncoding,
    ) -> Result<BacktrackEvent, CaptureRebindError> {
        unbounded(self.rebind_capture_inner(old, next, &[], None))
    }

    pub(crate) fn rebind_capture_with_theory(
        &mut self,
        old: &CheckedEncoding,
        next: &CheckedEncoding,
        transported: &[Arc<CheckedTheoryTransport>],
    ) -> Result<BacktrackEvent, CaptureRebindError> {
        unbounded(self.rebind_capture_inner(old, next, transported, None))
    }

    pub(crate) fn rebind_capture_controlled(
        &mut self,
        old: &CheckedEncoding,
        next: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<BacktrackEvent, ProducerFailure<CaptureRebindError>> {
        self.rebind_capture_inner(old, next, &[], Some(control))
    }

    pub(crate) fn rebind_capture_with_theory_controlled(
        &mut self,
        old: &CheckedEncoding,
        next: &CheckedEncoding,
        transported: &[Arc<CheckedTheoryTransport>],
        control: &CheckControl,
    ) -> Result<BacktrackEvent, ProducerFailure<CaptureRebindError>> {
        self.rebind_capture_inner(old, next, transported, Some(control))
    }

    fn rebind_capture_inner(
        &mut self,
        old: &CheckedEncoding,
        next: &CheckedEncoding,
        transported: &[Arc<CheckedTheoryTransport>],
        control: Option<&CheckControl>,
    ) -> Result<BacktrackEvent, ProducerFailure<CaptureRebindError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        if !self.identity.same_capture(old)
            || old.encoding().snapshot().owner() != next.encoding().snapshot().owner()
            || old.encoding().snapshot().mutation_epoch()
                != next.encoding().snapshot().mutation_epoch()
            || old.encoding().snapshot().config() != next.encoding().snapshot().config()
        {
            return Err(CaptureRebindError::WrongCapture.into());
        }
        if old.encoding().clauses().len() != next.encoding().clauses().len() {
            return Err(CaptureRebindError::ChangedSource.into());
        }
        for (prior, current) in old
            .encoding()
            .clauses()
            .iter()
            .zip(next.encoding().clauses())
        {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !same_source(Some(prior), current, control).map_err(ProducerFailure::Stopped)? {
                return Err(CaptureRebindError::ChangedSource.into());
            }
        }
        let mut source_count = 0;
        for id in &self.clause_order {
            poll(control).map_err(ProducerFailure::Stopped)?;
            source_count += usize::from(matches!(id, SatClauseId::Source(_)));
        }
        if source_count != next.encoding().clauses().len() {
            return Err(CaptureRebindError::ChangedSource.into());
        }
        for clause in next.encoding().clauses() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !same_source(
                self.raw_clause(SatClauseId::Source(clause.id)),
                clause,
                control,
            )
            .map_err(ProducerFailure::Stopped)?
            {
                return Err(CaptureRebindError::ChangedSource.into());
            }
        }
        let mut imports = HashMap::new();
        for transport in transported {
            poll(control).map_err(ProducerFailure::Stopped)?;
            let id = transport.clause().id();
            if !transport.same_receiving_capture(next)
                || !matches!(id, SatClauseId::DelayedTheory(_))
                || !self
                    .retain_clause(id)
                    .is_some_and(|clause| clause.same_origin(transport.clause()))
                || imports.insert(id, Arc::clone(transport)).is_some()
            {
                return Err(CaptureRebindError::RetainedTheoryUnsupported.into());
            }
        }
        for id in &self.clause_order {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if matches!(id, SatClauseId::DelayedTheory(_)) && !imports.contains_key(id) {
                return Err(CaptureRebindError::RetainedTheoryUnsupported.into());
            }
        }
        #[cfg(feature = "proofs")]
        {
            if old.checked_origins().map(<[_]>::len) != next.checked_origins().map(<[_]>::len) {
                return Err(CaptureRebindError::ChangedProofOrigins.into());
            }
            if let (Some(prior), Some(current)) = (old.checked_origins(), next.checked_origins()) {
                for (old_origin, new_origin) in prior.iter().zip(current) {
                    poll(control).map_err(ProducerFailure::Stopped)?;
                    if old_origin != new_origin {
                        return Err(CaptureRebindError::ChangedProofOrigins.into());
                    }
                }
            }
            for (index, clause) in next.encoding().clauses().iter().enumerate() {
                poll(control).map_err(ProducerFailure::Stopped)?;
                let expected = next
                    .checked_origins()
                    .and_then(|origins| origins.get(index).copied());
                if self.proof_source(SatClauseId::Source(clause.id)) != expected {
                    return Err(CaptureRebindError::ChangedProofOrigins.into());
                }
            }
        }
        let mut backtrack = self
            .backtrack_to_inner(0, control)
            .map_err(|error| match error {
                ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                ProducerFailure::Invalid(_) => unreachable!("root is a valid backtrack target"),
            })?;
        if !imports.is_empty() {
            while let Some(entry) = self.trail.pop() {
                if let Err(reason) = poll(control) {
                    self.discard_only = Some(reason);
                    return Err(ProducerFailure::Stopped(reason));
                }
                self.assigned.remove(&entry.event.literal.variable);
                self.occurrences.remove(&entry.event.occurrence);
                backtrack.removed.push(entry.event);
            }
            self.propagation_head = 0;
            self.unit_head = 0;
            for (id, transport) in imports {
                if let Err(reason) = poll(control) {
                    self.discard_only = Some(reason);
                    return Err(ProducerFailure::Stopped(reason));
                }
                let operational =
                    if let Some(literals) = self.clauses[&id].origin.operational.as_deref() {
                        let mut copied = Vec::with_capacity(literals.len());
                        for &literal in literals {
                            if let Err(reason) = poll(control) {
                                self.discard_only = Some(reason);
                                return Err(ProducerFailure::Stopped(reason));
                            }
                            copied.push(literal);
                        }
                        Some(copied)
                    } else {
                        None
                    };
                let retained_transport = match transport.retain_controlled(control) {
                    Ok(retained) => retained,
                    Err(reason) => {
                        self.discard_only = Some(reason);
                        return Err(ProducerFailure::Stopped(reason));
                    }
                };
                let state = self.clauses.get_mut(&id).expect("validated theory clause");
                let theory = Arc::clone(state.origin.body.theory().expect("validated theory body"));
                state.origin = Arc::new_cyclic(|origin| ClauseOrigin {
                    id,
                    body: ClauseBody::Theory(theory),
                    operational,
                    #[cfg(feature = "proofs")]
                    proof_source: None,
                    transport: Some(Arc::new(retained_transport.bind_origin(origin.clone()))),
                });
            }
        }
        if let Err(reason) = poll(control) {
            self.discard_only = Some(reason);
            return Err(ProducerFailure::Stopped(reason));
        }
        self.identity.snapshot = next.encoding().snapshot().capture_identity();
        Ok(backtrack)
    }

    pub(crate) fn level_starts(&self) -> &[usize] {
        self.assert_live();
        &self.level_starts
    }

    pub fn new_level(&mut self) -> usize {
        self.assert_live();
        self.level_starts.push(self.trail.len());
        self.level()
    }

    #[cfg(test)]
    pub(crate) fn exhaust_occurrences_for_test(&mut self) {
        self.next_occurrence = None;
    }

    #[cfg(test)]
    pub(crate) fn set_reason_for_test(&mut self, occurrence: OccurrenceId, id: SatClauseId) {
        let index = self.occurrences[&occurrence];
        let origin = Arc::clone(&self.clauses[&id].origin);
        self.trail[index].event.reason = Some(id);
        self.trail[index].reason = Some(origin);
    }

    #[cfg(test)]
    pub(crate) fn set_occurrence_for_test(&mut self, index: usize, occurrence: OccurrenceId) {
        self.trail[index].event.occurrence = occurrence;
    }

    pub fn assign_decision(&mut self, literal: Literal) -> Result<OccurrenceId, AssignmentError> {
        self.assert_live();
        if self.level() == 0 {
            return Err(AssignmentError::NoDecisionLevel);
        }
        self.enqueue(literal, None)
    }

    pub fn trail(&self) -> Vec<AssignmentEvent> {
        self.assert_live();
        self.trail.iter().map(|entry| entry.event).collect()
    }

    pub fn current_occurrence(&self, literal: Literal) -> Option<OccurrenceId> {
        self.assert_live();
        let index = *self.assigned.get(&literal.variable)?;
        (self.trail[index].event.literal == literal).then_some(self.trail[index].event.occurrence)
    }

    pub fn reason_for(
        &self,
        occurrence: OccurrenceId,
    ) -> Result<Option<ReasonEvidence<'_>>, ReasonError> {
        self.assert_live();
        let Some((index, reason)) = self.checked_reason(occurrence)? else {
            return Ok(None);
        };
        let literals = reason.operational.as_ref().expect("checked reason");
        let assigned_literal = self.trail[index].event.literal;
        let mut earlier_false = Vec::with_capacity(literals.len().saturating_sub(1));
        for &literal in literals {
            if literal == assigned_literal {
                continue;
            }
            let witness = &self.trail[self.assigned[&literal.variable]];
            earlier_false.push(witness.event.occurrence);
        }
        Ok(Some(ReasonEvidence {
            clause: reason.id,
            raw_clause: reason.body.source(),
            operational_clause: literals,
            earlier_false,
            #[cfg(feature = "proofs")]
            proof_source: reason.proof_source,
        }))
    }

    fn checked_reason(
        &self,
        occurrence: OccurrenceId,
    ) -> Result<Option<(usize, &Arc<ClauseOrigin>)>, ReasonError> {
        match self.checked_reason_inner(occurrence, None) {
            Ok(reason) => Ok(reason),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded reason check cannot stop"),
        }
    }

    fn checked_reason_inner(
        &self,
        occurrence: OccurrenceId,
        control: Option<&CheckControl>,
    ) -> Result<Option<(usize, &Arc<ClauseOrigin>)>, ProducerFailure<ReasonError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        let index = self
            .occurrence_index(occurrence)
            .ok_or(ReasonError::StaleOccurrence)?;
        let entry = &self.trail[index];
        let Some(reason) = &entry.reason else {
            return Ok(None);
        };
        let literals = reason
            .operational
            .as_ref()
            .ok_or(ReasonError::InvalidPrefix)?;
        let mut contains_assignment = false;
        for &literal in literals {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if literal == entry.event.literal {
                contains_assignment = true;
                continue;
            }
            let witness = self
                .assignment_index(literal.variable)
                .filter(|&witness| witness < index)
                .and_then(|witness| self.trail.get(witness))
                .ok_or(ReasonError::InvalidPrefix)?;
            if witness.event.literal.negated == literal.negated {
                return Err(ReasonError::InvalidPrefix.into());
            }
        }
        if !contains_assignment {
            return Err(ReasonError::InvalidPrefix.into());
        }
        Ok(Some((index, reason)))
    }

    pub fn backtrack_to(&mut self, level: usize) -> Result<BacktrackEvent, BacktrackError> {
        unbounded(self.backtrack_to_inner(level, None))
    }

    pub(crate) fn backtrack_to_controlled(
        &mut self,
        level: usize,
        control: &CheckControl,
    ) -> Result<BacktrackEvent, ProducerFailure<BacktrackError>> {
        self.backtrack_to_inner(level, Some(control))
    }

    fn backtrack_to_inner(
        &mut self,
        level: usize,
        control: Option<&CheckControl>,
    ) -> Result<BacktrackEvent, ProducerFailure<BacktrackError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        if level > self.level() {
            return Err(BacktrackError::UnknownLevel.into());
        }
        let cut = if level == self.level() {
            self.trail.len()
        } else {
            self.level_starts[level]
        };
        let mut removed = Vec::with_capacity(self.trail.len() - cut);
        while self.trail.len() > cut {
            if let Err(reason) = poll(control) {
                self.discard_only = Some(reason);
                return Err(ProducerFailure::Stopped(reason));
            }
            let entry = self.trail.pop().expect("trail above cut");
            self.assigned.remove(&entry.event.literal.variable);
            self.occurrences.remove(&entry.event.occurrence);
            removed.push(entry.event);
        }
        self.level_starts.truncate(level);
        if let Some(pending) = self.pending_watches.take() {
            if let Err(reason) = self.restore_watches_inner(pending, control) {
                self.discard_only = Some(reason);
                return Err(ProducerFailure::Stopped(reason));
            }
        }
        self.propagation_head = self.propagation_head.min(self.trail.len());
        self.unit_head = 0;
        Ok(BacktrackEvent { level, removed })
    }

    pub fn learn_and_backjump(
        &mut self,
        analyzed: &AnalyzedConflict,
        marked_empty_levels: &[usize],
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
    ) -> Result<LearnedEvent, LearnError> {
        unbounded(self.learn_and_backjump_inner(
            analyzed,
            marked_empty_levels,
            #[cfg(feature = "proofs")]
            proof_store,
            None,
        ))
    }

    pub(crate) fn learn_and_backjump_controlled(
        &mut self,
        analyzed: &AnalyzedConflict,
        marked_empty_levels: &[usize],
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
        control: &CheckControl,
    ) -> Result<LearnedEvent, ProducerFailure<LearnError>> {
        self.learn_and_backjump_inner(
            analyzed,
            marked_empty_levels,
            #[cfg(feature = "proofs")]
            proof_store,
            Some(control),
        )
    }

    fn learn_and_backjump_inner(
        &mut self,
        analyzed: &AnalyzedConflict,
        marked_empty_levels: &[usize],
        #[cfg(feature = "proofs")] proof_store: Option<&mut ProofStore>,
        control: Option<&CheckControl>,
    ) -> Result<LearnedEvent, ProducerFailure<LearnError>> {
        self.poll_live(control).map_err(ProducerFailure::Stopped)?;
        match control {
            Some(control) => {
                check_certificate_controlled(self, analyzed, marked_empty_levels, control).map_err(
                    |error| match error {
                        ProducerFailure::Invalid(error) => {
                            ProducerFailure::Invalid(LearnError::InvalidCertificate(error))
                        }
                        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                    },
                )?
            }
            None => crate::conflict::check_certificate(self, analyzed, marked_empty_levels)
                .map_err(LearnError::InvalidCertificate)?,
        }
        let uip = analyzed.uip().ok_or(LearnError::NotAsserting)?;
        let backjump_level = analyzed.backjump_level();
        if self.level() == 0 || backjump_level >= self.level() {
            return Err(LearnError::NotAsserting.into());
        }
        let mut learned = Vec::with_capacity(analyzed.learned().len());
        learned.push(uip);
        let mut other = Vec::with_capacity(analyzed.learned().len().saturating_sub(1));
        for &literal in analyzed.learned() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if literal != uip {
                other.push(literal);
            }
        }
        other.sort_by_key(|literal| {
            std::cmp::Reverse(
                self.assignment_index(literal.variable)
                    .and_then(|index| self.trail_event_at(index))
                    .map_or(0, |event| event.level),
            )
        });
        learned.extend(other);
        if learned.len() != analyzed.learned().len()
            || self.next_occurrence.is_none()
            || self.next_learned.is_none()
        {
            return Err(learn_identity_failure(control));
        }
        let id = SatClauseId::Learned(self.next_learned.expect("checked learned identity"));
        if self.clauses.contains_key(&id) {
            return Err(learn_identity_failure(control));
        }
        if self
            .assignment_index(uip.variable)
            .and_then(|index| self.trail_event_at(index))
            .is_none_or(|event| event.level <= backjump_level)
        {
            return Err(LearnError::NotAsserting.into());
        }
        for &literal in &learned[1..] {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !self.is_false(literal)
                || self
                    .assignment_index(literal.variable)
                    .and_then(|index| self.trail_event_at(index))
                    .is_none_or(|event| event.level > backjump_level)
            {
                return Err(LearnError::NotAsserting.into());
            }
        }
        #[cfg(feature = "proofs")]
        if self.identity.snapshot.proof_mode() == ProofMode::Enabled && proof_store.is_none() {
            return Err(LearnError::InvalidCertificate(ConflictError::InvalidProof).into());
        }
        let cut = self.level_starts[backjump_level];
        let (origin, watched) = self
            .prepare_clause(
                id,
                ClauseBody::Learned(learned),
                #[cfg(feature = "proofs")]
                None,
                cut,
                control,
            )
            .map_err(ProducerFailure::Stopped)?;
        poll(control).map_err(ProducerFailure::Stopped)?;
        #[cfg(feature = "proofs")]
        if let Some(store) = proof_store {
            match control {
                Some(control) => store
                    .register_learned_controlled(id, analyzed, control)
                    .map_err(|failure| match failure {
                        ProducerFailure::Invalid(error) => {
                            ProducerFailure::Invalid(LearnError::InvalidCertificate(error))
                        }
                        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                    })?,
                None => store
                    .register_learned(id, analyzed)
                    .map_err(LearnError::InvalidCertificate)?,
            }
        }
        let backtrack = match self.backtrack_to_inner(backjump_level, control) {
            Ok(backtrack) => backtrack,
            Err(ProducerFailure::Stopped(reason)) => {
                self.discard_only = Some(reason);
                return Err(ProducerFailure::Stopped(reason));
            }
            Err(ProducerFailure::Invalid(_)) => {
                unreachable!("certificate-checked backjump level")
            }
        };
        assert!(
            self.assignment_index(uip.variable).is_none(),
            "prevalidated learned clause must assert after backjump"
        );
        self.commit_clause(origin, watched);
        let occurrence = self
            .enqueue(uip, Some(Arc::clone(&self.clauses[&id].origin)))
            .expect("prevalidated UIP and occurrence capacity");
        self.next_learned = match id {
            SatClauseId::Learned(number) => number.checked_add(1),
            _ => unreachable!("newly allocated learned identity"),
        };
        Ok(LearnedEvent {
            id,
            occurrence,
            backjump_level,
            backtrack,
        })
    }

    pub fn propagate(&mut self) -> Propagation {
        self.propagate_inner(None)
            .expect("unbounded propagation cannot stop")
    }

    pub(crate) fn propagate_controlled(
        &mut self,
        control: &CheckControl,
    ) -> Result<Propagation, StopReason> {
        self.propagate_inner(Some(control))
    }

    fn propagate_inner(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<Propagation, StopReason> {
        loop {
            match self.propagate_one_inner(control)? {
                PropagationStep::Assigned(_) => {}
                PropagationStep::FixedPoint => return Ok(Propagation::FixedPoint),
                PropagationStep::Conflict(id) => return Ok(Propagation::Conflict(id)),
                PropagationStep::IdentityExhausted => return Ok(Propagation::IdentityExhausted),
            }
        }
    }

    pub(crate) fn propagate_one(&mut self) -> PropagationStep {
        self.propagate_one_inner(None)
            .expect("unbounded propagation cannot stop")
    }

    pub(crate) fn propagate_one_controlled(
        &mut self,
        control: &CheckControl,
    ) -> Result<PropagationStep, StopReason> {
        self.propagate_one_inner(Some(control))
    }

    fn propagate_one_inner(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<PropagationStep, StopReason> {
        self.poll_live(control)?;
        if let Some(&id) = self.empties.first() {
            return Ok(PropagationStep::Conflict(id));
        }
        while self.unit_head < self.units.len() {
            poll(control)?;
            let id = self.units[self.unit_head];
            let origin = Arc::clone(&self.clauses[&id].origin);
            let literal = origin.operational.as_ref().expect("unit clause")[0];
            match self.enqueue(literal, Some(origin)) {
                Ok(occurrence) => {
                    self.unit_head += 1;
                    return Ok(PropagationStep::Assigned(
                        self.trail_event_at(self.occurrences[&occurrence])
                            .expect("new unit occurrence"),
                    ));
                }
                Err(AssignmentError::AlreadyAssigned(_)) => self.unit_head += 1,
                Err(AssignmentError::Contradiction(_)) => return Ok(PropagationStep::Conflict(id)),
                Err(AssignmentError::IdentityExhausted) => {
                    if let Some(control) = control {
                        return Err(control.exhaust(ResourceKind::IdentityCapacity).unwrap_err());
                    }
                    return Ok(PropagationStep::IdentityExhausted);
                }
                Err(AssignmentError::NoDecisionLevel) => unreachable!("enqueue ignores level"),
            }
        }
        while self.pending_watches.is_some() || self.propagation_head < self.trail.len() {
            poll(control)?;
            let mut cursor = if let Some(cursor) = self.pending_watches.take() {
                cursor
            } else {
                let source_index = self.propagation_head;
                let false_literal = opposite(self.trail[source_index].event.literal);
                self.propagation_head += 1;
                let pending = self.watches.remove(&false_literal).unwrap_or_default();
                PendingWatches {
                    source_index,
                    false_literal,
                    retained: Vec::with_capacity(pending.len()),
                    pending,
                }
            };
            loop {
                if let Err(reason) = poll(control) {
                    self.restore_watches(cursor);
                    return Err(reason);
                }
                let Some(watch) = cursor.pending.pop() else {
                    if let Some(added) = self.watches.remove(&cursor.false_literal) {
                        cursor.pending.extend(added);
                        continue;
                    }
                    break;
                };
                #[cfg(test)]
                {
                    self.watch_visits += 1;
                }
                let state = &self.clauses[&watch.clause];
                let literals = state.origin.operational.as_ref().expect("watched clause");
                debug_assert_eq!(literals[state.watched[watch.slot]], cursor.false_literal);
                let other = literals[state.watched[1 - watch.slot]];
                if self.is_true(other) {
                    cursor.retained.push(watch);
                    continue;
                }
                let mut replacement = None;
                for (index, &candidate) in literals.iter().enumerate() {
                    if let Err(reason) = poll(control) {
                        cursor.pending.push(watch);
                        self.restore_watches(cursor);
                        return Err(reason);
                    }
                    if index != state.watched[0]
                        && index != state.watched[1]
                        && !self.is_false(candidate)
                    {
                        replacement = Some((index, candidate));
                        break;
                    }
                }
                if let Some((position, literal)) = replacement {
                    self.clauses
                        .get_mut(&watch.clause)
                        .expect("stable clause")
                        .watched[watch.slot] = position;
                    self.watches.entry(literal).or_default().push(watch);
                    continue;
                }
                cursor.retained.push(watch);
                if self.is_false(other) {
                    let id = state.origin.id;
                    self.restore_watches(cursor);
                    return Ok(PropagationStep::Conflict(id));
                }
                let reason = Arc::clone(&state.origin);
                match self.enqueue(other, Some(reason)) {
                    Ok(occurrence) => {
                        let event = self
                            .trail_event_at(self.occurrences[&occurrence])
                            .expect("new watched occurrence");
                        self.pending_watches = Some(cursor);
                        return Ok(PropagationStep::Assigned(event));
                    }
                    Err(AssignmentError::AlreadyAssigned(_)) => {}
                    Err(AssignmentError::Contradiction(_)) => unreachable!("other watch was free"),
                    Err(AssignmentError::NoDecisionLevel) => unreachable!("enqueue ignores level"),
                    Err(AssignmentError::IdentityExhausted) => {
                        self.restore_watches(cursor);
                        if let Some(control) = control {
                            return Err(control
                                .exhaust(ResourceKind::IdentityCapacity)
                                .unwrap_err());
                        }
                        return Ok(PropagationStep::IdentityExhausted);
                    }
                }
            }
            if !cursor.retained.is_empty() {
                self.watches
                    .entry(cursor.false_literal)
                    .or_default()
                    .extend(cursor.retained);
            }
        }
        Ok(PropagationStep::FixedPoint)
    }

    fn restore_watches(&mut self, cursor: PendingWatches) {
        self.restore_watches_inner(cursor, None)
            .expect("unbounded restoration cannot stop");
    }

    fn restore_watches_inner(
        &mut self,
        mut cursor: PendingWatches,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        while let Some(watch) = cursor.retained.pop() {
            poll(control)?;
            cursor.pending.push(watch);
        }
        for watch in cursor.pending {
            poll(control)?;
            self.watches
                .entry(cursor.false_literal)
                .or_default()
                .push(watch);
        }
        self.propagation_head = self.propagation_head.min(cursor.source_index);
        Ok(())
    }

    fn assert_live(&self) {
        assert!(
            self.discard_only.is_none(),
            "stopped SAT kernel is discard-only"
        );
    }

    fn poll_live(&self, control: Option<&CheckControl>) -> Result<(), StopReason> {
        if let Some(reason) = self.discard_only {
            if control.is_some() {
                return Err(reason);
            }
            self.assert_live();
        }
        poll(control)
    }

    fn enqueue(
        &mut self,
        literal: Literal,
        reason: Option<Arc<ClauseOrigin>>,
    ) -> Result<OccurrenceId, AssignmentError> {
        self.assert_live();
        if let Some(&index) = self.assigned.get(&literal.variable) {
            let current = self.trail[index].event;
            return Err(if current.literal == literal {
                AssignmentError::AlreadyAssigned(current.occurrence)
            } else {
                AssignmentError::Contradiction(current.occurrence)
            });
        }
        let occurrence = OccurrenceId(
            self.next_occurrence
                .ok_or(AssignmentError::IdentityExhausted)?,
        );
        self.next_occurrence = occurrence.0.checked_add(1);
        let index = self.trail.len();
        self.trail.push(TrailEntry {
            event: AssignmentEvent {
                kernel: self.identity.id,
                occurrence,
                literal,
                level: self.level(),
                reason: reason.as_ref().map(|origin| origin.id),
            },
            reason,
        });
        self.assigned.insert(literal.variable, index);
        self.occurrences.insert(occurrence, index);
        Ok(occurrence)
    }

    fn is_true(&self, literal: Literal) -> bool {
        self.assert_live();
        self.assigned
            .get(&literal.variable)
            .is_some_and(|&index| self.trail[index].event.literal == literal)
    }

    fn is_false(&self, literal: Literal) -> bool {
        self.assert_live();
        self.assigned
            .get(&literal.variable)
            .is_some_and(|&index| self.trail[index].event.literal != literal)
    }
}

fn opposite(literal: Literal) -> Literal {
    Literal {
        negated: !literal.negated,
        ..literal
    }
}

fn normalize(raw: &[Literal]) -> Option<Vec<Literal>> {
    normalize_inner(raw, None).expect("unbounded normalization cannot stop")
}

pub(crate) fn same_source(
    actual: Option<&Clause>,
    expected: &Clause,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    let Some(actual) = actual else {
        return Ok(false);
    };
    if actual.id != expected.id || actual.literals.len() != expected.literals.len() {
        return Ok(false);
    }
    for (left, right) in actual.literals.iter().zip(&expected.literals) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn unbounded<T, E>(result: Result<T, ProducerFailure<E>>) -> Result<T, E> {
    match result {
        Ok(value) => Ok(value),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded SAT operation cannot stop"),
    }
}

fn identity_failure(control: Option<&CheckControl>) -> ProducerFailure<TheoryRegisterError> {
    match control {
        Some(control) => {
            ProducerFailure::Stopped(control.exhaust(ResourceKind::IdentityCapacity).unwrap_err())
        }
        None => ProducerFailure::Invalid(TheoryRegisterError::IdentityExhausted),
    }
}

fn learn_identity_failure(control: Option<&CheckControl>) -> ProducerFailure<LearnError> {
    match control {
        Some(control) => {
            ProducerFailure::Stopped(control.exhaust(ResourceKind::IdentityCapacity).unwrap_err())
        }
        None => ProducerFailure::Invalid(LearnError::IdentityExhausted),
    }
}

fn normalize_inner(
    raw: &[Literal],
    control: Option<&CheckControl>,
) -> Result<Option<Vec<Literal>>, StopReason> {
    let mut seen = HashSet::with_capacity(raw.len());
    let mut result = Vec::with_capacity(raw.len());
    for &literal in raw {
        poll(control)?;
        if seen.contains(&opposite(literal)) {
            return Ok(None);
        }
        if seen.insert(literal) {
            result.push(literal);
        }
    }
    Ok(Some(result))
}

fn poll(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    #[cfg(feature = "proofs")]
    use crate::conflict::ProofAdmission;
    use crate::conflict::{
        analyze, certify_final_assumption, check_certificate, check_final_assumption,
        transport_checked_theory_controlled, TheoryTransportError,
    };
    use crate::elaboration::elaborate;
    use crate::encoding::{Encoding, TheoryAtom};
    use crate::encoding_check::check;
    use crate::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
    use crate::reader::{ReadOutcome, SExpr, SExprReader};
    use crate::search::{
        AppliedAssumption, AssumptionOrigin, AssumptionPosition, BlockedAssumption,
    };
    use crate::session::Session;
    use crate::term::{Operator, Term};
    use crate::theory_check::check_evidence;
    #[cfg(feature = "proofs")]
    use crate::theory_check::check_evidence_with_proofs;
    use crate::theory_clause::{derive_consequence, CheckedTheoryClause};
    use crate::theory_trail::TheoryTrail;

    #[test]
    fn kernel_identity_exhaustion_is_checked() {
        let counter = AtomicU64::new(u64::MAX - 1);
        assert_eq!(
            KernelId::allocate_from(&counter),
            Ok(KernelId(u64::MAX - 1))
        );
        assert_eq!(
            KernelId::allocate_from(&counter),
            Err(KernelError::IdentityExhausted)
        );
    }

    fn atom(session: &mut Session, name: &str) -> Term {
        let boolean = session.bool_sort();
        let declaration = session.declare(name, &[], boolean).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn make_checked(session: &mut Session, root: Term) -> CheckedEncoding {
        session.assert(root, None).unwrap();
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(source.clone()).unwrap();
        check(encoding, &source).unwrap()
    }

    fn lit(variable: Variable, negated: bool) -> Literal {
        Literal { variable, negated }
    }

    fn term_lit(checked: &CheckedEncoding, term: Term) -> Literal {
        checked.encoding().term_literal(term).unwrap()
    }

    fn selector(checked: &CheckedEncoding) -> Literal {
        checked.encoding().assertions()[0].selector
    }

    fn assert_reason_prefix(kernel: &SatKernel) {
        for entry in kernel.trail() {
            let evidence = kernel.reason_for(entry.occurrence).unwrap();
            assert_eq!(evidence.is_some(), entry.reason.is_some());
            if let Some(evidence) = evidence {
                assert_eq!(Some(evidence.clause), entry.reason);
                let position = kernel.occurrences[&entry.occurrence];
                assert!(evidence
                    .earlier_false
                    .iter()
                    .all(|id| kernel.occurrences[id] < position));
            }
        }
    }

    fn synthetic(term: Term) -> Literal {
        lit(Variable::Definition(term), false)
    }

    fn tick_control(stop_at: Option<usize>) -> (CheckControl, Rc<Cell<usize>>) {
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let count = calls.get() + 1;
                    calls.set(count);
                    if stop_at.is_some_and(|limit| count >= limit) {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        (control, calls)
    }

    #[test]
    fn controlled_insertion_stops_during_normalization_without_a_clause() {
        let mut session = Session::new();
        let terms: Vec<_> = (0..128)
            .map(|index| synthetic(atom(&mut session, &format!("v{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let id = SatClauseId::Learned(777);
        let mut kernel = SatKernel::new(&checked);
        let before = (kernel.clause_order.len(), kernel.watches.len());
        let (control, calls) = tick_control(Some(50));
        assert_eq!(
            kernel.insert_clause_inner(
                id,
                ClauseBody::Test(terms.clone()),
                #[cfg(feature = "proofs")]
                None,
                Some(&control),
            ),
            Err(StopReason::TimedOut)
        );
        assert_eq!(calls.get(), 50);
        assert_eq!((kernel.clause_order.len(), kernel.watches.len()), before);
        assert!(kernel.retain_clause(id).is_none());
        kernel
            .insert_clause_inner(
                id,
                ClauseBody::Test(terms.clone()),
                #[cfg(feature = "proofs")]
                None,
                Some(&CheckControl::new(&CheckLimits::default())),
            )
            .unwrap();
        assert_eq!(kernel.retain_clause(id).unwrap().literals(), terms);
    }

    #[test]
    fn controlled_backtrack_poison_blocks_partial_trail_and_identity_reuse() {
        let mut session = Session::new();
        let terms: Vec<_> = (0..128)
            .map(|index| synthetic(atom(&mut session, &format!("v{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            kernel.new_level();
            for &literal in &terms {
                kernel.assign_decision(literal).unwrap();
            }
            kernel
        };
        let mut stopped = setup();
        let before = stopped.trail_len();
        let next_identity = stopped.next_occurrence;
        let (control, calls) = tick_control(Some(40));
        assert_eq!(
            stopped.backtrack_to_controlled(0, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 40);
        assert!(stopped.trail.len() < before);
        assert_eq!(stopped.next_occurrence, next_identity);
        assert_eq!(stopped.discard_only, Some(StopReason::TimedOut));
        let fresh = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            stopped.propagate_controlled(&fresh),
            Err(StopReason::TimedOut)
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| stopped.trail())).is_err()
        );
        let mut complete = setup();
        let event = complete.backtrack_to_controlled(0, &fresh).unwrap();
        assert_eq!(event.removed.len(), before);
        assert_eq!(complete.trail_len(), 0);
        complete.new_level();
        assert_eq!(
            complete.assign_decision(terms[0]).unwrap(),
            OccurrenceId(next_identity.unwrap())
        );
    }

    #[test]
    fn controlled_backtrack_stops_inside_pending_watch_restoration() {
        let mut session = Session::new();
        let trigger = synthetic(atom(&mut session, "trigger"));
        let consequences: Vec<_> = (0..64)
            .map(|index| synthetic(atom(&mut session, &format!("c{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            for (index, &literal) in consequences.iter().enumerate() {
                kernel.insert_test_clause(
                    SatClauseId::Learned(1000 + index as u64),
                    vec![opposite(trigger), literal],
                );
            }
            kernel.new_level();
            kernel.assign_decision(trigger).unwrap();
            assert!(matches!(
                kernel.propagate_one(),
                PropagationStep::Assigned(_)
            ));
            assert!(kernel.pending_watches.is_some());
            kernel
        };
        let mut stopped = setup();
        let pending = stopped.pending_watches.as_ref().unwrap().pending.len();
        let (control, calls) = tick_control(Some(15));
        assert_eq!(
            stopped.backtrack_to_controlled(0, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 15);
        assert!(pending > 15);
        assert_eq!(stopped.discard_only, Some(StopReason::TimedOut));
        assert!(stopped.pending_watches.is_none());
        assert_eq!(
            stopped.backtrack_to_controlled(0, &CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        let mut complete = setup();
        complete
            .backtrack_to_controlled(0, &CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert_eq!(
            complete.watches[&opposite(trigger)].len(),
            consequences.len()
        );
        complete.new_level();
        complete.assign_decision(trigger).unwrap();
        assert_eq!(complete.propagate(), Propagation::FixedPoint);
        for &literal in &consequences {
            assert!(complete.current_occurrence(literal).is_some());
        }
    }

    #[test]
    fn controlled_rebind_stops_in_compatibility_or_backtrack() {
        let mut session = Session::new();
        let decisions: Vec<_> = (0..64)
            .map(|index| synthetic(atom(&mut session, &format!("r{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let old = make_checked(&mut session, truth);
        let next_snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let next = check(
            Encoding::from_snapshot(next_snapshot.clone()).unwrap(),
            &next_snapshot,
        )
        .unwrap();
        let setup = |with_trail: bool| {
            let mut kernel = SatKernel::new(&old);
            for index in 0..256 {
                kernel.insert_test_clause(
                    SatClauseId::Learned(3000 + index),
                    vec![decisions[0], opposite(decisions[0])],
                );
            }
            if with_trail {
                kernel.new_level();
                for &literal in &decisions {
                    kernel.assign_decision(literal).unwrap();
                }
            }
            kernel
        };
        let mut stopped = setup(true);
        let original_trail = stopped.trail();
        let (control, calls) = tick_control(Some(60));
        assert_eq!(
            stopped.rebind_capture_controlled(&old, &next, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 60);
        assert_eq!(stopped.trail(), original_trail);
        assert!(stopped.identity.same_capture(&old));
        assert_eq!(stopped.discard_only, None);
        let complete = stopped
            .rebind_capture_controlled(&old, &next, &CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert_eq!(complete.removed.len(), original_trail.len());
        assert!(stopped.identity.same_capture(&next));

        let mut precheck = setup(false);
        let (counting, calls) = tick_control(None);
        precheck
            .rebind_capture_controlled(&old, &next, &counting)
            .unwrap();
        let precheck_calls = calls.get();
        let mut partial = setup(true);
        let (control, calls) = tick_control(Some(precheck_calls + 20));
        assert_eq!(
            partial.rebind_capture_controlled(&old, &next, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), precheck_calls + 20);
        assert!(partial.trail.len() < original_trail.len());
        assert_eq!(partial.discard_only, Some(StopReason::TimedOut));
        assert!(partial.identity.same_capture(&old));
    }

    #[test]
    fn controlled_reason_stops_while_scanning_missing_assignment_literal() {
        let mut session = Session::new();
        let terms: Vec<_> = (0..96)
            .map(|index| atom(&mut session, &format!("reason{index}")))
            .collect();
        let target = atom(&mut session, "target");
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let literals: Vec<_> = terms.iter().copied().map(synthetic).collect();
        let target = synthetic(target);
        let mut kernel = SatKernel::new(&checked);
        kernel.new_level();
        for &literal in &literals {
            kernel.assign_decision(opposite(literal)).unwrap();
        }
        let assigned = SatClauseId::Learned(100);
        kernel.insert_test_clause(assigned, vec![target]);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let occurrence = kernel.current_occurrence(target).unwrap();
        let invalid_reason = SatClauseId::Learned(101);
        kernel.insert_test_clause(invalid_reason, literals);
        kernel.set_reason_for_test(occurrence, invalid_reason);
        let (control, calls) = tick_control(Some(48));
        assert!(matches!(
            kernel.validated_reason_controlled(occurrence, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 48);
        assert!(matches!(
            kernel.validated_reason(occurrence),
            Err(ReasonError::InvalidPrefix)
        ));
    }

    #[test]
    fn paused_watch_scan_keeps_new_watches_and_replays_after_noop_backtrack() {
        let mut session = Session::new();
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|name| synthetic(atom(&mut session, name)));
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        kernel.insert_test_clause(SatClauseId::Learned(100), vec![opposite(x), a]);
        kernel.insert_test_clause(SatClauseId::Learned(101), vec![opposite(x), b]);
        kernel.new_level();
        kernel.assign_decision(x).unwrap();
        let PropagationStep::Assigned(first) = kernel.propagate_one() else {
            panic!("first watch must propagate");
        };
        assert!(first.literal == a || first.literal == b);
        assert!(kernel
            .current_occurrence(if first.literal == a { b } else { a })
            .is_none());
        assert!(kernel.pending_watches.is_some());
        let unchanged = kernel.backtrack_to(kernel.level()).unwrap();
        assert!(unchanged.removed.is_empty());
        assert_eq!(
            kernel.current_occurrence(first.literal),
            Some(first.occurrence)
        );
        kernel.insert_test_clause(SatClauseId::Learned(102), vec![opposite(x), c]);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        for literal in [a, b, c] {
            assert!(kernel.current_occurrence(literal).is_some());
        }
        assert_reason_prefix(&kernel);
        let old = kernel.current_occurrence(c).unwrap();
        kernel.backtrack_to(0).unwrap();
        assert_eq!(kernel.occurrence_index(old), None);
        kernel.new_level();
        kernel.assign_decision(x).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert_ne!(kernel.current_occurrence(c), Some(old));
        assert_reason_prefix(&kernel);
    }

    #[test]
    fn timed_stop_after_watch_move_restores_remaining_bucket() {
        let mut session = Session::new();
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|name| synthetic(atom(&mut session, name)));
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            assert_eq!(
                kernel.propagate_controlled(&CheckControl::new(&CheckLimits::default())),
                Ok(Propagation::FixedPoint)
            );
            kernel.insert_test_clause(SatClauseId::Learned(100), vec![opposite(x), c]);
            kernel.insert_test_clause(SatClauseId::Learned(101), vec![opposite(x), a, b]);
            kernel.new_level();
            kernel.assign_decision(x).unwrap();
            kernel.assign_decision(opposite(a)).unwrap();
            kernel
        };
        let mut baseline = setup();
        assert_eq!(baseline.propagate(), Propagation::FixedPoint);
        let expected: Vec<_> = baseline
            .trail()
            .iter()
            .map(|event| (event.literal, event.reason, event.level))
            .collect();

        let mut resumed = false;
        for stop_at in 1..80 {
            let mut kernel = setup();
            let calls = Rc::new(Cell::new(0));
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(Duration::from_nanos(1)),
                    ..CheckLimits::default()
                },
                {
                    let calls = Rc::clone(&calls);
                    move || {
                        calls.set(calls.get() + 1);
                        if calls.get() >= stop_at {
                            Duration::from_nanos(1)
                        } else {
                            Duration::ZERO
                        }
                    }
                },
            );
            if kernel.propagate_one_controlled(&control) != Err(StopReason::TimedOut)
                || !kernel.watches.get(&b).is_some_and(|watches| {
                    watches
                        .iter()
                        .any(|watch| watch.clause == SatClauseId::Learned(101))
                })
                || kernel.watch_visits == 0
            {
                continue;
            }
            assert_eq!(
                kernel.propagate_controlled(&CheckControl::new(&CheckLimits::default())),
                Ok(Propagation::FixedPoint)
            );
            let actual: Vec<_> = kernel
                .trail()
                .iter()
                .map(|event| (event.literal, event.reason, event.level))
                .collect();
            assert_eq!(actual, expected);
            assert_reason_prefix(&kernel);
            resumed = true;
            break;
        }
        assert!(resumed, "test clock never stopped after a watch move");
    }

    #[test]
    fn controlled_unit_scan_stops_after_progress_and_resumes() {
        let mut session = Session::new();
        let x = synthetic(atom(&mut session, "x"));
        let y = synthetic(atom(&mut session, "y"));
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(
            kernel.propagate_controlled(&CheckControl::new(&CheckLimits::default())),
            Ok(Propagation::FixedPoint)
        );
        for index in 0..64 {
            kernel.insert_test_clause(SatClauseId::Learned(500 + index), vec![x]);
        }
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= 20 {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            kernel.propagate_controlled(&control),
            Err(StopReason::TimedOut)
        );
        assert!(kernel.unit_head > 1 && kernel.unit_head < kernel.units.len());
        assert_eq!(
            kernel.propagate_controlled(&CheckControl::new(&CheckLimits::default())),
            Ok(Propagation::FixedPoint)
        );
        assert_eq!(
            kernel
                .trail()
                .iter()
                .filter(|event| event.literal == x)
                .count(),
            1
        );
        assert_reason_prefix(&kernel);
        kernel.insert_test_clause(SatClauseId::Learned(700), vec![y]);
        kernel.exhaust_occurrences_for_test();
        assert_eq!(
            kernel.propagate_one_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(StopReason::ResourceExhausted(
                ResourceKind::IdentityCapacity
            ))
        );
    }

    #[test]
    fn controlled_construction_stops_within_long_source_clause() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..96)
            .map(|index| atom(&mut session, &format!("p{index}")))
            .collect();
        let root = session.construct(Operator::Or, &atoms).unwrap();
        let checked = make_checked(&mut session, root);
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= 80 {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            SatKernel::try_new_controlled(&checked, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert!(calls.get() >= 80);
        let resumed =
            SatKernel::try_new_controlled(&checked, &CheckControl::new(&CheckLimits::default()))
                .unwrap();
        assert_eq!(
            resumed.clause_order.len(),
            checked.encoding().clauses().len()
        );
    }

    #[test]
    fn paused_watch_bucket_visits_each_clause_once() {
        let mut session = Session::new();
        let x = synthetic(atom(&mut session, "x"));
        let targets: Vec<_> = (0..64)
            .map(|index| synthetic(atom(&mut session, &format!("y{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        for (index, &target) in targets.iter().enumerate() {
            kernel.insert_test_clause(
                SatClauseId::Learned(index as u64 + 100),
                vec![opposite(x), target],
            );
        }
        kernel.new_level();
        kernel.assign_decision(x).unwrap();
        let before = kernel.watch_visits;
        for _ in &targets {
            assert!(matches!(
                kernel.propagate_one(),
                PropagationStep::Assigned(_)
            ));
        }
        assert_eq!(kernel.propagate_one(), PropagationStep::FixedPoint);
        assert_eq!(kernel.watch_visits - before, targets.len());
        assert_reason_prefix(&kernel);
    }

    #[test]
    fn sat_conflict_follows_each_observed_propagation() {
        let mut session = Session::new();
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|name| synthetic(atom(&mut session, name)));
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        for (number, clause) in [
            vec![opposite(x), a],
            vec![opposite(x), b],
            vec![opposite(a), c],
            vec![opposite(b), opposite(c)],
        ]
        .into_iter()
        .enumerate()
        {
            kernel.insert_test_clause(SatClauseId::Learned(number as u64 + 100), clause);
        }
        kernel.new_level();
        kernel.assign_decision(x).unwrap();
        let mut observed = Vec::new();
        loop {
            match kernel.propagate_one() {
                PropagationStep::Assigned(event) => {
                    assert_eq!(kernel.trail_event_at(kernel.trail_len() - 1), Some(event));
                    observed.push(event);
                    assert_reason_prefix(&kernel);
                }
                PropagationStep::Conflict(_) => break,
                other => panic!("expected conflict after propagations: {other:?}"),
            }
        }
        assert!(observed.len() >= 2);
        assert!(observed
            .windows(2)
            .all(|pair| pair[0].occurrence != pair[1].occurrence));
    }

    #[test]
    fn theory_conflict_pauses_before_next_watched_assignment() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Disabled);
        let mut kernel = SatKernel::new(&checked);
        let mut mirror = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        loop {
            match kernel.propagate_one() {
                PropagationStep::Assigned(event) => {
                    assert!(mirror
                        .on_assignment(&kernel, event)
                        .unwrap()
                        .conflict
                        .is_none());
                }
                PropagationStep::FixedPoint => break,
                other => panic!("unexpected root propagation: {other:?}"),
            }
        }
        let Variable::Theory(TheoryAtom::Equality(left, _)) = cause.variable else {
            panic!("expected equality cause");
        };
        let later = lit(
            Variable::DistinctPair {
                term: left,
                left: usize::MAX,
                right: usize::MAX,
            },
            false,
        );
        kernel.insert_test_clause(SatClauseId::Learned(100), vec![opposite(cause), later]);
        kernel.insert_test_clause(
            SatClauseId::Learned(101),
            vec![opposite(cause), opposite(conclusion)],
        );
        for replay in 0..2 {
            kernel.new_level();
            mirror.sync_levels(&kernel).unwrap();
            kernel.assign_decision(cause).unwrap();
            let decision = kernel.trail_event_at(kernel.trail_len() - 1).unwrap();
            assert!(mirror
                .on_assignment(&kernel, decision)
                .unwrap()
                .conflict
                .is_none());
            let conflict = loop {
                let PropagationStep::Assigned(event) = kernel.propagate_one() else {
                    panic!("equality conflict assignment must precede later watch");
                };
                let update = mirror.on_assignment(&kernel, event).unwrap();
                if update.conflict.is_some() {
                    assert_eq!(event.literal, opposite(conclusion));
                    break event.occurrence;
                }
            };
            assert!(kernel.current_occurrence(later).is_none());
            assert_eq!(mirror.events(), kernel.trail());
            let backtrack = kernel.backtrack_to(0).unwrap();
            mirror.on_backtrack(&kernel, &backtrack).unwrap();
            assert_eq!(kernel.occurrence_index(conflict), None);
            assert_eq!(mirror.events(), kernel.trail());
            if replay == 0 {
                assert!(kernel.pending_watches.is_none());
            }
        }
    }

    fn theory_fixture(proof_mode: ProofMode) -> (Arc<CheckedEncoding>, Literal, Literal) {
        let (_, checked, cause, conclusion, _) =
            theory_fixture_with_session(proof_mode, false, false);
        (checked, cause, conclusion)
    }

    fn transport_form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("retained-transport.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected source form");
        };
        form
    }

    fn theory_fixture_with_session(
        proof_mode: ProofMode,
        old_assumption: bool,
        textual: bool,
    ) -> (Session, Arc<CheckedEncoding>, Literal, Literal, Term) {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Default::default(),
            proof_mode,
        })
        .unwrap();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let b = session.declare("b", &[], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let fab = session.construct(Operator::Equal, &[fa, fb]).unwrap();
        if textual {
            let equality = elaborate(&mut session, transport_form("(= a b)")).unwrap();
            assert_eq!(equality.term, ab);
            session.assert_elaborated(equality, None).unwrap();
            let congruent = elaborate(&mut session, transport_form("(= (f a) (f b))")).unwrap();
            assert_eq!(congruent.term, fab);
            session.assert_elaborated(congruent, None).unwrap();
        } else {
            session.assert(ab, None).unwrap();
            session.assert(fab, None).unwrap();
        }
        let boolean = session.bool_sort();
        let p = session.declare("p", &[], boolean).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let assumptions = if old_assumption { vec![p] } else { vec![] };
        let snapshot = session
            .prepare_query(&assumptions, CheckLimits::default())
            .unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let ab = checked.encoding().term_literal(ab).unwrap();
        let fab = checked.encoding().term_literal(fab).unwrap();
        (session, checked, ab, fab, p)
    }

    fn theory_consequence(
        checked: &Arc<CheckedEncoding>,
        kernel: &mut SatKernel,
        cause: Literal,
        conclusion: Literal,
        #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
    ) -> CheckedTheoryClause {
        let mut trail = TheoryTrail::new(Arc::clone(checked), kernel).unwrap();
        kernel.new_level();
        trail.sync_levels(kernel).unwrap();
        kernel.assign_decision(cause).unwrap();
        let event = *kernel.trail().last().unwrap();
        let update = trail.on_assignment(kernel, event).unwrap();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == conclusion)
            .unwrap();
        #[cfg(feature = "proofs")]
        let evidence = if let Some(proofs) = proofs {
            check_evidence_with_proofs(Arc::clone(checked), kernel, &claim.evidence, proofs)
                .unwrap()
        } else {
            check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap()
        };
        #[cfg(not(feature = "proofs"))]
        let evidence = check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap();
        derive_consequence(evidence, claim).unwrap()
    }

    struct RetainedTheoryWork {
        clause: RetainedClause,
        #[cfg(feature = "proofs")]
        proof: Option<crate::conflict::RetainedProof>,
    }

    fn registered_theory_work(
        checked: &Arc<CheckedEncoding>,
        cause: Literal,
        conclusion: Literal,
        proof_mode: ProofMode,
    ) -> RetainedTheoryWork {
        let mut kernel = SatKernel::new(checked);
        #[cfg(feature = "proofs")]
        let mut proofs =
            (proof_mode == ProofMode::Enabled).then(|| ProofStore::new(checked).unwrap());
        #[cfg(not(feature = "proofs"))]
        let _ = proof_mode;
        let theory = theory_consequence(
            checked,
            &mut kernel,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            proofs.as_ref(),
        );
        let registration = kernel
            .register_theory_clause(
                checked,
                theory,
                #[cfg(feature = "proofs")]
                proofs.as_mut(),
            )
            .unwrap();
        let clause = kernel.retain_clause(registration.id).unwrap();
        #[cfg(feature = "proofs")]
        let proof = proofs
            .as_ref()
            .map(|store| store.retain_checked(&clause, checked).unwrap());
        RetainedTheoryWork {
            clause,
            #[cfg(feature = "proofs")]
            proof,
        }
    }

    #[test]
    fn controlled_theory_registration_stops_before_commit_and_keeps_invalid_distinct() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Disabled);
        let setup = |extra: usize| {
            let mut kernel = SatKernel::new(&checked);
            let clause = theory_consequence(
                &checked,
                &mut kernel,
                cause,
                conclusion,
                #[cfg(feature = "proofs")]
                None,
            );
            for index in 0..extra {
                kernel.insert_test_clause(
                    SatClauseId::Learned(1000 + index as u64),
                    vec![opposite(cause), conclusion],
                );
            }
            (kernel, clause)
        };
        let (mut baseline, clause) = setup(0);
        let (counting, calls) = tick_control(None);
        let expected = baseline
            .register_theory_clause_controlled(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
                &counting,
            )
            .unwrap();
        let baseline_calls = calls.get();
        let (mut stopped, clause) = setup(256);
        let before = (
            stopped.clause_order.len(),
            stopped.watches.len(),
            stopped.trail_len(),
        );
        let (control, calls) = tick_control(Some(baseline_calls + 32));
        assert_eq!(
            stopped.register_theory_clause_controlled(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
                &control,
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), baseline_calls + 32);
        assert_eq!(
            (
                stopped.clause_order.len(),
                stopped.watches.len(),
                stopped.trail_len()
            ),
            before
        );
        assert!(stopped
            .retain_clause(SatClauseId::DelayedTheory(1))
            .is_none());
        assert_eq!(stopped.discard_only, None);

        let (mut complete, clause) = setup(256);
        let registration = complete
            .register_theory_clause_controlled(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
        assert_eq!(registration, expected);
        assert!(complete.retain_clause(registration.id).is_some());

        let (mut stale, clause) = setup(0);
        stale.backtrack_to(0).unwrap();
        assert_eq!(
            stale.register_theory_clause_controlled(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
                &CheckControl::new(&CheckLimits::default()),
            ),
            Err(ProducerFailure::Invalid(TheoryRegisterError::WrongPrefix))
        );
        let (mut exhausted, clause) = setup(0);
        exhausted.next_occurrence = None;
        assert_eq!(
            exhausted.register_theory_clause_controlled(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
                &CheckControl::new(&CheckLimits::default()),
            ),
            Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
                ResourceKind::IdentityCapacity
            )))
        );
    }

    #[test]
    fn controlled_learning_stops_in_certificate_and_body_before_mutation() {
        let mut session = Session::new();
        let decisions: Vec<_> = (0..64)
            .map(|index| synthetic(atom(&mut session, &format!("d{index}"))))
            .collect();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            kernel.insert_test_clause(
                SatClauseId::Learned(900),
                decisions.iter().copied().map(opposite).collect(),
            );
            for &literal in &decisions {
                kernel.new_level();
                kernel.assign_decision(literal).unwrap();
            }
            let Propagation::Conflict(conflict) = kernel.propagate() else {
                panic!("wide test clause must conflict");
            };
            let analyzed = analyze(
                &kernel,
                conflict,
                &[],
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
            (kernel, analyzed)
        };
        let (kernel, analyzed) = setup();
        let (counting, certificate_calls) = tick_control(None);
        check_certificate_controlled(&kernel, &analyzed, &[], &counting).unwrap();
        let certificate_calls = certificate_calls.get();
        assert!(certificate_calls > 64);
        for stop_at in [certificate_calls / 2, certificate_calls + 32] {
            let (mut kernel, analyzed) = setup();
            let before = (
                kernel.trail(),
                kernel.clause_order.len(),
                kernel.watches.len(),
            );
            let (control, calls) = tick_control(Some(stop_at));
            assert_eq!(
                kernel.learn_and_backjump_controlled(
                    &analyzed,
                    &[],
                    #[cfg(feature = "proofs")]
                    None,
                    &control,
                ),
                Err(ProducerFailure::Stopped(StopReason::TimedOut))
            );
            assert_eq!(calls.get(), stop_at);
            assert_eq!(
                (
                    kernel.trail(),
                    kernel.clause_order.len(),
                    kernel.watches.len()
                ),
                before
            );
            assert_eq!(kernel.discard_only, None);
        }
        let (mut unbounded, analyzed) = setup();
        let expected = unbounded
            .learn_and_backjump(
                &analyzed,
                &[],
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        let (mut controlled, analyzed) = setup();
        let actual = controlled
            .learn_and_backjump_controlled(
                &analyzed,
                &[],
                #[cfg(feature = "proofs")]
                None,
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
        assert_eq!(actual.id, expected.id);
        assert_eq!(actual.backjump_level, expected.backjump_level);
        assert_eq!(
            controlled
                .trail()
                .iter()
                .map(|e| (e.literal, e.level))
                .collect::<Vec<_>>(),
            unbounded
                .trail()
                .iter()
                .map(|e| (e.literal, e.level))
                .collect::<Vec<_>>()
        );
        assert_reason_prefix(&controlled);
    }

    #[test]
    fn controlled_activation_and_status_stop_inside_wide_theory_body() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let nodes: Vec<_> = (0..33)
            .map(|index| {
                let declaration = session.declare(format!("n{index}"), &[], sort).unwrap();
                session.apply(declaration, &[]).unwrap()
            })
            .collect();
        let links: Vec<_> = nodes
            .windows(2)
            .map(|pair| session.construct(Operator::Equal, pair).unwrap())
            .collect();
        let endpoint = session
            .construct(Operator::Equal, &[nodes[0], *nodes.last().unwrap()])
            .unwrap();
        for &term in links.iter().chain(std::iter::once(&endpoint)) {
            session.assert(term, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let endpoint_literal = checked.encoding().term_literal(endpoint).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut claim = None;
        for &link in &links {
            kernel.new_level();
            trail.sync_levels(&kernel).unwrap();
            let literal = checked.encoding().term_literal(link).unwrap();
            kernel.assign_decision(literal).unwrap();
            let event = *kernel.trail().last().unwrap();
            let update = trail.on_assignment(&kernel, event).unwrap();
            claim = update
                .consequences
                .iter()
                .find(|claim| claim.literal == endpoint_literal)
                .cloned()
                .or(claim);
        }
        let claim = claim.expect("transitive endpoint consequence");
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        let clause = derive_consequence(evidence, &claim).unwrap();
        assert!(clause.body().len() > 20);
        let registered = kernel
            .register_theory_clause(
                &checked,
                clause,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        let before = kernel.trail();
        let (control, calls) = tick_control(Some(15));
        assert_eq!(
            kernel.checked_theory_status_controlled(registered.id, &control),
            Err(StopReason::TimedOut)
        );
        assert_eq!(calls.get(), 15);
        assert_eq!(kernel.trail(), before);
        let (control, calls) = tick_control(Some(15));
        assert_eq!(
            kernel.activate_theory_clause_controlled(registered.id, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 15);
        assert_eq!(kernel.trail(), before);
        let fresh = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            kernel.checked_theory_status_controlled(registered.id, &fresh),
            Ok(kernel.checked_theory_status(registered.id))
        );
        assert_eq!(
            kernel.activate_theory_clause_controlled(registered.id, &fresh),
            kernel
                .activate_theory_clause(registered.id)
                .map_err(ProducerFailure::Invalid)
        );
    }

    #[test]
    fn registered_theory_clause_immediately_propagates_and_survives_backtrack() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Disabled);
        let mut kernel = SatKernel::new(&checked);
        let theory = theory_consequence(
            &checked,
            &mut kernel,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            None,
        );
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert_eq!(kernel.propagation_head, kernel.trail_len());
        let registration = kernel
            .register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        let TheoryClauseStatus::Unit(occurrence) = registration.status else {
            panic!("theory clause must assert immediately");
        };
        assert_eq!(kernel.current_occurrence(conclusion), Some(occurrence));
        let retained = kernel.retain_clause(registration.id).unwrap();
        assert!(retained.checked_theory().is_some());
        assert_eq!(retained.literals(), &[opposite(cause), conclusion]);
        assert_eq!(
            kernel.reason_for(occurrence).unwrap().unwrap().clause,
            registration.id
        );
        assert_reason_prefix(&kernel);

        kernel.backtrack_to(0).unwrap();
        assert_eq!(
            kernel.retain_clause(registration.id).unwrap().literals(),
            retained.literals()
        );
        assert_eq!(
            kernel.checked_theory_status(registration.id),
            Some(ClauseEvaluation::Open)
        );
        let mut replay = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        kernel.new_level();
        replay.sync_levels(&kernel).unwrap();
        kernel.assign_decision(cause).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let repeated = kernel.current_occurrence(conclusion).unwrap();
        assert_ne!(repeated, occurrence);
        assert_eq!(
            kernel.reason_for(repeated).unwrap().unwrap().clause,
            registration.id
        );
        assert_reason_prefix(&kernel);
        let mut claim = None;
        for event in kernel.trail() {
            let update = replay.on_assignment(&kernel, event).unwrap();
            if event.literal == cause {
                claim = update
                    .consequences
                    .into_iter()
                    .find(|claim| claim.literal == conclusion);
            }
        }
        let claim = claim.unwrap();
        check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
    }

    #[test]
    fn satisfied_theory_clause_watches_late_literal_after_backtrack() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let b = session.declare("b", &[], sort).unwrap();
        let c = session.declare("c", &[], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let c = session.apply(c, &[]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let bc = session.construct(Operator::Equal, &[b, c]).unwrap();
        let ac = session.construct(Operator::Equal, &[a, c]).unwrap();
        for assertion in [ab, bc, ac] {
            session.assert(assertion, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let [ab, bc, ac] = [ab, bc, ac].map(|term| checked.encoding().term_literal(term).unwrap());
        for initial in [ac, opposite(ac)] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            let mut update = None;
            for premise in [ab, bc] {
                kernel.new_level();
                trail.sync_levels(&kernel).unwrap();
                kernel.assign_decision(premise).unwrap();
                assert_eq!(kernel.propagate(), Propagation::FixedPoint);
                for event in kernel.trail().into_iter().skip(trail.events().len()) {
                    update = Some(trail.on_assignment(&kernel, event).unwrap());
                }
            }
            let update = update.unwrap();
            let claim = update
                .consequences
                .iter()
                .find(|claim| claim.literal == ac)
                .unwrap();
            let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
            let theory = derive_consequence(evidence, claim).unwrap();
            assert_eq!(theory.body(), &[opposite(ab), opposite(bc), ac]);

            kernel.new_level();
            kernel.assign_decision(initial).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            let registered = kernel
                .register_theory_clause(
                    &checked,
                    theory,
                    #[cfg(feature = "proofs")]
                    None,
                )
                .unwrap();
            assert_eq!(
                registered.status,
                if initial == ac {
                    TheoryClauseStatus::Satisfied
                } else {
                    TheoryClauseStatus::Conflict
                }
            );
            assert!(kernel.clauses[&registered.id].watched.contains(&2));

            kernel.backtrack_to(2).unwrap();
            kernel.new_level();
            kernel.assign_decision(opposite(ac)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::Conflict(registered.id));

            kernel.backtrack_to(1).unwrap();
            kernel.new_level();
            kernel.assign_decision(opposite(ac)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            let implied = kernel.current_occurrence(opposite(bc)).unwrap();
            assert_eq!(
                kernel.reason_for(implied).unwrap().unwrap().clause,
                registered.id
            );
        }
    }

    #[test]
    fn theory_registration_classifies_satisfied_conflict_and_rejects_stale() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Disabled);
        for (value, expected) in [
            (conclusion, TheoryClauseStatus::Satisfied),
            (opposite(conclusion), TheoryClauseStatus::Conflict),
        ] {
            let mut kernel = SatKernel::new(&checked);
            let theory = theory_consequence(
                &checked,
                &mut kernel,
                cause,
                conclusion,
                #[cfg(feature = "proofs")]
                None,
            );
            kernel.new_level();
            kernel.assign_decision(value).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            let result = kernel
                .register_theory_clause(
                    &checked,
                    theory,
                    #[cfg(feature = "proofs")]
                    None,
                )
                .unwrap();
            assert_eq!(result.status, expected);
            if expected == TheoryClauseStatus::Conflict {
                let analyzed = analyze(
                    &kernel,
                    result.id,
                    &[],
                    #[cfg(feature = "proofs")]
                    None,
                )
                .unwrap();
                check_certificate(&kernel, &analyzed, &[]).unwrap();
            }
        }

        let mut kernel = SatKernel::new(&checked);
        let theory = theory_consequence(
            &checked,
            &mut kernel,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            None,
        );
        kernel.backtrack_to(0).unwrap();
        let prior = (
            kernel.clause_order.len(),
            kernel.next_theory,
            kernel.trail_len(),
        );
        assert_eq!(
            kernel.register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(TheoryRegisterError::WrongPrefix)
        );
        assert_eq!(
            prior,
            (
                kernel.clause_order.len(),
                kernel.next_theory,
                kernel.trail_len()
            )
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_theory_registration_stops_inside_proof_preparation() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            let proofs = ProofStore::new(&checked).unwrap();
            let theory =
                theory_consequence(&checked, &mut kernel, cause, conclusion, Some(&proofs));
            kernel.new_level();
            kernel.assign_decision(opposite(conclusion)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            (kernel, proofs, theory)
        };
        let (mut prefix_kernel, _prefix_store, prefix_theory) = setup();
        let (counting, prefix_calls) = tick_control(None);
        assert_eq!(
            prefix_kernel.register_theory_clause_controlled(
                &checked,
                prefix_theory,
                None,
                &counting,
            ),
            Err(ProducerFailure::Invalid(TheoryRegisterError::InvalidProof))
        );
        let (mut stopped, mut proofs, theory) = setup();
        let before = (
            stopped.clause_order.len(),
            stopped.trail_len(),
            stopped.next_theory,
            proofs.retained_counts(),
        );
        let stop_at = prefix_calls.get() + 5;
        let (control, calls) = tick_control(Some(stop_at));
        assert_eq!(
            stopped.register_theory_clause_controlled(
                &checked,
                theory,
                Some(&mut proofs),
                &control,
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), stop_at);
        assert_eq!(
            (
                stopped.clause_order.len(),
                stopped.trail_len(),
                stopped.next_theory,
                proofs.retained_counts(),
            ),
            before
        );
        let (mut fresh, mut proofs, theory) = setup();
        let registration = fresh
            .register_theory_clause_controlled(
                &checked,
                theory,
                Some(&mut proofs),
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
        let retained = fresh.retain_clause(registration.id).unwrap();
        proofs
            .retain_checked_controlled(
                &retained,
                &checked,
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn theory_conflict_learns_with_retained_checked_proof_after_rollback() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let mut kernel = SatKernel::new(&checked);
        let mut proofs = ProofStore::new(&checked).unwrap();
        let theory = theory_consequence(&checked, &mut kernel, cause, conclusion, Some(&proofs));
        kernel.new_level();
        kernel.assign_decision(opposite(conclusion)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let registered = kernel
            .register_theory_clause(&checked, theory, Some(&mut proofs))
            .unwrap();
        assert_eq!(registered.status, TheoryClauseStatus::Conflict);
        let retained = kernel.retain_clause(registered.id).unwrap();
        let theory_proof = proofs.retain_checked(&retained, &checked).unwrap();
        let analyzed = analyze(&kernel, registered.id, &[], Some(&proofs)).unwrap();
        check_certificate(&kernel, &analyzed, &[]).unwrap();
        let learned = kernel
            .learn_and_backjump(&analyzed, &[], Some(&mut proofs))
            .unwrap();
        let retained_learned = kernel.retain_clause(learned.id).unwrap();
        assert_ne!(retained_learned.literals(), analyzed.learned());
        let learned_proof = proofs.retain_checked(&retained_learned, &checked).unwrap();
        assert_reason_prefix(&kernel);
        kernel.backtrack_to(0).unwrap();
        assert_eq!(theory_proof.check(&checked), Ok(()));
        assert_eq!(learned_proof.check(&checked), Ok(()));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_proof_mode_registers_and_learns_equivalent_checked_proofs() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let mut kernel = SatKernel::new(&checked);
        let mut proofs = ProofStore::new(&checked).unwrap();
        let theory = theory_consequence(&checked, &mut kernel, cause, conclusion, Some(&proofs));
        kernel.new_level();
        kernel.assign_decision(opposite(conclusion)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let control = CheckControl::new(&CheckLimits::default());
        let registered = kernel
            .register_theory_clause_controlled(&checked, theory, Some(&mut proofs), &control)
            .unwrap();
        assert_eq!(registered.status, TheoryClauseStatus::Conflict);
        let analyzed = analyze(&kernel, registered.id, &[], Some(&proofs)).unwrap();
        let prior_trail = kernel.trail();
        let prior_clauses = kernel.clause_order.len();
        let prior_watches = kernel.watches.len();
        assert_eq!(
            kernel.learn_and_backjump_controlled(&analyzed, &[], None, &control),
            Err(ProducerFailure::Invalid(LearnError::InvalidCertificate(
                ConflictError::InvalidProof
            )))
        );
        assert_eq!(kernel.trail(), prior_trail);
        assert_eq!(kernel.clause_order.len(), prior_clauses);
        assert_eq!(kernel.watches.len(), prior_watches);
        assert_eq!(kernel.discard_only, None);
        let learned = kernel
            .learn_and_backjump_controlled(&analyzed, &[], Some(&mut proofs), &control)
            .unwrap();
        let registered_proof = proofs
            .retain_checked(&kernel.retain_clause(registered.id).unwrap(), &checked)
            .unwrap();
        let learned_proof = proofs
            .retain_checked(&kernel.retain_clause(learned.id).unwrap(), &checked)
            .unwrap();
        assert_eq!(registered_proof.check(&checked), Ok(()));
        assert_eq!(learned_proof.check(&checked), Ok(()));
        assert_reason_prefix(&kernel);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn stopped_proof_mode_backtrack_poison_requires_paired_worker_discard() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let term = match cause.variable {
            Variable::Theory(TheoryAtom::Equality(term, _)) => term,
            _ => panic!("equality premise"),
        };
        let setup = || {
            let mut kernel = SatKernel::new(&checked);
            let mut proofs = ProofStore::new(&checked).unwrap();
            let theory =
                theory_consequence(&checked, &mut kernel, cause, conclusion, Some(&proofs));
            for index in 0..64 {
                kernel.new_level();
                kernel
                    .assign_decision(lit(
                        Variable::DistinctPair {
                            term,
                            left: index,
                            right: index + 1,
                        },
                        false,
                    ))
                    .unwrap();
            }
            kernel.new_level();
            kernel.assign_decision(opposite(conclusion)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            let registered = kernel
                .register_theory_clause_controlled(
                    &checked,
                    theory,
                    Some(&mut proofs),
                    &CheckControl::new(&CheckLimits::default()),
                )
                .unwrap();
            assert_eq!(registered.status, TheoryClauseStatus::Conflict);
            let analyzed = analyze(&kernel, registered.id, &[], Some(&proofs)).unwrap();
            (kernel, proofs, analyzed)
        };
        let (mut baseline, mut proofs, analyzed) = setup();
        let (counting, calls) = tick_control(None);
        baseline
            .learn_and_backjump_controlled(&analyzed, &[], Some(&mut proofs), &counting)
            .unwrap();
        let full_polls = calls.get();
        let (mut stopped, mut proofs, analyzed) = setup();
        let prior_trail = stopped.trail_len();
        let (control, calls) = tick_control(Some(full_polls - 20));
        assert_eq!(
            stopped.learn_and_backjump_controlled(&analyzed, &[], Some(&mut proofs), &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), full_polls - 20);
        assert!(stopped.trail.len() < prior_trail);
        assert_eq!(stopped.discard_only, Some(StopReason::TimedOut));
        assert_eq!(
            stopped.propagate_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(StopReason::TimedOut)
        );
    }

    #[test]
    fn failed_theory_registration_is_atomic_and_never_reuses_id() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Disabled);
        let mut kernel = SatKernel::new(&checked);
        let theory = theory_consequence(
            &checked,
            &mut kernel,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            None,
        );
        let prior = (
            kernel.clause_order.len(),
            kernel.trail_len(),
            kernel.next_theory,
        );
        kernel.next_occurrence = None;
        assert_eq!(
            kernel.register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(TheoryRegisterError::IdentityExhausted)
        );
        assert_eq!(
            prior,
            (
                kernel.clause_order.len(),
                kernel.trail_len(),
                kernel.next_theory
            )
        );
        assert!(kernel
            .retain_clause(SatClauseId::DelayedTheory(1))
            .is_none());

        let mut foreign = SatKernel::new(&checked);
        let theory = theory_consequence(
            &checked,
            &mut foreign,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            None,
        );
        assert_eq!(
            kernel.register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(TheoryRegisterError::WrongCapture)
        );
        assert!(kernel
            .retain_clause(SatClauseId::DelayedTheory(1))
            .is_none());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_required_registration_rejects_missing_or_alien_store_atomically() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let mut kernel = SatKernel::new(&checked);
        let theory = theory_consequence(&checked, &mut kernel, cause, conclusion, None);
        let prior = (
            kernel.clause_order.len(),
            kernel.trail_len(),
            kernel.next_theory,
        );
        assert_eq!(
            kernel.register_theory_clause(&checked, theory, None),
            Err(TheoryRegisterError::InvalidProof)
        );
        assert_eq!(
            prior,
            (
                kernel.clause_order.len(),
                kernel.trail_len(),
                kernel.next_theory
            )
        );

        kernel.backtrack_to(0).unwrap();
        let theory = theory_consequence(&checked, &mut kernel, cause, conclusion, None);
        let (alien_checked, _, _) = theory_fixture(ProofMode::Enabled);
        let mut alien_store = ProofStore::new(&alien_checked).unwrap();
        let prior = (
            kernel.clause_order.len(),
            kernel.trail_len(),
            kernel.next_theory,
        );
        assert_eq!(
            kernel.register_theory_clause(&checked, theory, Some(&mut alien_store)),
            Err(TheoryRegisterError::InvalidProof)
        );
        assert_eq!(
            prior,
            (
                kernel.clause_order.len(),
                kernel.trail_len(),
                kernel.next_theory
            )
        );

        let theory = {
            let mut fresh = SatKernel::new(&checked);
            theory_consequence(&checked, &mut fresh, cause, conclusion, None)
        };
        assert_eq!(
            kernel.register_theory_clause(&checked, theory, None),
            Err(TheoryRegisterError::WrongCapture)
        );
        assert!(kernel
            .retain_clause(SatClauseId::DelayedTheory(1))
            .is_none());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn same_body_theory_proofs_reject_swapped_registered_token() {
        let (checked, cause, conclusion) = theory_fixture(ProofMode::Enabled);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut proofs = ProofStore::new(&checked).unwrap();
        kernel.new_level();
        trail.sync_levels(&kernel).unwrap();
        kernel.assign_decision(cause).unwrap();
        let event = *kernel.trail().last().unwrap();
        let update = trail.on_assignment(&kernel, event).unwrap();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == conclusion)
            .unwrap();
        let mut clauses = Vec::new();
        for _ in 0..2 {
            let evidence =
                check_evidence_with_proofs(Arc::clone(&checked), &kernel, &claim.evidence, &proofs)
                    .unwrap();
            clauses.push(derive_consequence(evidence, claim).unwrap());
        }
        let first = kernel
            .register_theory_clause(&checked, clauses.remove(0), Some(&mut proofs))
            .unwrap();
        assert!(matches!(first.status, TheoryClauseStatus::Unit(_)));
        let second = kernel
            .register_theory_clause(&checked, clauses.remove(0), Some(&mut proofs))
            .unwrap();
        assert_eq!(second.status, TheoryClauseStatus::Satisfied);
        let first = kernel.retain_clause(first.id).unwrap();
        let second = kernel.retain_clause(second.id).unwrap();
        assert_eq!(first.literals(), second.literals());
        assert_eq!(first.operational(), second.operational());
        assert!(proofs.retain_checked(&first, &checked).is_ok());
        assert!(proofs.retain_checked(&second, &checked).is_ok());

        let swapped = RetainedClause(Arc::new(ClauseOrigin {
            id: second.id(),
            body: ClauseBody::Theory(Arc::clone(first.checked_theory().unwrap())),
            operational: first.0.operational.clone(),
            proof_source: None,
            transport: None,
        }));
        assert!(matches!(
            proofs.retain_checked(&swapped, &checked),
            Err(ConflictError::InvalidProof)
        ));
        assert!(proofs.retain_checked(&second, &checked).is_ok());
    }

    fn conditional_with_theory_reason(proof_mode: ProofMode) {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Default::default(),
            proof_mode,
        })
        .unwrap();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let b = session.declare("b", &[], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let fab = session.construct(Operator::Equal, &[fa, fb]).unwrap();
        let not_fab = session.construct(Operator::Not, &[fab]).unwrap();
        session.assert(ab, None).unwrap();
        session.assert(not_fab, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        #[cfg(feature = "proofs")]
        let mut proofs = ProofStore::new(&checked);
        let first = checked.encoding().assertions()[0];
        let second = checked.encoding().assertions()[1];
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        kernel.new_level();
        trail.sync_levels(&kernel).unwrap();
        let first_occurrence = kernel.assign_decision(first.selector).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let mut update = None;
        for event in kernel.trail() {
            let discovered = trail.on_assignment(&kernel, event).unwrap();
            if event.literal == checked.encoding().term_literal(ab).unwrap() {
                update = Some(discovered);
            }
        }
        let update = update.unwrap();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == checked.encoding().term_literal(fab).unwrap())
            .unwrap();
        #[cfg(feature = "proofs")]
        let evidence = if let Some(proofs) = proofs.as_ref() {
            check_evidence_with_proofs(Arc::clone(&checked), &kernel, &claim.evidence, proofs)
                .unwrap()
        } else {
            check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap()
        };
        #[cfg(not(feature = "proofs"))]
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        let theory = derive_consequence(evidence, claim).unwrap();
        let registration = kernel
            .register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                proofs.as_mut(),
            )
            .unwrap();
        assert!(matches!(registration.status, TheoryClauseStatus::Unit(_)));
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let opposite = kernel
            .trail()
            .into_iter()
            .find(|event| event.literal == opposite(second.selector))
            .unwrap();
        let blocked = BlockedAssumption {
            position: AssumptionPosition {
                origin: AssumptionOrigin::Assertion(second.id),
                literal: second.selector,
            },
            ordinal: 1,
            opposite,
            applied: vec![AppliedAssumption {
                position: AssumptionPosition {
                    origin: AssumptionOrigin::Assertion(first.id),
                    literal: first.selector,
                },
                occurrence: first_occurrence,
                decision_level: 1,
                was_decision: true,
            }],
        };
        let certificate = certify_final_assumption(
            &kernel,
            &checked,
            blocked,
            #[cfg(feature = "proofs")]
            proofs.as_ref(),
        )
        .unwrap();
        check_final_assumption(
            &kernel,
            &checked,
            &certificate,
            #[cfg(feature = "proofs")]
            proofs.as_ref(),
        )
        .unwrap();
        let owned = crate::proof_root::OwnedTerminal::conditional(
            &checked,
            &kernel,
            &certificate,
            #[cfg(feature = "proofs")]
            proofs.as_ref(),
        )
        .unwrap();
        drop(certificate);
        drop(kernel);
        drop(trail);
        #[cfg(feature = "proofs")]
        drop(proofs);
        drop(session);
        drop(checked);
        assert_eq!(owned.check(), Ok(()));
    }

    #[test]
    fn registered_theory_reason_participates_in_conditional_assumption_certificate() {
        conditional_with_theory_reason(ProofMode::Disabled);
        #[cfg(feature = "proofs")]
        conditional_with_theory_reason(ProofMode::Enabled);
    }

    #[test]
    fn root_theory_reason_resolves_test_only_opposing_unit() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let aa = session.construct(Operator::Equal, &[a, a]).unwrap();
        let checked = Arc::new(make_checked(&mut session, aa));
        let literal = checked.encoding().term_literal(aa).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = trail.discover();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == literal)
            .unwrap();
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        let theory = derive_consequence(evidence, claim).unwrap();
        let registered = kernel
            .register_theory_clause(
                &checked,
                theory,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        assert!(matches!(registered.status, TheoryClauseStatus::Unit(_)));
        let test_id = SatClauseId::Learned(71);
        kernel.insert_test_clause(test_id, vec![opposite(literal)]);
        assert_eq!(kernel.propagate(), Propagation::Conflict(test_id));
        let analyzed = analyze(
            &kernel,
            test_id,
            &[],
            #[cfg(feature = "proofs")]
            None,
        )
        .unwrap();
        assert!(analyzed.learned().is_empty());
        check_certificate(&kernel, &analyzed, &[]).unwrap();

        kernel.insert_test_clause(SatClauseId::DelayedTheory(71), vec![opposite(literal)]);
        assert!(matches!(
            analyze(
                &kernel,
                SatClauseId::DelayedTheory(71),
                &[],
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(ConflictError::InvalidProof)
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn two_registered_theory_reasons_enter_one_checked_resolution_chain() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let sort = session.declare_sort("U").unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let mut terms = Vec::new();
        for name in ["a", "b", "c", "d"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
        }
        let applications: Vec<_> = terms
            .iter()
            .map(|&term| session.apply(f, &[term]).unwrap())
            .collect();
        let ab = session
            .construct(Operator::Equal, &[terms[0], terms[1]])
            .unwrap();
        let cd = session
            .construct(Operator::Equal, &[terms[2], terms[3]])
            .unwrap();
        let fab = session
            .construct(Operator::Equal, &[applications[0], applications[1]])
            .unwrap();
        let fcd = session
            .construct(Operator::Equal, &[applications[2], applications[3]])
            .unwrap();
        let both = session.construct(Operator::And, &[fab, fcd]).unwrap();
        let exclusion = session.construct(Operator::Not, &[both]).unwrap();
        for assertion in [ab, cd, exclusion] {
            session.assert(assertion, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut proofs = ProofStore::new(&checked).unwrap();
        for assertion in checked.encoding().assertions() {
            kernel.new_level();
            trail.sync_levels(&kernel).unwrap();
            kernel.assign_decision(assertion.selector).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            for event in kernel.trail().into_iter().skip(trail.events().len()) {
                assert!(trail
                    .on_assignment(&kernel, event)
                    .unwrap()
                    .conflict
                    .is_none());
            }
        }
        let mut update = trail.discover();
        let mut ids = Vec::new();
        for target in [fab, fcd] {
            let literal = checked.encoding().term_literal(target).unwrap();
            let claim = update
                .consequences
                .iter()
                .find(|claim| claim.literal == literal)
                .unwrap();
            let evidence =
                check_evidence_with_proofs(Arc::clone(&checked), &kernel, &claim.evidence, &proofs)
                    .unwrap();
            let theory = derive_consequence(evidence, claim).unwrap();
            let registered = kernel
                .register_theory_clause(&checked, theory, Some(&mut proofs))
                .unwrap();
            assert!(matches!(registered.status, TheoryClauseStatus::Unit(_)));
            ids.push(registered.id);
            let event = *kernel.trail().last().unwrap();
            update = trail.on_assignment(&kernel, event).unwrap();
            assert!(update.conflict.is_none());
        }
        assert_eq!(
            ids,
            [SatClauseId::DelayedTheory(1), SatClauseId::DelayedTheory(2)]
        );
        let Propagation::Conflict(conflict) = kernel.propagate() else {
            panic!("two theory implications must falsify the checked source exclusion");
        };
        let analyzed = analyze(&kernel, conflict, &[], Some(&proofs)).unwrap();
        let premises: HashSet<_> = analyzed.retained_premises().collect();
        assert!(ids.iter().all(|id| premises.contains(id)));
        check_certificate(&kernel, &analyzed, &[]).unwrap();
        let learned = kernel
            .learn_and_backjump(&analyzed, &[], Some(&mut proofs))
            .unwrap();
        let proof = proofs
            .retain_checked(&kernel.retain_clause(learned.id).unwrap(), &checked)
            .unwrap();
        kernel.backtrack_to(0).unwrap();
        assert_eq!(proof.check(&checked), Ok(()));
    }

    #[test]
    fn duplicate_raw_literals_normalize_only_for_watches() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let and = session.construct(Operator::And, &[a, a]).unwrap();
        let checked = make_checked(&mut session, and);
        let raw = checked.encoding().clauses().to_vec();
        let a_lit = term_lit(&checked, a);
        let out = term_lit(&checked, and);
        let duplicate = raw
            .iter()
            .find(|clause| clause.literals == [out, opposite(a_lit), opposite(a_lit)])
            .unwrap();
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(
            kernel.raw_clause(SatClauseId::Source(duplicate.id)),
            Some(duplicate)
        );
        kernel.new_level();
        kernel.assign_decision(a_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let occurrence = kernel.current_occurrence(out).unwrap();
        let evidence = kernel.reason_for(occurrence).unwrap().unwrap();
        assert_eq!(evidence.clause, SatClauseId::Source(duplicate.id));
        assert_eq!(evidence.earlier_false.len(), 1);
        assert_reason_prefix(&kernel);
        assert_eq!(checked.encoding().clauses(), raw);

        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let xor = session.construct(Operator::Xor, &[a, a]).unwrap();
        let checked = make_checked(&mut session, xor);
        let mut kernel = SatKernel::new(&checked);
        let tautologies = kernel
            .clauses
            .values()
            .filter(|state| state.origin.operational.is_none())
            .count();
        assert_eq!(tautologies, 2);
        kernel.new_level();
        kernel.assign_decision(term_lit(&checked, a)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert!(kernel
            .current_occurrence(opposite(term_lit(&checked, xor)))
            .is_some());
        assert_reason_prefix(&kernel);
    }

    #[test]
    fn selectors_and_propagation_chains() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let root = session.construct(Operator::And, &[a, b]).unwrap();
        let checked = make_checked(&mut session, root);
        let mut inactive = SatKernel::new(&checked);
        inactive.new_level();
        inactive
            .assign_decision(opposite(selector(&checked)))
            .unwrap();
        assert_eq!(inactive.propagate(), Propagation::FixedPoint);
        assert!(inactive.current_occurrence(term_lit(&checked, a)).is_none());

        let mut active = SatKernel::new(&checked);
        active.new_level();
        active.assign_decision(selector(&checked)).unwrap();
        assert_eq!(active.propagate(), Propagation::FixedPoint);
        for term in [root, a, b] {
            assert!(active
                .current_occurrence(term_lit(&checked, term))
                .is_some());
        }
        assert_reason_prefix(&active);
        assert_eq!(active.propagate(), Propagation::FixedPoint);

        let mut conflict = SatKernel::new(&checked);
        conflict.new_level();
        conflict.assign_decision(selector(&checked)).unwrap();
        conflict
            .assign_decision(opposite(term_lit(&checked, a)))
            .unwrap();
        assert!(matches!(conflict.propagate(), Propagation::Conflict(_)));
        assert!(matches!(conflict.propagate(), Propagation::Conflict(_)));
    }

    #[test]
    fn empty_unit_binary_and_long_operational_clauses() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let c = atom(&mut session, "c");
        let root = session.construct(Operator::And, &[a, b, c]).unwrap();
        let checked = make_checked(&mut session, root);
        let mut kernel = SatKernel::new(&checked);
        kernel.new_level();
        assert!(kernel.clauses.values().any(|state| {
            state
                .origin
                .operational
                .as_ref()
                .is_some_and(|view| view.len() >= 4)
        }));
        assert!(kernel.clauses.values().any(|state| {
            state
                .origin
                .operational
                .as_ref()
                .is_some_and(|view| view.len() == 2)
        }));
        for term in [a, b] {
            kernel.assign_decision(term_lit(&checked, term)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            assert!(kernel
                .current_occurrence(term_lit(&checked, root))
                .is_none());
        }
        kernel.assign_decision(term_lit(&checked, c)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert!(kernel
            .current_occurrence(term_lit(&checked, root))
            .is_some());
        assert_reason_prefix(&kernel);
        kernel.backtrack_to(0).unwrap();
        kernel.new_level();
        for term in [a, b, c] {
            kernel.assign_decision(term_lit(&checked, term)).unwrap();
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        }
        assert!(kernel
            .current_occurrence(term_lit(&checked, root))
            .is_some());

        let mut unit_session = Session::new();
        let truth = unit_session.bool_const(true).unwrap();
        let checked_unit = make_checked(&mut unit_session, truth);
        let mut unit_kernel = SatKernel::new(&checked_unit);
        let unit_id = checked_unit
            .encoding()
            .clauses()
            .iter()
            .find(|clause| clause.literals == [term_lit(&checked_unit, truth)])
            .unwrap()
            .id;
        assert_eq!(unit_kernel.propagate(), Propagation::FixedPoint);
        let occurrence = unit_kernel
            .current_occurrence(term_lit(&checked_unit, truth))
            .unwrap();
        assert_eq!(
            unit_kernel.reason_for(occurrence).unwrap().unwrap().clause,
            SatClauseId::Source(unit_id)
        );
        assert_reason_prefix(&unit_kernel);

        let empty_raw = Clause {
            id: checked.encoding().clauses()[0].id,
            literals: vec![],
        };
        kernel.insert_clause(
            SatClauseId::DelayedTheory(0),
            ClauseBody::Test(empty_raw.literals),
            #[cfg(feature = "proofs")]
            None,
        );
        assert_eq!(
            kernel.propagate(),
            Propagation::Conflict(SatClauseId::DelayedTheory(0))
        );
        assert_eq!(
            checked
                .encoding()
                .clauses()
                .iter()
                .filter(|c| c.literals.is_empty())
                .count(),
            0
        );
    }

    #[test]
    fn occurrence_identity_reason_ownership_and_backtrack() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let root = session.construct(Operator::And, &[a, b]).unwrap();
        let checked = make_checked(&mut session, root);
        let mut kernel = SatKernel::new(&checked);
        let a_lit = term_lit(&checked, a);
        let b_lit = term_lit(&checked, b);
        let root_lit = term_lit(&checked, root);
        assert_eq!(kernel.new_level(), 1);
        kernel.assign_decision(a_lit).unwrap();
        kernel.assign_decision(b_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let old = kernel.current_occurrence(root_lit).unwrap();
        let old_reason = kernel.reason_for(old).unwrap().unwrap();
        let old_reason_id = old_reason.clause;
        let old_antecedents = old_reason.earlier_false.clone();
        let old_raw = old_reason.raw_clause.cloned();
        for index in 0..512 {
            kernel.insert_clause(
                SatClauseId::Learned(index),
                ClauseBody::Test(vec![a_lit, opposite(a_lit)]),
                #[cfg(feature = "proofs")]
                None,
            );
        }
        let after_growth = kernel.reason_for(old).unwrap().unwrap();
        assert_eq!(after_growth.clause, old_reason_id);
        assert_eq!(after_growth.earlier_false, old_antecedents);
        assert_eq!(after_growth.raw_clause, old_raw.as_ref());
        let removed_clause = kernel.clauses.remove(&old_reason_id).unwrap();
        let after_removal = kernel.reason_for(old).unwrap().unwrap();
        assert_eq!(after_removal.raw_clause, old_raw.as_ref());
        assert_eq!(after_removal.clause, old_reason_id);
        kernel.clauses.insert(old_reason_id, removed_clause);
        assert_reason_prefix(&kernel);
        let removed = kernel.backtrack_to(0).unwrap();
        assert!(removed.removed.iter().any(|event| event.occurrence == old));
        assert_eq!(kernel.reason_for(old), Err(ReasonError::StaleOccurrence));
        assert_eq!(
            kernel.reason_for(OccurrenceId(0)),
            Err(ReasonError::StaleOccurrence)
        );
        assert!(kernel.current_occurrence(root_lit).is_none());

        kernel.new_level();
        kernel.assign_decision(a_lit).unwrap();
        kernel.assign_decision(b_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let new = kernel.current_occurrence(root_lit).unwrap();
        assert_ne!(new, old);
        assert_eq!(kernel.reason_for(old), Err(ReasonError::StaleOccurrence));
        assert_reason_prefix(&kernel);
        assert_eq!(kernel.backtrack_to(2), Err(BacktrackError::UnknownLevel));
        assert!(matches!(
            kernel.assign_decision(opposite(a_lit)),
            Err(AssignmentError::Contradiction(_))
        ));

        kernel.backtrack_to(0).unwrap();
        kernel.next_occurrence = Some(u64::MAX);
        assert_eq!(
            kernel.assign_decision(a_lit),
            Err(AssignmentError::NoDecisionLevel)
        );
        kernel.new_level();
        assert_eq!(kernel.assign_decision(a_lit), Ok(OccurrenceId(u64::MAX)));
        assert_eq!(
            kernel.assign_decision(b_lit),
            Err(AssignmentError::IdentityExhausted)
        );
        assert_eq!(
            kernel.current_occurrence(a_lit),
            Some(OccurrenceId(u64::MAX))
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_source_is_retained_only_for_proof_requests() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let truth = session.bool_const(true).unwrap();
        let checked = make_checked(&mut session, truth);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let occurrence = kernel
            .current_occurrence(term_lit(&checked, truth))
            .unwrap();
        let evidence = kernel.reason_for(occurrence).unwrap().unwrap();
        assert_eq!(evidence.proof_source, Some(evidence.raw_clause.unwrap().id));
        assert_eq!(kernel.proof_source(evidence.clause), evidence.proof_source);

        let mut disabled = Session::new();
        let truth = disabled.bool_const(true).unwrap();
        let checked = make_checked(&mut disabled, truth);
        let kernel = SatKernel::new(&checked);
        assert!(kernel
            .clause_order
            .iter()
            .all(|&id| kernel.proof_source(id).is_none()));
    }

    fn full_scan(raw: &[Clause], decisions: &[Literal]) -> Result<HashMap<Variable, bool>, ()> {
        let mut assigned: HashMap<Variable, bool> = decisions
            .iter()
            .map(|literal| (literal.variable, !literal.negated))
            .collect();
        loop {
            let mut changed = false;
            for clause in raw {
                let mut satisfied = false;
                let mut open = HashSet::new();
                for &literal in &clause.literals {
                    match assigned.get(&literal.variable) {
                        Some(&value) if value != literal.negated => {
                            satisfied = true;
                            break;
                        }
                        Some(_) => {}
                        None => {
                            open.insert(literal);
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if open.is_empty() {
                    return Err(());
                }
                if open.len() == 1 {
                    let literal = *open.iter().next().unwrap();
                    assigned.insert(literal.variable, !literal.negated);
                    changed = true;
                }
            }
            if !changed {
                return Ok(assigned);
            }
        }
    }

    fn perturb_watches(kernel: &mut SatKernel) {
        kernel.watches.clear();
        for (&id, state) in &mut kernel.clauses {
            let Some(literals) = &state.origin.operational else {
                continue;
            };
            if literals.len() < 2 {
                continue;
            }
            state.watched = [literals.len() - 2, literals.len() - 1];
            for (slot, &position) in state.watched.iter().enumerate() {
                kernel
                    .watches
                    .entry(literals[position])
                    .or_default()
                    .push(Watch { clause: id, slot });
            }
        }
    }

    #[test]
    fn watched_fixed_point_matches_independent_raw_scan() {
        for operator in [Operator::And, Operator::Or, Operator::Xor] {
            let mut session = Session::new();
            let a = atom(&mut session, "a");
            let b = atom(&mut session, "b");
            let root = session.construct(operator, &[a, b]).unwrap();
            let checked = make_checked(&mut session, root);
            let variables = [
                Variable::Theory(TheoryAtom::BooleanApplication(a)),
                Variable::Theory(TheoryAtom::BooleanApplication(b)),
                term_lit(&checked, root).variable,
                selector(&checked).variable,
            ];
            for state in 0..3usize.pow(variables.len() as u32) {
                let mut digits = state;
                let mut decisions = Vec::new();
                for &variable in &variables {
                    let digit = digits % 3;
                    digits /= 3;
                    if digit != 0 {
                        decisions.push(lit(variable, digit == 2));
                    }
                }
                for reverse in [false, true] {
                    let mut choices = decisions.clone();
                    if reverse {
                        choices.reverse();
                    }
                    let expected = full_scan(checked.encoding().clauses(), &choices);
                    for perturbed in [false, true] {
                        let mut kernel = SatKernel::new(&checked);
                        if perturbed {
                            perturb_watches(&mut kernel);
                        }
                        kernel.new_level();
                        for &choice in &choices {
                            kernel.assign_decision(choice).unwrap();
                        }
                        let actual = kernel.propagate();
                        match expected {
                            Err(()) => assert!(
                                matches!(actual, Propagation::Conflict(_)),
                                "{operator:?} {state} {reverse} {perturbed}: {actual:?}"
                            ),
                            Ok(ref implied) => {
                                assert_eq!(actual, Propagation::FixedPoint);
                                let assignments: HashMap<Variable, bool> = kernel
                                    .trail()
                                    .iter()
                                    .map(|event| (event.literal.variable, !event.literal.negated))
                                    .collect();
                                assert_eq!(assignments, *implied);
                                assert_reason_prefix(&kernel);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn asserting_learned_clause_has_valid_watches_and_retained_reason() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let root = session.construct(Operator::And, &[a, b]).unwrap();
        let checked = make_checked(&mut session, root);
        let a_lit = term_lit(&checked, a);
        let b_lit = term_lit(&checked, b);
        let selector = selector(&checked);
        let mut kernel = SatKernel::new(&checked);
        kernel.insert_test_clause(
            SatClauseId::Learned(0),
            vec![opposite(a_lit), opposite(b_lit), opposite(selector)],
        );
        for literal in [a_lit, b_lit, selector] {
            kernel.new_level();
            kernel.assign_decision(literal).unwrap();
        }
        let Propagation::Conflict(conflict) = kernel.propagate() else {
            panic!("test-only clause must conflict");
        };
        let analyzed = analyze(
            &kernel,
            conflict,
            &[],
            #[cfg(feature = "proofs")]
            None,
        )
        .unwrap();
        assert_eq!(analyzed.learned().len(), 3);
        assert_eq!(analyzed.backjump_level(), 2);
        assert_eq!(analyzed.uip(), Some(opposite(selector)));
        let before = kernel.trail();
        kernel.next_learned = None;
        assert_eq!(
            kernel.learn_and_backjump(
                &analyzed,
                &[],
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(LearnError::IdentityExhausted)
        );
        assert_eq!(kernel.trail(), before);
        kernel.next_learned = Some(u64::MAX);
        let event = kernel
            .learn_and_backjump(
                &analyzed,
                &[],
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        assert_eq!(event.id, SatClauseId::Learned(u64::MAX));
        assert_eq!(event.backjump_level, 2);
        assert_eq!(event.backtrack.level, 2);
        assert!(!event.backtrack.removed.is_empty());
        assert!(event.backtrack.removed.iter().all(|removed| {
            removed.level > event.backjump_level
                && kernel.occurrence_index(removed.occurrence).is_none()
        }));
        assert_eq!(kernel.next_learned, None);
        assert_eq!(kernel.level(), 2);
        assert_eq!(
            kernel.current_occurrence(opposite(selector)),
            Some(event.occurrence)
        );
        let evidence = kernel.reason_for(event.occurrence).unwrap().unwrap();
        assert_eq!(evidence.clause, event.id);
        assert_eq!(evidence.raw_clause, None);
        assert_eq!(evidence.earlier_false.len(), 2);
        let state = &kernel.clauses[&event.id];
        let literals = state.origin.operational.as_ref().unwrap();
        assert_eq!(literals[0], opposite(selector));
        assert!(kernel.is_false(literals[1]));
        assert!(kernel.is_false(literals[2]));
        for (slot, &position) in state.watched.iter().enumerate() {
            assert!(kernel.watches[&literals[position]]
                .iter()
                .any(|watch| watch.clause == event.id && watch.slot == slot));
        }
        for index in 1..128 {
            kernel.insert_test_clause(SatClauseId::Learned(index), vec![a_lit, opposite(a_lit)]);
        }
        let retained = kernel.clauses.remove(&event.id).unwrap();
        assert_eq!(
            kernel.reason_for(event.occurrence).unwrap().unwrap().clause,
            event.id
        );
        kernel.clauses.insert(event.id, retained);
        assert_reason_prefix(&kernel);
        kernel.backtrack_to(0).unwrap();
        assert_eq!(
            kernel.reason_for(event.occurrence),
            Err(ReasonError::StaleOccurrence)
        );
        kernel.new_level();
        kernel.assign_decision(a_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        kernel.new_level();
        kernel.assign_decision(b_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert!(kernel.current_occurrence(opposite(selector)).is_some());
        assert_reason_prefix(&kernel);
        let stale_trail = kernel.trail();
        assert!(matches!(
            kernel.learn_and_backjump(
                &analyzed,
                &[],
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(LearnError::InvalidCertificate(_))
        ));
        assert_eq!(kernel.trail(), stale_trail);
    }

    #[test]
    fn reduction_locks_live_reason_and_removes_unlocked_operational_indexes() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let checked = make_checked(&mut session, p);
        let p_lit = term_lit(&checked, p);
        let q_lit = lit(Variable::Theory(TheoryAtom::BooleanApplication(q)), false);
        let guard = selector(&checked);
        let locked = SatClauseId::Learned(10);
        let eligible = SatClauseId::Learned(11);
        let source = SatClauseId::Source(checked.encoding().clauses()[0].id);
        let mut kernel = SatKernel::new(&checked);
        kernel.insert_test_clause(locked, vec![p_lit, q_lit]);
        kernel.insert_test_clause(eligible, vec![q_lit, guard]);
        let retained = kernel.retain_clause(eligible).unwrap();
        let before = kernel.active_clause_count();
        kernel.new_level();
        kernel.assign_decision(opposite(p_lit)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let occurrence = kernel.current_occurrence(q_lit).unwrap();
        assert_eq!(
            kernel.reason_for(occurrence).unwrap().unwrap().clause,
            locked
        );
        assert_eq!(
            kernel.reduce_learned(&[locked, eligible, source]),
            vec![eligible]
        );
        assert_eq!(kernel.active_clause_count(), before - 1);
        assert!(kernel.retain_clause(eligible).is_none());
        assert_eq!(retained.id(), eligible);
        assert!(!kernel.clause_order.contains(&eligible));
        assert!(kernel
            .watches
            .values()
            .flatten()
            .all(|watch| watch.clause != eligible));
        assert!(kernel.retain_clause(source).is_some());
        assert_eq!(
            kernel.reason_for(occurrence).unwrap().unwrap().clause,
            locked
        );
        kernel.backtrack_to(0).unwrap();
        assert_eq!(kernel.reduce_learned(&[locked, eligible]), vec![locked]);
        assert!(kernel.retain_clause(locked).is_none());
        assert_eq!(
            kernel.reason_for(occurrence),
            Err(ReasonError::StaleOccurrence)
        );
        kernel.new_level();
        kernel.assign_decision(opposite(p_lit)).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert!(kernel.current_occurrence(q_lit).is_none());
    }

    #[test]
    fn reduction_cleans_units_empties_and_defers_pending_watch_cursor() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let checked = make_checked(&mut session, p);
        let p_lit = term_lit(&checked, p);
        let q_lit = lit(Variable::Theory(TheoryAtom::BooleanApplication(q)), false);
        let mut kernel = SatKernel::new(&checked);
        let unit = SatClauseId::Learned(20);
        let empty = SatClauseId::Learned(21);
        kernel.insert_test_clause(unit, vec![p_lit]);
        kernel.insert_test_clause(empty, Vec::new());
        assert_eq!(kernel.propagate_one(), PropagationStep::Conflict(empty));
        assert_eq!(kernel.reduce_learned(&[empty]), vec![empty]);
        kernel.new_level();
        kernel.assign_decision(p_lit).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        assert_eq!(kernel.unit_head, 1);
        assert_eq!(kernel.reduce_learned(&[unit]), vec![unit]);
        assert_eq!(kernel.unit_head, 0);
        assert!(kernel.units.is_empty());
        assert!(kernel.empties.is_empty());
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);

        let watched = SatClauseId::Learned(22);
        let deferred = SatClauseId::Learned(23);
        kernel.insert_test_clause(watched, vec![opposite(p_lit), q_lit]);
        kernel.insert_test_clause(deferred, vec![q_lit, selector(&checked)]);
        kernel.backtrack_to(0).unwrap();
        kernel.new_level();
        kernel.assign_decision(p_lit).unwrap();
        assert!(matches!(
            kernel.propagate_one(),
            PropagationStep::Assigned(_)
        ));
        assert!(kernel.pending_watches.is_some());
        assert!(kernel.reduce_learned(&[deferred]).is_empty());
        assert!(kernel.retain_clause(deferred).is_some());
        kernel.backtrack_to(0).unwrap();
        assert_eq!(kernel.reduce_learned(&[deferred]), vec![deferred]);
        assert!(kernel
            .watches
            .values()
            .flatten()
            .all(|watch| watch.clause != deferred));
    }

    #[test]
    fn controlled_reduction_stops_during_compaction_and_discards_kernel() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let checked = make_checked(&mut session, p);
        let p_lit = term_lit(&checked, p);
        let q_lit = lit(Variable::Theory(TheoryAtom::BooleanApplication(q)), false);
        let target = SatClauseId::Learned(1);
        let mut kernel = SatKernel::new(&checked);
        for number in 1..=32 {
            kernel.insert_test_clause(SatClauseId::Learned(number), vec![p_lit, q_lit]);
        }
        let (control, calls) = tick_control(Some(6));
        assert_eq!(
            kernel.reduce_learned_controlled(&[target], &control),
            Err(StopReason::TimedOut)
        );
        assert!(calls.get() >= 6);
        assert_eq!(kernel.discard_only, Some(StopReason::TimedOut));
        assert_eq!(
            kernel.reduce_learned_controlled(&[target], &control),
            Err(StopReason::TimedOut)
        );
        let mut fresh = SatKernel::new(&checked);
        fresh.insert_test_clause(target, vec![p_lit, q_lit]);
        assert_eq!(fresh.reduce_learned(&[target]), vec![target]);
        assert!(fresh.retain_clause(target).is_none());
    }

    #[test]
    fn retained_theory_clause_transports_after_old_kernel_disposal() {
        let (mut session, old, cause, conclusion, _) =
            theory_fixture_with_session(ProofMode::Disabled, true, false);
        let work = registered_theory_work(&old, cause, conclusion, ProofMode::Disabled);
        let retained = work.clause;
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(next.clone()).unwrap(), &next).unwrap());
        let control = CheckControl::new(&CheckLimits::default());
        let transported = transport_checked_theory_controlled(
            retained.clone(),
            #[cfg(feature = "proofs")]
            None,
            Arc::clone(&checked),
            &next,
            &control,
        )
        .unwrap();
        assert!(transported.clause().same_origin(&retained));
        assert!(transported.same_receiving_capture(&checked));
        assert!(!transported.same_receiving_capture(&old));
        assert!(retained
            .checked_theory()
            .unwrap()
            .prefix()
            .same_capture(&old));
        assert!(!retained
            .checked_theory()
            .unwrap()
            .prefix()
            .same_capture(&checked));
        let (counting, calls) = tick_control(None);
        transport_checked_theory_controlled(
            retained.clone(),
            #[cfg(feature = "proofs")]
            None,
            Arc::clone(&checked),
            &next,
            &counting,
        )
        .unwrap();
        let stop_at = calls.get() - 2;
        let (stopping, observed) = tick_control(Some(stop_at));
        assert!(matches!(
            transport_checked_theory_controlled(
                retained.clone(),
                #[cfg(feature = "proofs")]
                None,
                Arc::clone(&checked),
                &next,
                &stopping,
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert!(observed.get() >= stop_at);
        let equal_looking = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            transport_checked_theory_controlled(
                retained,
                #[cfg(feature = "proofs")]
                None,
                checked,
                &equal_looking,
                &control,
            ),
            Err(ProducerFailure::Invalid(TheoryTransportError::WrongCapture))
        ));
    }

    #[test]
    fn rebound_theory_clause_assigns_with_receiving_antecedent() {
        let mode = if cfg!(feature = "proofs") {
            ProofMode::Enabled
        } else {
            ProofMode::Disabled
        };
        let (mut session, old, cause, conclusion, _) =
            theory_fixture_with_session(mode, true, false);
        let mut kernel = SatKernel::new(&old);
        #[cfg(feature = "proofs")]
        let mut proofs = ProofStore::new(&old);
        let theorem = theory_consequence(
            &old,
            &mut kernel,
            cause,
            conclusion,
            #[cfg(feature = "proofs")]
            proofs.as_ref(),
        );
        let registered = kernel
            .register_theory_clause(
                &old,
                theorem,
                #[cfg(feature = "proofs")]
                proofs.as_mut(),
            )
            .unwrap();
        let clause = kernel.retain_clause(registered.id).unwrap();
        #[cfg(feature = "proofs")]
        let proof = proofs
            .as_ref()
            .map(|store| store.retain_checked(&clause, &old).unwrap());
        let old_occurrences: HashSet<_> = kernel
            .trail()
            .iter()
            .map(|event| event.occurrence)
            .collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let next = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        #[cfg(feature = "proofs")]
        assert!(proof.as_ref().unwrap().check(&next).is_err());
        let control = CheckControl::new(&CheckLimits::default());
        let token = Arc::new(
            transport_checked_theory_controlled(
                clause,
                #[cfg(feature = "proofs")]
                proof,
                Arc::clone(&next),
                &snapshot,
                &control,
            )
            .unwrap(),
        );
        kernel
            .rebind_capture_with_theory(&old, &next, &[Arc::clone(&token)])
            .unwrap();
        #[cfg(feature = "proofs")]
        proofs
            .as_mut()
            .unwrap()
            .admit_rebind(Arc::new(ProofAdmission::new(
                Arc::clone(&next),
                vec![Arc::new(token.retain_controlled(None).unwrap())],
            )));
        drop(old);
        kernel.new_level();
        let cause_occurrence = kernel.assign_decision(cause).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let consequence = kernel.current_occurrence(conclusion).unwrap();
        assert!(!old_occurrences.contains(&consequence));
        let reason = kernel.reason_for(consequence).unwrap().unwrap();
        assert_eq!(reason.clause, registered.id);
        assert_eq!(reason.earlier_false, vec![cause_occurrence]);
        let imported = kernel.retain_clause(registered.id).unwrap();
        assert!(imported.transported_to(&next));
        let forged = RetainedClause(Arc::new(ClauseOrigin {
            id: imported.id(),
            body: ClauseBody::Theory(Arc::clone(imported.checked_theory().unwrap())),
            operational: Some(vec![conclusion]),
            #[cfg(feature = "proofs")]
            proof_source: imported.proof_source(),
            transport: imported.0.transport.clone(),
        }));
        assert!(!forged.transported_to(&next));
        assert!(crate::conflict::authenticate_premise(&next, &forged).is_err());
        let same_body_forgery = RetainedClause(Arc::new(ClauseOrigin {
            id: imported.id(),
            body: ClauseBody::Theory(Arc::clone(imported.checked_theory().unwrap())),
            operational: imported.0.operational.clone(),
            #[cfg(feature = "proofs")]
            proof_source: imported.proof_source(),
            transport: imported.0.transport.clone(),
        }));
        assert!(!same_body_forgery.transported_to(&next));
        assert!(crate::conflict::authenticate_premise(&next, &same_body_forgery).is_err());
        #[cfg(feature = "proofs")]
        proofs
            .as_ref()
            .unwrap()
            .retain_checked(&imported, &next)
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn retained_theory_transport_keeps_checked_old_proof_ancestry() {
        let (mut session, old, cause, conclusion, _) =
            theory_fixture_with_session(ProofMode::Enabled, true, false);
        let work = registered_theory_work(&old, cause, conclusion, ProofMode::Enabled);
        let retained = work.clause;
        let proof = work.proof.unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(next.clone()).unwrap(), &next).unwrap());
        assert_eq!(proof.check(&checked), Err(ConflictError::InvalidProof));
        let control = CheckControl::new(&CheckLimits::default());
        let transported = transport_checked_theory_controlled(
            retained.clone(),
            Some(proof.clone()),
            Arc::clone(&checked),
            &next,
            &control,
        )
        .unwrap();
        assert_eq!(transported.proof().unwrap().id(), retained.id());
        assert!(transported.proof().unwrap().check(&old).is_ok());
        assert_eq!(proof.check(&checked), Err(ConflictError::InvalidProof));
        let source_kernel = SatKernel::new(&old);
        let source_clause = source_kernel
            .retain_clause(SatClauseId::Source(old.encoding().clauses()[0].id))
            .unwrap();
        let source_proof = ProofStore::new(&old)
            .unwrap()
            .retain_checked(&source_clause, &old)
            .unwrap();
        assert!(matches!(
            transport_checked_theory_controlled(
                retained.clone(),
                Some(source_proof),
                Arc::new(check(Encoding::from_snapshot(next.clone()).unwrap(), &next).unwrap()),
                &next,
                &control,
            ),
            Err(ProducerFailure::Invalid(TheoryTransportError::InvalidProof))
        ));
        let later = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let later_checked =
            Arc::new(check(Encoding::from_snapshot(later.clone()).unwrap(), &later).unwrap());
        assert!(matches!(
            transport_checked_theory_controlled(retained, None, later_checked, &later, &control,),
            Err(ProducerFailure::Invalid(TheoryTransportError::InvalidProof))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn retained_theory_transport_checks_source_ancestry_after_disposal() {
        let (mut session, old, cause, conclusion, _) =
            theory_fixture_with_session(ProofMode::Enabled, true, true);
        let mut kernel = SatKernel::new(&old);
        let mut proofs = ProofStore::new(&old).unwrap();
        let mut trail = TheoryTrail::new(Arc::clone(&old), &kernel).unwrap();
        kernel.new_level();
        trail.sync_levels(&kernel).unwrap();
        let selector = old.encoding().assertions()[0].selector;
        kernel.assign_decision(selector).unwrap();
        let decision = *kernel.trail().last().unwrap();
        trail.on_assignment(&kernel, decision).unwrap();
        let claim = loop {
            let PropagationStep::Assigned(event) = kernel.propagate_one() else {
                panic!("expected source propagation of equality");
            };
            let update = trail.on_assignment(&kernel, event).unwrap();
            if event.literal == cause {
                break update
                    .consequences
                    .into_iter()
                    .find(|claim| claim.literal == conclusion)
                    .unwrap();
            }
        };
        let evidence =
            check_evidence_with_proofs(Arc::clone(&old), &kernel, &claim.evidence, &proofs)
                .unwrap();
        let theory = derive_consequence(evidence, &claim).unwrap();
        let registration = kernel
            .register_theory_clause(&old, theory, Some(&mut proofs))
            .unwrap();
        let retained = kernel.retain_clause(registration.id).unwrap();
        let proof = proofs.retain_checked(&retained, &old).unwrap();
        assert!(!proof.source_ancestors().is_empty());
        drop(trail);
        drop(proofs);
        drop(kernel);
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(next.clone()).unwrap(), &next).unwrap());
        let control = CheckControl::new(&CheckLimits::default());
        let token = transport_checked_theory_controlled(
            retained.clone(),
            Some(proof),
            checked,
            &next,
            &control,
        )
        .unwrap();
        assert!(token.clause().same_origin(&retained));
    }

    #[test]
    fn retained_theory_transport_rejects_changed_source_scope_and_stop() {
        let (mut session, old, cause, conclusion, p) =
            theory_fixture_with_session(ProofMode::Disabled, false, false);
        let work = registered_theory_work(&old, cause, conclusion, ProofMode::Disabled);
        let retained = work.clause;
        let nonweaker = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let nonweaker_checked = Arc::new(
            check(
                Encoding::from_snapshot(nonweaker.clone()).unwrap(),
                &nonweaker,
            )
            .unwrap(),
        );
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            transport_checked_theory_controlled(
                retained.clone(),
                #[cfg(feature = "proofs")]
                None,
                nonweaker_checked,
                &nonweaker,
                &control,
            ),
            Err(ProducerFailure::Invalid(
                TheoryTransportError::ChangedEnvironment
            ))
        ));
        let mut foreign = Session::new();
        let foreign_root = atom(&mut foreign, "foreign");
        foreign.assert(foreign_root, None).unwrap();
        let foreign_snapshot = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
        let foreign_checked = Arc::new(
            check(
                Encoding::from_snapshot(foreign_snapshot.clone()).unwrap(),
                &foreign_snapshot,
            )
            .unwrap(),
        );
        assert!(matches!(
            transport_checked_theory_controlled(
                retained.clone(),
                #[cfg(feature = "proofs")]
                None,
                foreign_checked,
                &foreign_snapshot,
                &control,
            ),
            Err(ProducerFailure::Invalid(
                TheoryTransportError::ChangedEnvironment
            ))
        ));
        let extra = old.encoding().snapshot().assertions()[0].term;
        session.assert(extra, None).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let changed_checked =
            Arc::new(check(Encoding::from_snapshot(changed.clone()).unwrap(), &changed).unwrap());
        assert!(matches!(
            transport_checked_theory_controlled(
                retained.clone(),
                #[cfg(feature = "proofs")]
                None,
                changed_checked,
                &changed,
                &control,
            ),
            Err(ProducerFailure::Invalid(
                TheoryTransportError::ChangedEnvironment
            ))
        ));
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        });
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(next.clone()).unwrap(), &next).unwrap());
        assert!(matches!(
            transport_checked_theory_controlled(
                retained,
                #[cfg(feature = "proofs")]
                None,
                checked,
                &next,
                &stopped,
            ),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
    }
}
