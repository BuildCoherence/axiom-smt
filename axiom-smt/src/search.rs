use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use crate::check_control::{
    CheckControl, ProducerFailure, ResourceKind, ResourceLimits, StopReason,
};
use crate::conflict::{
    analyze, analyze_controlled, authenticate_premise_controlled, certify_final_assumption,
    certify_final_assumption_controlled, check_certificate, check_certificate_controlled,
    check_transported_literal, transport_checked_theory_controlled, AnalyzedConflict,
    CheckedTheoryTransport, ConflictError, FinalAssumptionConflict, TheoryTransportError,
};
#[cfg(feature = "proofs")]
use crate::conflict::{ProofAdmission, ProofStore};
use crate::congruence::CongruenceError;
use crate::encoding::{Literal, Variable};
use crate::encoding_check::CheckedEncoding;
use crate::model_candidate::SmtCandidate;
use crate::proof_root::OwnedTerminal;
use crate::query::{Assumption, CheckLimits};
use crate::sat::{
    same_source, AssignmentError, AssignmentEvent, BacktrackError, BacktrackEvent,
    CaptureRebindError, KernelError, LearnError, LearnedEvent, Propagation, PropagationStep,
    SatClauseId, SatKernel,
};
use crate::sat::{TheoryClauseStatus, TheoryRegisterError};
use crate::session::{AssertionId, Session, SessionError};
use crate::theory_clause::CheckedTheoryClause;
use crate::theory_producer::{produce, produce_controlled, ProducerError};
use crate::theory_trail::{EqualityUpdate, TheoryTrail, TrailError};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SearchLimits {
    pub steps: usize,
    pub conflicts: usize,
}

fn poll(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

fn map_invalid<E, F>(failure: ProducerFailure<E>, f: impl FnOnce(E) -> F) -> ProducerFailure<F> {
    match failure {
        ProducerFailure::Invalid(error) => ProducerFailure::Invalid(f(error)),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

fn theory_failure<E>(
    failure: ProducerFailure<E>,
    f: impl FnOnce(E) -> TheorySearchError,
) -> TheorySearchError {
    match failure {
        ProducerFailure::Invalid(error) => f(error),
        ProducerFailure::Stopped(reason) => TheorySearchError::Stopped(reason),
    }
}

fn theory_outcome_or_failure(
    error: TheorySearchError,
    control: Option<&CheckControl>,
) -> Result<SearchOutcome, ProducerFailure<TheorySearchError>> {
    if let Some(reason) = error.incomplete() {
        if let Some(control) = control {
            return Err(ProducerFailure::Stopped(
                control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
            ));
        }
        return Ok(SearchOutcome::Incomplete(reason));
    }
    Err(match error {
        TheorySearchError::Stopped(reason) => ProducerFailure::Stopped(reason),
        error => ProducerFailure::Invalid(error),
    })
}

const INITIAL_RESTART_CONFLICTS: usize = 100;
const ACTIVITY_DECAY: f64 = 0.95;
const ACTIVITY_RESCALE: f64 = 1e-100;
const ACTIVITY_MAX: f64 = 1e100;

#[derive(Clone)]
struct DecisionOrder {
    literals: Vec<Literal>,
    index: HashMap<Variable, usize>,
    activity: Vec<f64>,
    phase: Vec<Option<bool>>,
    heap: Vec<usize>,
    position: Vec<Option<usize>>,
    increment: f64,
}

impl DecisionOrder {
    fn new(literals: Vec<Literal>) -> Self {
        Self::new_inner(literals, None).expect("uncontrolled order cannot stop")
    }

    fn new_inner(
        literals: Vec<Literal>,
        control: Option<&CheckControl>,
    ) -> Result<Self, StopReason> {
        let len = literals.len();
        let mut index = HashMap::with_capacity(len);
        for (rank, literal) in literals.iter().enumerate() {
            poll(control)?;
            index.insert(literal.variable, rank);
        }
        let mut heap = Vec::with_capacity(len);
        let mut position = Vec::with_capacity(len);
        let mut activity = Vec::with_capacity(len);
        let mut phase = Vec::with_capacity(len);
        for rank in 0..len {
            poll(control)?;
            heap.push(rank);
            position.push(Some(rank));
            activity.push(0.0);
            phase.push(None);
        }
        Ok(Self {
            literals,
            index,
            activity,
            phase,
            heap,
            position,
            increment: 1.0,
        })
    }

    fn higher(&self, left: usize, right: usize) -> bool {
        self.activity[left] > self.activity[right]
            || (self.activity[left] == self.activity[right] && left < right)
    }

    fn swap(&mut self, left: usize, right: usize) {
        self.heap.swap(left, right);
        self.position[self.heap[left]] = Some(left);
        self.position[self.heap[right]] = Some(right);
    }

    fn rise(&mut self, mut position: usize) {
        while position > 0 {
            let parent = (position - 1) / 2;
            if !self.higher(self.heap[position], self.heap[parent]) {
                break;
            }
            self.swap(position, parent);
            position = parent;
        }
    }

    fn fall(&mut self, mut position: usize) {
        loop {
            let left = position * 2 + 1;
            if left >= self.heap.len() {
                break;
            }
            let right = left + 1;
            let best = if right < self.heap.len() && self.higher(self.heap[right], self.heap[left])
            {
                right
            } else {
                left
            };
            if !self.higher(self.heap[best], self.heap[position]) {
                break;
            }
            self.swap(position, best);
            position = best;
        }
    }

    fn rescale(&mut self, control: Option<&CheckControl>) -> Result<(), StopReason> {
        for score in &mut self.activity {
            poll(control)?;
            *score *= ACTIVITY_RESCALE;
        }
        self.increment *= ACTIVITY_RESCALE;
        for position in (0..self.heap.len() / 2).rev() {
            poll(control)?;
            self.fall(position);
        }
        Ok(())
    }

    fn remove(&mut self, rank: usize) {
        let Some(position) = self.position[rank].take() else {
            return;
        };
        let last = self.heap.pop().expect("live heap position");
        if position < self.heap.len() {
            self.heap[position] = last;
            self.position[last] = Some(position);
            self.rise(position);
            if let Some(position) = self.position[last] {
                self.fall(position);
            }
        }
    }

    fn insert(&mut self, rank: usize) {
        if self.position[rank].is_some() {
            return;
        }
        let position = self.heap.len();
        self.heap.push(rank);
        self.position[rank] = Some(position);
        self.rise(position);
    }

    fn assigned(&mut self, literal: Literal) {
        if let Some(&rank) = self.index.get(&literal.variable) {
            self.remove(rank);
        }
    }

    fn unassigned(&mut self, literal: Literal) {
        if let Some(&rank) = self.index.get(&literal.variable) {
            self.phase[rank] = Some(literal.negated);
            self.insert(rank);
        }
    }

    fn bump(&mut self, literal: Literal) {
        self.bump_inner(literal, None)
            .expect("uncontrolled activity cannot stop");
    }

    fn bump_inner(
        &mut self,
        literal: Literal,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let Some(&rank) = self.index.get(&literal.variable) else {
            return Ok(());
        };
        self.activity[rank] += self.increment;
        if self.activity[rank] > ACTIVITY_MAX {
            self.rescale(control)?;
        }
        if let Some(position) = self.position[rank] {
            self.rise(position);
        }
        Ok(())
    }

    fn decay(&mut self) {
        self.decay_inner(None)
            .expect("uncontrolled activity cannot stop");
    }

    fn decay_inner(&mut self, control: Option<&CheckControl>) -> Result<(), StopReason> {
        self.increment /= ACTIVITY_DECAY;
        if self.increment > ACTIVITY_MAX {
            self.rescale(control)?;
        }
        Ok(())
    }

    fn next(&self) -> Option<Literal> {
        let &rank = self.heap.first()?;
        let mut literal = self.literals[rank];
        if let Some(phase) = self.phase[rank] {
            literal.negated = phase;
        }
        Some(literal)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IncompleteReason {
    BoundExhausted,
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AssumptionOrigin {
    Assertion(AssertionId),
    Temporary {
        ordinal: usize,
        original: Assumption,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AssumptionPosition {
    pub origin: AssumptionOrigin,
    pub literal: Literal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AppliedAssumption {
    pub position: AssumptionPosition,
    pub occurrence: crate::sat::OccurrenceId,
    pub decision_level: usize,
    pub was_decision: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct BlockedAssumption {
    pub position: AssumptionPosition,
    pub ordinal: usize,
    pub opposite: crate::sat::AssignmentEvent,
    pub applied: Vec<AppliedAssumption>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SearchError {
    ControlAlreadyConfigured,
    InvalidOrder,
    InvalidCandidate,
    Conflict(ConflictError),
    Learn(LearnError),
    Decision(AssignmentError),
    Kernel(KernelError),
    Backtrack(BacktrackError),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Observation {
    Continue,
    Pause,
}

pub(crate) trait SearchObserver {
    type Error;
    const OBSERVED: bool = true;

    fn on_level(&mut self, kernel: &SatKernel, level: usize) -> Result<(), Self::Error>;
    fn on_assignment(
        &mut self,
        kernel: &SatKernel,
        event: AssignmentEvent,
    ) -> Result<Observation, Self::Error>;
    fn on_backtrack(
        &mut self,
        kernel: &SatKernel,
        event: &BacktrackEvent,
    ) -> Result<Observation, Self::Error>;
    fn on_learned(
        &mut self,
        kernel: &SatKernel,
        event: &LearnedEvent,
    ) -> Result<Observation, Self::Error>;

    fn drain(
        &mut self,
        _: &mut SatKernel,
        #[cfg(feature = "proofs")] _: Option<&mut ProofStore>,
    ) -> Result<TheoryDrive, Self::Error> {
        Ok(TheoryDrive::FixedPoint)
    }

    fn checked_theory_ids(&self) -> Result<Vec<SatClauseId>, Self::Error> {
        Ok(Vec::new())
    }

    fn has_pending_work(&self) -> bool {
        false
    }

    fn on_candidate(&mut self, _: &Candidate, _: &SatKernel) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheoryDrive {
    FixedPoint,
    Progress,
    Conflict(SatClauseId),
    IdentityExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheorySearchError {
    Stopped(StopReason),
    Search(SearchError),
    Trail(TrailError),
    Producer(ProducerError),
    Register(TheoryRegisterError),
    InvalidState,
    UnexplainedFinalMismatch,
}

impl TheorySearchError {
    fn incomplete(self) -> Option<IncompleteReason> {
        matches!(
            self,
            Self::Trail(TrailError::Congruence(CongruenceError::IdentityExhausted))
        )
        .then_some(IncompleteReason::IdentityExhausted)
    }
}

enum PendingTheory {
    Update(EqualityUpdate),
    Clause(CheckedTheoryClause),
}

pub(crate) struct TheoryConsumer<'c, F> {
    control: Option<&'c CheckControl>,
    checked: Arc<CheckedEncoding>,
    trail: TheoryTrail,
    pending: VecDeque<PendingTheory>,
    clauses: HashMap<Vec<Literal>, SatClauseId>,
    rank: HashMap<Variable, usize>,
    final_check: F,
    refinement_pending: bool,
    refinement_progressed: bool,
}

impl<'c, F> TheoryConsumer<'c, F>
where
    F: FnMut(
        &Candidate,
        &TheoryTrail,
        &SatKernel,
    ) -> Result<Option<EqualityUpdate>, TheorySearchError>,
{
    fn new(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        rank: HashMap<Variable, usize>,
        final_check: F,
    ) -> Result<Self, TheorySearchError> {
        Self::new_inner(checked, kernel, rank, final_check, None, false)
    }

    fn new_inner(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        rank: HashMap<Variable, usize>,
        final_check: F,
        control: Option<&'c CheckControl>,
        rebound_root: bool,
    ) -> Result<Self, TheorySearchError> {
        let (trail, update) = if rebound_root {
            TheoryTrail::from_rebound_root(Arc::clone(&checked), kernel, control)
                .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?
        } else {
            let trail = match control {
                Some(control) => TheoryTrail::new_controlled(Arc::clone(&checked), kernel, control)
                    .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
                None => TheoryTrail::new(Arc::clone(&checked), kernel)
                    .map_err(TheorySearchError::Trail)?,
            };
            let update = match control {
                Some(control) => trail
                    .discover_controlled(control)
                    .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
                None => trail.discover(),
            };
            (trail, update)
        };
        let pending = VecDeque::from([PendingTheory::Update(update)]);
        let mut clauses = HashMap::new();
        for retained in kernel.retained_theory_clauses() {
            poll(control).map_err(TheorySearchError::Stopped)?;
            let mut body = Vec::with_capacity(retained.literals().len());
            for &literal in retained.literals() {
                poll(control).map_err(TheorySearchError::Stopped)?;
                if !rank.contains_key(&literal.variable) {
                    return Err(TheorySearchError::InvalidState);
                }
                body.push(literal);
            }
            body.sort_unstable_by_key(|literal| (rank[&literal.variable], literal.negated));
            clauses.insert(body, retained.id());
        }
        Ok(Self {
            control,
            checked,
            trail,
            pending,
            clauses,
            rank,
            final_check,
            refinement_pending: false,
            refinement_progressed: false,
        })
    }

    pub(crate) fn trail(&self) -> &TheoryTrail {
        &self.trail
    }

    fn push_update(&mut self, update: EqualityUpdate) {
        self.pending.push_front(PendingTheory::Update(update));
    }

    fn process_status(
        &mut self,
        kernel: &SatKernel,
        id: SatClauseId,
        status: TheoryClauseStatus,
    ) -> Result<Option<TheoryDrive>, TheorySearchError> {
        match status {
            TheoryClauseStatus::Satisfied | TheoryClauseStatus::Open => Ok(None),
            TheoryClauseStatus::Conflict => {
                self.pending.clear();
                Ok(Some(TheoryDrive::Conflict(id)))
            }
            TheoryClauseStatus::Unit(occurrence) => {
                let index = kernel
                    .occurrence_index(occurrence)
                    .ok_or(TheorySearchError::InvalidState)?;
                let event = kernel
                    .trail_event_at(index)
                    .ok_or(TheorySearchError::InvalidState)?;
                self.on_assignment(kernel, event)?;
                if matches!(self.pending.front(), Some(PendingTheory::Update(update)) if update.conflict.is_some())
                {
                    Ok(None)
                } else {
                    Ok(Some(TheoryDrive::Progress))
                }
            }
        }
    }
}

impl<F> SearchObserver for TheoryConsumer<'_, F>
where
    F: FnMut(
        &Candidate,
        &TheoryTrail,
        &SatKernel,
    ) -> Result<Option<EqualityUpdate>, TheorySearchError>,
{
    type Error = TheorySearchError;

    fn on_level(&mut self, kernel: &SatKernel, _: usize) -> Result<(), Self::Error> {
        match self.control {
            Some(control) => self
                .trail
                .sync_levels_controlled(kernel, control)
                .map_err(|failure| theory_failure(failure, TheorySearchError::Trail)),
            None => self
                .trail
                .sync_levels(kernel)
                .map_err(TheorySearchError::Trail),
        }
    }

    fn on_assignment(
        &mut self,
        kernel: &SatKernel,
        event: AssignmentEvent,
    ) -> Result<Observation, Self::Error> {
        let update = match self.control {
            Some(control) => self
                .trail
                .on_assignment_controlled(kernel, event, control)
                .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
            None => self
                .trail
                .on_assignment(kernel, event)
                .map_err(TheorySearchError::Trail)?,
        };
        self.push_update(update);
        Ok(Observation::Continue)
    }

    fn on_backtrack(
        &mut self,
        kernel: &SatKernel,
        event: &BacktrackEvent,
    ) -> Result<Observation, Self::Error> {
        self.pending.clear();
        self.refinement_pending = false;
        self.refinement_progressed = false;
        let update = match self.control {
            Some(control) => self
                .trail
                .on_backtrack_controlled(kernel, event, control)
                .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
            None => self
                .trail
                .on_backtrack(kernel, event)
                .map_err(TheorySearchError::Trail)?,
        };
        self.push_update(update);
        Ok(Observation::Continue)
    }

    fn on_learned(
        &mut self,
        kernel: &SatKernel,
        event: &LearnedEvent,
    ) -> Result<Observation, Self::Error> {
        self.pending.clear();
        self.refinement_pending = false;
        self.refinement_progressed = false;
        let (survivor, uip) = match self.control {
            Some(control) => self
                .trail
                .on_learned_controlled(kernel, event, control)
                .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
            None => self
                .trail
                .on_learned(kernel, event)
                .map_err(TheorySearchError::Trail)?,
        };
        self.push_update(survivor);
        self.push_update(uip);
        Ok(Observation::Continue)
    }

    fn drain(
        &mut self,
        kernel: &mut SatKernel,
        #[cfg(feature = "proofs")] mut proofs: Option<&mut ProofStore>,
    ) -> Result<TheoryDrive, Self::Error> {
        while let Some(work) = self.pending.pop_front() {
            poll(self.control).map_err(TheorySearchError::Stopped)?;
            match work {
                PendingTheory::Update(update) => {
                    let checked = match self.control {
                        Some(control) => produce_controlled(
                            Arc::clone(&self.checked),
                            kernel,
                            &update,
                            #[cfg(feature = "proofs")]
                            proofs.as_deref(),
                            control,
                        )
                        .map_err(|failure| theory_failure(failure, TheorySearchError::Producer))?,
                        None => produce(
                            Arc::clone(&self.checked),
                            kernel,
                            &update,
                            #[cfg(feature = "proofs")]
                            proofs.as_deref(),
                        )
                        .map_err(TheorySearchError::Producer)?,
                    };
                    let (conflict, consequences) = checked.into_parts();
                    let has_consequences = !consequences.is_empty();
                    for clause in consequences.into_iter().rev() {
                        poll(self.control).map_err(TheorySearchError::Stopped)?;
                        self.pending.push_front(PendingTheory::Clause(clause));
                    }
                    if let Some(clause) = conflict {
                        self.pending.push_front(PendingTheory::Clause(clause));
                    } else if self.pending.is_empty() {
                        continue;
                    } else if !has_consequences {
                        return Ok(TheoryDrive::Progress);
                    }
                }
                PendingTheory::Clause(clause) => {
                    let mut body = Vec::with_capacity(clause.body().len());
                    for &literal in clause.body() {
                        poll(self.control).map_err(TheorySearchError::Stopped)?;
                        if !self.rank.contains_key(&literal.variable) {
                            return Err(TheorySearchError::InvalidState);
                        }
                        body.push(literal);
                    }
                    body.sort_unstable_by_key(|literal| {
                        (self.rank[&literal.variable], literal.negated)
                    });
                    let (id, status) = if let Some(&id) = self.clauses.get(&body) {
                        let status = match match self.control {
                            Some(control) => kernel
                                .activate_theory_clause_controlled(id, control)
                                .map_err(|failure| {
                                    theory_failure(failure, TheorySearchError::Register)
                                }),
                            None => kernel
                                .activate_theory_clause(id)
                                .map_err(TheorySearchError::Register),
                        } {
                            Ok(status) => status,
                            Err(TheorySearchError::Register(
                                TheoryRegisterError::IdentityExhausted,
                            )) => return Ok(TheoryDrive::IdentityExhausted),
                            Err(error) => return Err(error),
                        };
                        (id, status)
                    } else {
                        let registration = match match self.control {
                            Some(control) => kernel
                                .register_theory_clause_controlled(
                                    &self.checked,
                                    clause,
                                    #[cfg(feature = "proofs")]
                                    proofs.as_deref_mut(),
                                    control,
                                )
                                .map_err(|failure| {
                                    theory_failure(failure, TheorySearchError::Register)
                                }),
                            None => kernel
                                .register_theory_clause(
                                    &self.checked,
                                    clause,
                                    #[cfg(feature = "proofs")]
                                    proofs.as_deref_mut(),
                                )
                                .map_err(TheorySearchError::Register),
                        } {
                            Ok(registration) => registration,
                            Err(TheorySearchError::Register(
                                TheoryRegisterError::IdentityExhausted,
                            )) => return Ok(TheoryDrive::IdentityExhausted),
                            Err(error) => return Err(error),
                        };
                        self.clauses.insert(body, registration.id);
                        self.refinement_progressed = true;
                        (registration.id, registration.status)
                    };
                    if matches!(
                        status,
                        TheoryClauseStatus::Unit(_) | TheoryClauseStatus::Conflict
                    ) {
                        self.refinement_progressed = true;
                    }
                    if let Some(outcome) = self.process_status(kernel, id, status)? {
                        self.refinement_pending = false;
                        self.refinement_progressed = false;
                        return Ok(outcome);
                    }
                    if !self.pending.is_empty()
                        && !matches!(self.pending.front(), Some(PendingTheory::Update(update)) if update.conflict.is_some())
                    {
                        return Ok(TheoryDrive::Progress);
                    }
                }
            }
        }
        if self.refinement_pending && !self.refinement_progressed {
            return Err(TheorySearchError::UnexplainedFinalMismatch);
        }
        self.refinement_pending = false;
        self.refinement_progressed = false;
        Ok(TheoryDrive::FixedPoint)
    }

    fn checked_theory_ids(&self) -> Result<Vec<SatClauseId>, Self::Error> {
        let mut ids = Vec::with_capacity(self.clauses.len());
        for &id in self.clauses.values() {
            poll(self.control).map_err(TheorySearchError::Stopped)?;
            ids.push(id);
        }
        Ok(ids)
    }

    fn has_pending_work(&self) -> bool {
        !self.pending.is_empty()
    }

    fn on_candidate(
        &mut self,
        candidate: &Candidate,
        kernel: &SatKernel,
    ) -> Result<bool, Self::Error> {
        if self.trail.events().len() != kernel.trail_len()
            || self.trail.levels().len() != kernel.level_starts().len()
            || !self.pending.is_empty()
        {
            return Err(TheorySearchError::InvalidState);
        }
        for (index, event) in self.trail.events().iter().enumerate() {
            poll(self.control).map_err(TheorySearchError::Stopped)?;
            if kernel.trail_event_at(index) != Some(*event) {
                return Err(TheorySearchError::InvalidState);
            }
        }
        for (actual, expected) in self.trail.levels().iter().zip(kernel.level_starts()) {
            poll(self.control).map_err(TheorySearchError::Stopped)?;
            if actual != expected {
                return Err(TheorySearchError::InvalidState);
            }
        }
        if let Some(update) = (self.final_check)(candidate, &self.trail, kernel)? {
            self.refinement_pending = true;
            self.refinement_progressed = false;
            self.push_update(update);
            Ok(true)
        } else {
            Ok(false)
        }
    }
}

#[derive(Debug)]
pub(crate) enum ObservedError<E> {
    Search(SearchError),
    Observer(E),
    Stopped(StopReason),
}

impl<E> From<SearchError> for ObservedError<E> {
    fn from(error: SearchError) -> Self {
        Self::Search(error)
    }
}

fn observed_failure<E, T>(
    failure: ProducerFailure<T>,
    f: impl FnOnce(T) -> ObservedError<E>,
) -> ObservedError<E> {
    match failure {
        ProducerFailure::Invalid(error) => f(error),
        ProducerFailure::Stopped(reason) => ObservedError::Stopped(reason),
    }
}

pub(crate) enum ObservedOutcome {
    Paused,
    Completed(SearchOutcome),
}

struct SatOnly;

impl SearchObserver for SatOnly {
    type Error = std::convert::Infallible;
    const OBSERVED: bool = false;

    fn on_level(&mut self, _: &SatKernel, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }

    fn on_assignment(
        &mut self,
        _: &SatKernel,
        _: AssignmentEvent,
    ) -> Result<Observation, Self::Error> {
        Ok(Observation::Continue)
    }

    fn on_backtrack(
        &mut self,
        _: &SatKernel,
        _: &BacktrackEvent,
    ) -> Result<Observation, Self::Error> {
        Ok(Observation::Continue)
    }

    fn on_learned(&mut self, _: &SatKernel, _: &LearnedEvent) -> Result<Observation, Self::Error> {
        Ok(Observation::Continue)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ReplayError {
    ControlAlreadyConfigured,
    StaleQuery(SessionError),
    ChangedEnvironment,
    ChangedAssertions,
    ChangedSource,
    ChangedProofOrigins,
    NotWeaker,
    UnrepresentableLiteral,
    InvalidRoot,
    RootTheory(TrailError),
    Kernel(CaptureRebindError),
    RetainedTheory(TheoryTransportError),
    Stopped(StopReason),
}

pub(crate) struct Candidate {
    assignment: HashMap<Variable, bool>,
}

impl Candidate {
    pub fn value(&self, variable: Variable) -> Option<bool> {
        self.assignment.get(&variable).copied()
    }

    pub fn assignment(&self) -> &HashMap<Variable, bool> {
        &self.assignment
    }
}

pub(crate) struct RootRefutation {
    certificate: AnalyzedConflict,
    owned: OwnedTerminal,
}

impl RootRefutation {
    pub fn certificate(&self) -> &AnalyzedConflict {
        &self.certificate
    }

    pub(crate) fn owned(&self) -> &OwnedTerminal {
        &self.owned
    }
}

pub(crate) enum SearchOutcome<T = Candidate> {
    Candidate(T),
    RootRefutation(Box<RootRefutation>),
    ConditionalConflict(Box<FinalAssumptionConflict>),
    Incomplete(IncompleteReason),
}

enum FinalCandidateCheck {
    Ready(SmtCandidate),
    Refine(Box<EqualityUpdate>),
}

fn check_owned_candidate(
    checked: &Arc<CheckedEncoding>,
    candidate: &Candidate,
    trail: &TheoryTrail,
) -> Result<FinalCandidateCheck, TheorySearchError> {
    check_owned_candidate_inner(checked, candidate, trail, None)
}

fn check_owned_candidate_inner(
    checked: &Arc<CheckedEncoding>,
    candidate: &Candidate,
    trail: &TheoryTrail,
    control: Option<&CheckControl>,
) -> Result<FinalCandidateCheck, TheorySearchError> {
    let partition = match control {
        Some(control) => trail
            .closure()
            .stable_partition_controlled(control)
            .map_err(|failure| {
                theory_failure(failure, |error| {
                    TheorySearchError::Trail(TrailError::Congruence(error))
                })
            })?,
        None => trail
            .closure()
            .stable_partition()
            .map_err(|error| TheorySearchError::Trail(TrailError::Congruence(error)))?,
    };
    let mut assignment = HashMap::with_capacity(candidate.assignment().len());
    for (&variable, &value) in candidate.assignment() {
        poll(control).map_err(TheorySearchError::Stopped)?;
        assignment.insert(variable, value);
    }
    let validated = match control {
        Some(control) => SmtCandidate::from_partition_controlled(
            Arc::clone(checked),
            assignment,
            partition,
            control,
        )
        .map_err(|failure| {
            theory_failure(failure, |_| TheorySearchError::UnexplainedFinalMismatch)
        }),
        None => SmtCandidate::from_partition(Arc::clone(checked), assignment, partition)
            .map_err(|_| TheorySearchError::UnexplainedFinalMismatch),
    };
    let update = match control {
        Some(control) => trail
            .discover_controlled(control)
            .map_err(|failure| theory_failure(failure, TheorySearchError::Trail))?,
        None => trail.discover(),
    };
    let contradicted = update.conflict.is_some() || {
        let mut contradicted = false;
        for consequence in &update.consequences {
            poll(control).map_err(TheorySearchError::Stopped)?;
            if candidate.value(consequence.literal.variable) == Some(consequence.literal.negated) {
                contradicted = true;
                break;
            }
        }
        contradicted
    };
    if contradicted {
        return Ok(FinalCandidateCheck::Refine(Box::new(update)));
    }
    Ok(FinalCandidateCheck::Ready(validated?))
}

pub(crate) struct Search {
    checked: Arc<CheckedEncoding>,
    kernel: SatKernel,
    prefix: Vec<AssumptionPosition>,
    applied: Vec<AppliedAssumption>,
    marked_rootless_levels: Vec<usize>,
    blocked: Option<BlockedAssumption>,
    order: DecisionOrder,
    observed_trail_len: usize,
    rebound_root: bool,
    learned: Vec<SatClauseId>,
    retired_learned: usize,
    limits: SearchLimits,
    steps: usize,
    in_step: bool,
    pending_restart: bool,
    conflicts: usize,
    restart_quota: usize,
    conflicts_since_restart: usize,
    restarts: usize,
    #[cfg(test)]
    jumps: Vec<(usize, usize)>,
    #[cfg(test)]
    decision_trace: Vec<Literal>,
    #[cfg(test)]
    restart_trace: Vec<usize>,
    #[cfg(test)]
    restart_removed: Vec<crate::sat::OccurrenceId>,
    #[cfg(test)]
    fixed_order: bool,
    #[cfg(test)]
    propagated_assignments: usize,
    #[cfg(test)]
    reduction_enabled: bool,
    #[cfg(feature = "proofs")]
    proof_store: Option<ProofStore>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    dead_code,
    reason = "Retention tests inspect counters independently of published check statistics."
)]
pub(crate) struct SearchStorageStats {
    pub active_clauses: usize,
    pub active_learned: usize,
    pub retired_learned: usize,
    pub retained_proof_source: Option<usize>,
    pub retained_proof_learned: Option<usize>,
    pub retained_proof_theory: Option<usize>,
}

pub(crate) struct ControlledSearch<'c> {
    search: Option<Search>,
    control: &'c CheckControl,
    finished: bool,
}

impl ControlledSearch<'_> {
    #[cfg(test)]
    pub(crate) fn set_reduction_enabled(&mut self, enabled: bool) {
        self.search
            .as_mut()
            .expect("controlled worker already stopped")
            .set_reduction_enabled(enabled);
    }

    #[cfg(test)]
    pub(crate) fn set_restart_quota(&mut self, quota: usize) {
        self.search
            .as_mut()
            .expect("controlled worker already stopped")
            .set_restart_quota(quota);
    }

    fn with_search<T, E>(
        &mut self,
        run: impl FnOnce(&mut Search, &CheckControl) -> Result<T, ProducerFailure<E>>,
    ) -> Result<T, ProducerFailure<E>> {
        let mut search = self
            .search
            .take()
            .expect("controlled worker already stopped");
        let result = run(&mut search, self.control);
        if result.is_ok() {
            self.search = Some(search);
            self.finished = true;
        }
        result
    }

    pub(crate) fn run(&mut self) -> Result<SearchOutcome, ProducerFailure<SearchError>> {
        self.with_search(Search::run_controlled)
    }

    pub(crate) fn run_theory(
        &mut self,
    ) -> Result<SearchOutcome, ProducerFailure<TheorySearchError>> {
        self.with_search(|search, control| {
            search.run_theory_with_inner(|_, _, _| Ok(None), Some(control))
        })
    }

    pub(crate) fn run_owned_candidate(
        &mut self,
    ) -> Result<SearchOutcome<SmtCandidate>, ProducerFailure<TheorySearchError>> {
        self.with_search(|search, control| search.run_owned_candidate_inner(Some(control)))
    }

    pub(crate) fn into_search(self) -> Option<Search> {
        self.finished.then_some(self.search).flatten()
    }

    pub(crate) fn run_observed<O: SearchObserver>(
        &mut self,
        observer: &mut O,
    ) -> Result<ObservedOutcome, ObservedError<O::Error>> {
        let mut search = self
            .search
            .take()
            .expect("controlled worker already stopped");
        let result = search.run_internal(observer, Some(self.control));
        if result.is_ok() {
            self.search = Some(search);
            self.finished = matches!(&result, Ok(ObservedOutcome::Completed(_)));
        }
        result
    }
}

impl Search {
    #[cfg(test)]
    pub(crate) fn set_reduction_enabled(&mut self, enabled: bool) {
        self.reduction_enabled = enabled;
    }

    #[cfg(test)]
    pub(crate) fn set_restart_quota(&mut self, quota: usize) {
        self.restart_quota = quota;
    }

    #[allow(
        dead_code,
        reason = "Retention tests inspect counters independently of published check statistics."
    )]
    pub(crate) fn storage_stats(&self) -> SearchStorageStats {
        #[cfg(feature = "proofs")]
        let retained = self.proof_store.as_ref().map(ProofStore::retained_counts);
        #[cfg(not(feature = "proofs"))]
        let retained: Option<(usize, usize, usize)> = None;
        SearchStorageStats {
            active_clauses: self.kernel.active_clause_count(),
            active_learned: self.learned.len(),
            retired_learned: self.retired_learned,
            retained_proof_source: retained.map(|counts| counts.0),
            retained_proof_learned: retained.map(|counts| counts.1),
            retained_proof_theory: retained.map(|counts| counts.2),
        }
    }

    fn reduce_learned_after_restart(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        #[cfg(test)]
        if !self.reduction_enabled {
            return Ok(());
        }
        let retired = match control {
            Some(control) => self
                .kernel
                .reduce_learned_controlled(&self.learned, control)?,
            None => self.kernel.reduce_learned(&self.learned),
        };
        if retired.is_empty() {
            return Ok(());
        }
        let retired_count = retired.len();
        let mut retired_set = HashSet::with_capacity(retired_count);
        for id in retired {
            poll(control)?;
            retired_set.insert(id);
        }
        let active = std::mem::take(&mut self.learned);
        for id in active {
            poll(control)?;
            if !retired_set.contains(&id) {
                self.learned.push(id);
            }
        }
        self.retired_learned += retired_count;
        Ok(())
    }

    fn prefix_for(
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<Vec<AssumptionPosition>, StopReason> {
        let mut prefix = Vec::new();
        for assertion in checked.encoding().assertions() {
            poll(control)?;
            prefix.push(AssumptionPosition {
                origin: AssumptionOrigin::Assertion(assertion.id),
                literal: assertion.selector,
            });
        }
        for (ordinal, assumption) in checked.encoding().assumptions().iter().enumerate() {
            poll(control)?;
            prefix.push(AssumptionPosition {
                origin: AssumptionOrigin::Temporary {
                    ordinal,
                    original: assumption.original,
                },
                literal: assumption.literal,
            });
        }
        Ok(prefix)
    }

    pub fn new(
        checked: &Arc<CheckedEncoding>,
        preferred: &[Literal],
        limits: SearchLimits,
    ) -> Result<Self, SearchError> {
        match Search::new_inner(checked, preferred, limits, None) {
            Ok(search) => Ok(search),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => {
                unreachable!("uncontrolled construction cannot stop")
            }
        }
    }

    pub(crate) fn new_controlled<'c>(
        checked: &Arc<CheckedEncoding>,
        preferred: &[Literal],
        limits: SearchLimits,
        control: &'c CheckControl,
    ) -> Result<ControlledSearch<'c>, ProducerFailure<SearchError>> {
        control
            .configure_search(ResourceLimits {
                steps: limits.steps,
                conflicts: limits.conflicts,
            })
            .map_err(|_| ProducerFailure::Invalid(SearchError::ControlAlreadyConfigured))?;
        Self::new_controlled_configured(checked, preferred, limits, control)
    }

    pub(crate) fn new_controlled_after_rebind_rejection<'c>(
        checked: &Arc<CheckedEncoding>,
        preferred: &[Literal],
        limits: SearchLimits,
        control: &'c CheckControl,
    ) -> Result<ControlledSearch<'c>, ProducerFailure<SearchError>> {
        if control.configured_search()
            != Some(ResourceLimits {
                steps: limits.steps,
                conflicts: limits.conflicts,
            })
        {
            return Err(SearchError::ControlAlreadyConfigured.into());
        }
        Self::new_controlled_configured(checked, preferred, limits, control)
    }

    fn new_controlled_configured<'c>(
        checked: &Arc<CheckedEncoding>,
        preferred: &[Literal],
        limits: SearchLimits,
        control: &'c CheckControl,
    ) -> Result<ControlledSearch<'c>, ProducerFailure<SearchError>> {
        Self::new_inner(checked, preferred, limits, Some(control)).map(|search| ControlledSearch {
            search: Some(search),
            control,
            finished: false,
        })
    }

    fn new_inner(
        checked: &Arc<CheckedEncoding>,
        preferred: &[Literal],
        limits: SearchLimits,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<SearchError>> {
        poll(control).map_err(ProducerFailure::Stopped)?;
        let mut variables = Vec::new();
        let mut seen = HashSet::new();
        for clause in checked.encoding().clauses() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            for literal in &clause.literals {
                poll(control).map_err(ProducerFailure::Stopped)?;
                if seen.insert(literal.variable) {
                    variables.push(literal.variable);
                }
            }
        }
        for assumption in checked.encoding().assumptions() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if seen.insert(assumption.literal.variable) {
                variables.push(assumption.literal.variable);
            }
        }
        let mut remaining = Vec::new();
        for literal in checked.encoding().term_literals.values() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !seen.contains(&literal.variable) {
                remaining.push((format!("{:?}", literal.variable), literal.variable));
            }
        }
        remaining.sort_by(|left, right| left.0.cmp(&right.0));
        for (_, variable) in remaining {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if seen.insert(variable) {
                variables.push(variable);
            }
        }
        let mut allowed = HashSet::new();
        for variable in &variables {
            poll(control).map_err(ProducerFailure::Stopped)?;
            allowed.insert(*variable);
        }
        let mut preferred_seen = HashSet::new();
        for literal in preferred {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !allowed.contains(&literal.variable) || !preferred_seen.insert(literal.variable) {
                return Err(SearchError::InvalidOrder.into());
            }
        }
        let mut decisions = Vec::with_capacity(variables.len());
        for &literal in preferred {
            poll(control).map_err(ProducerFailure::Stopped)?;
            decisions.push(literal);
        }
        for variable in variables {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !preferred_seen.contains(&variable) {
                decisions.push(Literal {
                    variable,
                    negated: false,
                });
            }
        }
        let prefix = Self::prefix_for(checked, control).map_err(ProducerFailure::Stopped)?;
        let kernel = match control {
            Some(control) => SatKernel::try_new_controlled(checked, control)
                .map_err(|failure| map_invalid(failure, SearchError::Kernel))?,
            None => SatKernel::try_new(checked).map_err(SearchError::Kernel)?,
        };
        #[cfg(feature = "proofs")]
        let proof_store = match control {
            Some(control) => ProofStore::new_controlled(checked, control)
                .map_err(|failure| map_invalid(failure, SearchError::Conflict))?,
            None => ProofStore::new(checked),
        };
        let order =
            DecisionOrder::new_inner(decisions, control).map_err(ProducerFailure::Stopped)?;
        Ok(Self {
            checked: Arc::clone(checked),
            kernel,
            prefix,
            applied: Vec::new(),
            marked_rootless_levels: Vec::new(),
            blocked: None,
            order,
            observed_trail_len: 0,
            rebound_root: false,
            learned: Vec::new(),
            retired_learned: 0,
            limits,
            steps: 0,
            in_step: false,
            pending_restart: false,
            conflicts: 0,
            restart_quota: INITIAL_RESTART_CONFLICTS,
            conflicts_since_restart: 0,
            restarts: 0,
            #[cfg(test)]
            jumps: Vec::new(),
            #[cfg(test)]
            decision_trace: Vec::new(),
            #[cfg(test)]
            restart_trace: Vec::new(),
            #[cfg(test)]
            restart_removed: Vec::new(),
            #[cfg(test)]
            fixed_order: false,
            #[cfg(test)]
            propagated_assignments: 0,
            #[cfg(test)]
            reduction_enabled: true,
            #[cfg(feature = "proofs")]
            proof_store,
        })
    }

    pub fn kernel(&self) -> &SatKernel {
        &self.kernel
    }

    pub(crate) fn checked_arc(&self) -> Arc<CheckedEncoding> {
        Arc::clone(&self.checked)
    }

    fn preflight_rebound_root(
        &self,
        next: &CheckedEncoding,
        transported: &[Arc<CheckedTheoryTransport>],
        #[cfg(feature = "proofs")] admission: &Arc<ProofAdmission>,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<ReplayError>> {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let root_end = self
            .kernel
            .level_starts()
            .first()
            .copied()
            .unwrap_or_else(|| self.kernel.trail_len());
        let kernel_id = self.kernel.identity().id();
        for index in 0..root_end {
            control.poll().map_err(ProducerFailure::Stopped)?;
            let event = self
                .kernel
                .trail_event_at(index)
                .ok_or(ReplayError::InvalidRoot)?;
            let id = event.reason.ok_or(ReplayError::InvalidRoot)?;
            if event.kernel != kernel_id
                || event.level != 0
                || self.kernel.occurrence_index(event.occurrence) != Some(index)
                || !matches!(
                    id,
                    SatClauseId::Source(_)
                        | SatClauseId::Learned(_)
                        | SatClauseId::DelayedTheory(_)
                )
            {
                return Err(ReplayError::InvalidRoot.into());
            }
            let reason = self
                .kernel
                .validated_reason_controlled(event.occurrence, control)
                .map_err(|failure| map_invalid(failure, |_| ReplayError::InvalidRoot))?
                .ok_or(ReplayError::InvalidRoot)?;
            if reason.id() != id
                || !self
                    .kernel
                    .retain_clause(id)
                    .is_some_and(|current| current.same_origin(&reason))
            {
                return Err(ReplayError::InvalidRoot.into());
            }
            if matches!(id, SatClauseId::DelayedTheory(_)) {
                let mut matched = false;
                for token in transported {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    if token.clause().same_origin(&reason) && token.same_receiving_capture(next) {
                        matched = true;
                        break;
                    }
                }
                if !matched {
                    return Err(ReplayError::InvalidRoot.into());
                }
            } else {
                authenticate_premise_controlled(next, &reason, control)
                    .map_err(|failure| map_invalid(failure, |_| ReplayError::InvalidRoot))?;
            }
            #[cfg(feature = "proofs")]
            if next.checked_origins().is_some() {
                let store = self
                    .proof_store
                    .as_ref()
                    .ok_or(ReplayError::ChangedProofOrigins)?;
                store
                    .retain_checked_for_rebind_controlled(&reason, next, admission, control)
                    .map_err(|failure| {
                        map_invalid(failure, |_| ReplayError::ChangedProofOrigins)
                    })?;
            }
        }
        #[cfg(feature = "proofs")]
        {
            if self.proof_store.is_some() != next.checked_origins().is_some() {
                return Err(ReplayError::ChangedProofOrigins.into());
            }
            if let Some(store) = &self.proof_store {
                for &id in &self.learned {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    let clause = self
                        .kernel
                        .retain_clause(id)
                        .ok_or(ReplayError::InvalidRoot)?;
                    store
                        .retain_checked_for_rebind_controlled(&clause, next, admission, control)
                        .map_err(|failure| {
                            map_invalid(failure, |_| ReplayError::ChangedProofOrigins)
                        })?;
                }
            }
        }
        TheoryTrail::preflight_rebound_root_controlled(next, &self.kernel, control)
            .map_err(|failure| map_invalid(failure, ReplayError::RootTheory))
    }

    pub fn into_rebound(
        self,
        session: &Session,
        next: &Arc<CheckedEncoding>,
        limits: SearchLimits,
    ) -> Result<Search, (Box<Self>, ReplayError)> {
        if !self
            .checked
            .encoding()
            .snapshot()
            .same_live_signature(next.encoding().snapshot())
        {
            return Err((Box::new(self), ReplayError::ChangedEnvironment));
        }
        let control = CheckControl::new(&CheckLimits::default());
        self.into_rebound_inner(session, next, limits, &control)
    }

    pub(crate) fn into_rebound_controlled<'c>(
        self,
        session: &Session,
        next: &Arc<CheckedEncoding>,
        limits: SearchLimits,
        control: &'c CheckControl,
    ) -> Result<ControlledSearch<'c>, ProducerFailure<ReplayError>> {
        control
            .configure_search(ResourceLimits {
                steps: limits.steps,
                conflicts: limits.conflicts,
            })
            .map_err(|_| ProducerFailure::Invalid(ReplayError::ControlAlreadyConfigured))?;
        match self.into_rebound_inner(session, next, limits, control) {
            Ok(search) => Ok(ControlledSearch {
                search: Some(search),
                control,
                finished: false,
            }),
            Err((_, ReplayError::Stopped(reason))) => Err(ProducerFailure::Stopped(reason)),
            Err((_, error)) => Err(ProducerFailure::Invalid(error)),
        }
    }

    fn into_rebound_inner(
        mut self,
        session: &Session,
        next: &Arc<CheckedEncoding>,
        limits: SearchLimits,
        control: &CheckControl,
    ) -> Result<Search, (Box<Self>, ReplayError)> {
        if let Err(reason) = control.poll() {
            return Err((Box::new(self), ReplayError::Stopped(reason)));
        }
        let old_encoding = self.checked.encoding();
        let next_encoding = next.encoding();
        let old_snapshot = old_encoding.snapshot();
        let next_snapshot = next_encoding.snapshot();
        if let Err(error) = session.ensure_current_query(next_snapshot) {
            return Err((Box::new(self), ReplayError::StaleQuery(error)));
        }
        if old_snapshot.owner() != next_snapshot.owner()
            || old_snapshot.mutation_epoch() != next_snapshot.mutation_epoch()
            || session.mutation_epoch() != next_snapshot.mutation_epoch()
            || old_snapshot.config() != next_snapshot.config()
            || old_snapshot.generation() >= next_snapshot.generation()
        {
            return Err((Box::new(self), ReplayError::ChangedEnvironment));
        }
        if old_encoding.assertions().len() != next_encoding.assertions().len() {
            return Err((Box::new(self), ReplayError::ChangedAssertions));
        }
        for (old, new) in old_encoding
            .assertions()
            .iter()
            .zip(next_encoding.assertions())
        {
            if let Err(reason) = control.poll() {
                return Err((Box::new(self), ReplayError::Stopped(reason)));
            }
            if old != new {
                return Err((Box::new(self), ReplayError::ChangedAssertions));
            }
        }
        if old_encoding.clauses().len() != next_encoding.clauses().len() {
            return Err((Box::new(self), ReplayError::ChangedSource));
        }
        for (old, new) in old_encoding.clauses().iter().zip(next_encoding.clauses()) {
            match same_source(Some(old), new, Some(control)) {
                Ok(true) => {}
                Ok(false) => return Err((Box::new(self), ReplayError::ChangedSource)),
                Err(reason) => return Err((Box::new(self), ReplayError::Stopped(reason))),
            }
        }
        #[cfg(feature = "proofs")]
        {
            match (self.checked.checked_origins(), next.checked_origins()) {
                (None, None) => {}
                (Some(old), Some(new)) if old.len() == new.len() => {
                    for (old, new) in old.iter().zip(new) {
                        if let Err(reason) = control.poll() {
                            return Err((Box::new(self), ReplayError::Stopped(reason)));
                        }
                        if old != new {
                            return Err((Box::new(self), ReplayError::ChangedProofOrigins));
                        }
                    }
                }
                _ => return Err((Box::new(self), ReplayError::ChangedProofOrigins)),
            }
        }
        for assumption in next_encoding.assumptions() {
            if let Err(reason) = control.poll() {
                return Err((Box::new(self), ReplayError::Stopped(reason)));
            }
            let mut represented = false;
            for literal in &self.order.literals {
                if let Err(reason) = control.poll() {
                    return Err((Box::new(self), ReplayError::Stopped(reason)));
                }
                if literal.variable == assumption.literal.variable {
                    represented = true;
                    break;
                }
            }
            if old_encoding.term_literal(assumption.original.atom)
                != next_encoding.term_literal(assumption.original.atom)
                || !represented
            {
                return Err((Box::new(self), ReplayError::UnrepresentableLiteral));
            }
        }
        let mut remaining = Vec::with_capacity(old_encoding.assumptions().len());
        for index in 0..old_encoding.assumptions().len() {
            if let Err(reason) = control.poll() {
                return Err((Box::new(self), ReplayError::Stopped(reason)));
            }
            remaining.push(index);
        }
        for assumption in next_encoding.assumptions() {
            let mut matched = None;
            for (position, &old) in remaining.iter().enumerate() {
                if let Err(reason) = control.poll() {
                    return Err((Box::new(self), ReplayError::Stopped(reason)));
                }
                if old_encoding.assumptions()[old] == *assumption {
                    matched = Some(position);
                    break;
                }
            }
            let Some(index) = matched else {
                return Err((Box::new(self), ReplayError::NotWeaker));
            };
            remaining.remove(index);
        }
        match old_snapshot.compatible_retained_environment(next_snapshot, control) {
            Ok(true) => {}
            Ok(false) => return Err((Box::new(self), ReplayError::ChangedEnvironment)),
            Err(reason) => return Err((Box::new(self), ReplayError::Stopped(reason))),
        }
        for &literal in &self.order.literals {
            match check_transported_literal(&self.checked, next, literal, control) {
                Ok(()) => {}
                Err(ProducerFailure::Invalid(error)) => {
                    return Err((Box::new(self), ReplayError::RetainedTheory(error)));
                }
                Err(ProducerFailure::Stopped(reason)) => {
                    return Err((Box::new(self), ReplayError::Stopped(reason)));
                }
            }
        }
        let mut transported = Vec::new();
        let retained_theory = match self.kernel.retained_theory_clauses_controlled(control) {
            Ok(clauses) => clauses,
            Err(reason) => return Err((Box::new(self), ReplayError::Stopped(reason))),
        };
        for clause in retained_theory {
            if let Err(reason) = control.poll() {
                return Err((Box::new(self), ReplayError::Stopped(reason)));
            }
            #[cfg(feature = "proofs")]
            let proof = match &self.proof_store {
                Some(store) => {
                    match store.retain_checked_controlled(&clause, &self.checked, control) {
                        Ok(proof) => Some(proof),
                        Err(ProducerFailure::Invalid(_)) => {
                            return Err((Box::new(self), ReplayError::ChangedProofOrigins))
                        }
                        Err(ProducerFailure::Stopped(reason)) => {
                            return Err((Box::new(self), ReplayError::Stopped(reason)))
                        }
                    }
                }
                None => None,
            };
            let token = match transport_checked_theory_controlled(
                clause,
                #[cfg(feature = "proofs")]
                proof,
                Arc::clone(next),
                next_snapshot,
                control,
            ) {
                Ok(token) => token,
                Err(ProducerFailure::Invalid(error)) => {
                    return Err((Box::new(self), ReplayError::RetainedTheory(error)));
                }
                Err(ProducerFailure::Stopped(reason)) => {
                    return Err((Box::new(self), ReplayError::Stopped(reason)));
                }
            };
            transported.push(Arc::new(token));
        }
        #[cfg(feature = "proofs")]
        let admission = {
            let mut admitted = Vec::with_capacity(transported.len());
            for token in &transported {
                if let Err(reason) = control.poll() {
                    return Err((Box::new(self), ReplayError::Stopped(reason)));
                }
                let retained = match token.retain_controlled(Some(control)) {
                    Ok(retained) => retained,
                    Err(reason) => return Err((Box::new(self), ReplayError::Stopped(reason))),
                };
                admitted.push(Arc::new(retained));
            }
            Arc::new(ProofAdmission::new(Arc::clone(next), admitted))
        };
        for &id in &self.learned {
            if let Err(reason) = control.poll() {
                return Err((Box::new(self), ReplayError::Stopped(reason)));
            }
            let Some(clause) = self.kernel.retain_clause(id) else {
                return Err((Box::new(self), ReplayError::InvalidRoot));
            };
            for &literal in clause.literals() {
                match check_transported_literal(&self.checked, next, literal, control) {
                    Ok(()) => {}
                    Err(ProducerFailure::Invalid(error)) => {
                        return Err((Box::new(self), ReplayError::RetainedTheory(error)));
                    }
                    Err(ProducerFailure::Stopped(reason)) => {
                        return Err((Box::new(self), ReplayError::Stopped(reason)));
                    }
                }
            }
        }
        if let Err(error) = self.preflight_rebound_root(
            next,
            &transported,
            #[cfg(feature = "proofs")]
            &admission,
            control,
        ) {
            return Err((
                Box::new(self),
                match error {
                    ProducerFailure::Invalid(error) => error,
                    ProducerFailure::Stopped(reason) => ReplayError::Stopped(reason),
                },
            ));
        }
        let backtrack = match self.kernel.rebind_capture_with_theory_controlled(
            &self.checked,
            next,
            &transported,
            control,
        ) {
            Ok(backtrack) => backtrack,
            Err(ProducerFailure::Invalid(error)) => {
                return Err((Box::new(self), ReplayError::Kernel(error)))
            }
            Err(ProducerFailure::Stopped(reason)) => {
                return Err((Box::new(self), ReplayError::Stopped(reason)))
            }
        };
        if let Err(reason) = self.remember_removed_inner(&backtrack, Some(control)) {
            return Err((Box::new(self), ReplayError::Stopped(reason)));
        }
        #[cfg(feature = "proofs")]
        if let Some(store) = &mut self.proof_store {
            store.admit_rebind(admission);
        }
        self.observed_trail_len = self.kernel.trail_len();
        let prefix = match Self::prefix_for(next, Some(control)) {
            Ok(prefix) => prefix,
            Err(reason) => return Err((Box::new(self), ReplayError::Stopped(reason))),
        };
        Ok(Search {
            checked: Arc::clone(next),
            kernel: self.kernel,
            prefix,
            applied: Vec::new(),
            marked_rootless_levels: Vec::new(),
            blocked: None,
            order: self.order,
            observed_trail_len: self.observed_trail_len,
            rebound_root: true,
            learned: self.learned,
            retired_learned: self.retired_learned,
            limits,
            steps: 0,
            in_step: false,
            pending_restart: false,
            conflicts: 0,
            restart_quota: INITIAL_RESTART_CONFLICTS,
            conflicts_since_restart: 0,
            restarts: 0,
            #[cfg(test)]
            jumps: Vec::new(),
            #[cfg(test)]
            decision_trace: Vec::new(),
            #[cfg(test)]
            restart_trace: Vec::new(),
            #[cfg(test)]
            restart_removed: Vec::new(),
            #[cfg(test)]
            fixed_order: self.fixed_order,
            #[cfg(test)]
            propagated_assignments: 0,
            #[cfg(test)]
            reduction_enabled: self.reduction_enabled,
            #[cfg(feature = "proofs")]
            proof_store: self.proof_store,
        })
    }

    pub fn blocked_assumption(&self) -> Option<&BlockedAssumption> {
        self.blocked.as_ref()
    }

    pub fn backtrack_to(&mut self, level: usize) -> Result<(), BacktrackError> {
        let backtrack = self.kernel.backtrack_to(level)?;
        self.remember_removed(&backtrack);
        self.observed_trail_len = self.kernel.trail_len();
        self.sync_prefix_after_backtrack();
        self.in_step = false;
        self.pending_restart = false;
        Ok(())
    }

    pub(crate) fn backtrack_to_observed<O: SearchObserver>(
        &mut self,
        level: usize,
        observer: &mut O,
    ) -> Result<Observation, ObservedError<O::Error>> {
        let backtrack = self
            .kernel
            .backtrack_to(level)
            .map_err(SearchError::Backtrack)?;
        self.remember_removed(&backtrack);
        self.observed_trail_len = self.kernel.trail_len();
        self.sync_prefix_after_backtrack();
        self.in_step = false;
        self.pending_restart = false;
        observer
            .on_backtrack(&self.kernel, &backtrack)
            .map_err(ObservedError::Observer)
    }

    #[cfg(feature = "proofs")]
    pub fn proof_store(&self) -> Option<&ProofStore> {
        self.proof_store.as_ref()
    }

    fn next_decision(&self) -> Option<Literal> {
        #[cfg(test)]
        if self.fixed_order {
            return self
                .order
                .literals
                .iter()
                .copied()
                .find(|literal| self.kernel.assignment_index(literal.variable).is_none());
        }
        self.order.next()
    }

    fn sync_assignments(&mut self) {
        self.sync_assignments_inner(None)
            .expect("uncontrolled assignment sync cannot stop");
    }

    fn sync_assignments_inner(&mut self, control: Option<&CheckControl>) -> Result<(), StopReason> {
        while self.observed_trail_len < self.kernel.trail_len() {
            poll(control)?;
            let event = self
                .kernel
                .trail_event_at(self.observed_trail_len)
                .expect("trail length checked");
            self.order.assigned(event.literal);
            #[cfg(test)]
            if event.reason.is_some() {
                self.propagated_assignments += 1;
            }
            self.observed_trail_len += 1;
        }
        Ok(())
    }

    fn remember_removed(&mut self, backtrack: &BacktrackEvent) {
        self.remember_removed_inner(backtrack, None)
            .expect("uncontrolled backtrack sync cannot stop");
    }

    fn remember_removed_inner(
        &mut self,
        backtrack: &BacktrackEvent,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        for event in &backtrack.removed {
            poll(control)?;
            self.order.unassigned(event.literal);
        }
        Ok(())
    }

    fn restart_after_learning<O: SearchObserver>(
        &mut self,
        observer: &mut O,
        control: Option<&CheckControl>,
    ) -> Result<Observation, ObservedError<O::Error>> {
        poll(control).map_err(ObservedError::Stopped)?;
        self.conflicts_since_restart = self.conflicts_since_restart.saturating_add(1);
        if self.conflicts_since_restart < self.restart_quota || self.steps >= self.limits.steps {
            return Ok(Observation::Continue);
        }
        #[cfg(test)]
        let prior = self.kernel.trail();
        let backtrack = match control {
            Some(control) => {
                self.kernel
                    .backtrack_to_controlled(0, control)
                    .map_err(|failure| {
                        observed_failure(failure, |error| {
                            ObservedError::Search(SearchError::Backtrack(error))
                        })
                    })?
            }
            None => self
                .kernel
                .backtrack_to(0)
                .expect("root is always a valid restart target"),
        };
        self.remember_removed_inner(&backtrack, control)
            .map_err(ObservedError::Stopped)?;
        self.observed_trail_len = self.kernel.trail_len();
        self.sync_prefix_after_backtrack_inner(control)
            .map_err(ObservedError::Stopped)?;
        self.reduce_learned_after_restart(control)
            .map_err(ObservedError::Stopped)?;
        #[cfg(test)]
        for event in prior {
            poll(control).map_err(ObservedError::Stopped)?;
            if self.kernel.occurrence_index(event.occurrence).is_none() {
                self.restart_removed.push(event.occurrence);
            }
        }
        self.conflicts_since_restart = 0;
        self.restart_quota = self.restart_quota.saturating_mul(2).max(1);
        self.restarts += 1;
        #[cfg(test)]
        self.restart_trace.push(self.conflicts);
        observer
            .on_backtrack(&self.kernel, &backtrack)
            .map_err(ObservedError::Observer)
    }

    fn update_activity(&mut self, learned: &[Literal]) {
        self.update_activity_inner(learned, None)
            .expect("uncontrolled activity cannot stop");
    }

    fn update_activity_inner(
        &mut self,
        learned: &[Literal],
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        #[cfg(test)]
        if self.fixed_order {
            return Ok(());
        }
        for &literal in learned {
            poll(control)?;
            self.order.bump_inner(literal, control)?;
        }
        self.order.decay_inner(control)
    }

    fn sync_prefix_after_backtrack(&mut self) {
        self.sync_prefix_after_backtrack_inner(None)
            .expect("uncontrolled prefix sync cannot stop");
    }

    fn sync_prefix_after_backtrack_inner(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        let level = self.kernel.level();
        self.applied.truncate(level.min(self.prefix.len()));
        let mut write = 0;
        for read in 0..self.marked_rootless_levels.len() {
            poll(control)?;
            let marked = self.marked_rootless_levels[read];
            if marked <= level {
                self.marked_rootless_levels[write] = marked;
                write += 1;
            }
        }
        self.marked_rootless_levels.truncate(write);
        self.blocked = None;
        Ok(())
    }

    fn consume_conflict_budget(&mut self) -> bool {
        if self.conflicts >= self.limits.conflicts {
            return false;
        }
        self.conflicts += 1;
        true
    }

    fn consume_conflict_inner(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<bool, StopReason> {
        match control {
            Some(control) => {
                control.consume_conflict()?;
                self.conflicts += 1;
                Ok(true)
            }
            None => Ok(self.consume_conflict_budget()),
        }
    }

    #[cfg(test)]
    fn decide(
        &mut self,
        literal: Literal,
    ) -> Result<Option<(usize, crate::sat::OccurrenceId)>, SearchError> {
        let mut observer = SatOnly;
        match self.decide_with(literal, &mut observer, None) {
            Ok(result) => Ok(result),
            Err(ObservedError::Search(error)) => Err(error),
            Err(ObservedError::Observer(never)) => match never {},
            Err(ObservedError::Stopped(_)) => unreachable!("uncontrolled search cannot stop"),
        }
    }

    fn decide_with<O: SearchObserver>(
        &mut self,
        literal: Literal,
        observer: &mut O,
        control: Option<&CheckControl>,
    ) -> Result<Option<(usize, crate::sat::OccurrenceId)>, ObservedError<O::Error>> {
        poll(control).map_err(ObservedError::Stopped)?;
        let prior_level = self.kernel.level();
        let level = self.kernel.new_level();
        observer
            .on_level(&self.kernel, level)
            .map_err(ObservedError::Observer)?;
        match self.kernel.assign_decision(literal) {
            Ok(occurrence) => {
                self.sync_assignments_inner(control)
                    .map_err(ObservedError::Stopped)?;
                #[cfg(test)]
                self.decision_trace.push(literal);
                Ok(Some((level, occurrence)))
            }
            Err(error) => {
                let backtrack = match control {
                    Some(control) => self
                        .kernel
                        .backtrack_to_controlled(prior_level, control)
                        .map_err(|failure| {
                            observed_failure(failure, |error| {
                                ObservedError::Search(SearchError::Backtrack(error))
                            })
                        })?,
                    None => self
                        .kernel
                        .backtrack_to(prior_level)
                        .expect("new level is a valid backtrack target"),
                };
                observer
                    .on_backtrack(&self.kernel, &backtrack)
                    .map_err(ObservedError::Observer)?;
                match error {
                    AssignmentError::IdentityExhausted => match control {
                        Some(control) => Err(ObservedError::Stopped(
                            control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
                        )),
                        None => Ok(None),
                    },
                    _ => Err(SearchError::Decision(error).into()),
                }
            }
        }
    }

    fn candidate(
        &self,
        theory_ids: &[SatClauseId],
        control: Option<&CheckControl>,
    ) -> Result<Candidate, ProducerFailure<SearchError>> {
        fn satisfies(
            literals: &[Literal],
            assignment: &HashMap<Variable, bool>,
            control: Option<&CheckControl>,
        ) -> Result<bool, StopReason> {
            for literal in literals {
                poll(control)?;
                if assignment.get(&literal.variable) == Some(&!literal.negated) {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        let mut assignment = HashMap::with_capacity(self.kernel.trail_len());
        for index in 0..self.kernel.trail_len() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            let event = self
                .kernel
                .trail_event_at(index)
                .expect("trail index in range");
            assignment.insert(event.literal.variable, !event.literal.negated);
        }
        for literal in &self.order.literals {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !assignment.contains_key(&literal.variable) {
                return Err(SearchError::InvalidCandidate.into());
            }
        }
        for clause in self.checked.encoding().clauses() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if !satisfies(&clause.literals, &assignment, control)
                .map_err(ProducerFailure::Stopped)?
            {
                return Err(SearchError::InvalidCandidate.into());
            }
        }
        for &id in &self.learned {
            poll(control).map_err(ProducerFailure::Stopped)?;
            let clause = self
                .kernel
                .retain_clause(id)
                .ok_or(SearchError::InvalidCandidate)?;
            if !satisfies(clause.literals(), &assignment, control)
                .map_err(ProducerFailure::Stopped)?
            {
                return Err(SearchError::InvalidCandidate.into());
            }
        }
        for &id in theory_ids {
            poll(control).map_err(ProducerFailure::Stopped)?;
            let status = match control {
                Some(control) => self
                    .kernel
                    .checked_theory_status_controlled(id, control)
                    .map_err(ProducerFailure::Stopped)?,
                None => self.kernel.checked_theory_status(id),
            };
            if status != Some(crate::sat::ClauseEvaluation::Satisfied) {
                return Err(SearchError::InvalidCandidate.into());
            }
        }
        for position in &self.prefix {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if assignment.get(&position.literal.variable) != Some(&!position.literal.negated) {
                return Err(SearchError::InvalidCandidate.into());
            }
        }
        poll(control).map_err(ProducerFailure::Stopped)?;
        Ok(Candidate { assignment })
    }

    pub fn run(&mut self) -> Result<SearchOutcome, SearchError> {
        let mut observer = SatOnly;
        match self.run_internal(&mut observer, None) {
            Ok(ObservedOutcome::Completed(outcome)) => Ok(outcome),
            Ok(ObservedOutcome::Paused) => unreachable!("SAT-only observer never pauses"),
            Err(ObservedError::Search(error)) => Err(error),
            Err(ObservedError::Observer(never)) => match never {},
            Err(ObservedError::Stopped(_)) => unreachable!("uncontrolled search cannot stop"),
        }
    }

    fn run_controlled(
        &mut self,
        control: &CheckControl,
    ) -> Result<SearchOutcome, ProducerFailure<SearchError>> {
        let mut observer = SatOnly;
        match self.run_internal(&mut observer, Some(control)) {
            Ok(ObservedOutcome::Completed(outcome)) => Ok(outcome),
            Ok(ObservedOutcome::Paused) => unreachable!("SAT-only observer never pauses"),
            Err(ObservedError::Search(error)) => Err(ProducerFailure::Invalid(error)),
            Err(ObservedError::Observer(never)) => match never {},
            Err(ObservedError::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        }
    }

    pub(crate) fn run_theory(&mut self) -> Result<SearchOutcome, TheorySearchError> {
        self.run_theory_with(|_, _, _| Ok(None))
    }

    pub(crate) fn run_owned_candidate(
        &mut self,
    ) -> Result<SearchOutcome<SmtCandidate>, TheorySearchError> {
        match self.run_owned_candidate_inner(None) {
            Ok(outcome) => Ok(outcome),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled search cannot stop"),
        }
    }

    fn run_owned_candidate_inner(
        &mut self,
        control: Option<&CheckControl>,
    ) -> Result<SearchOutcome<SmtCandidate>, ProducerFailure<TheorySearchError>> {
        let checked = self.checked_arc();
        let mut owned = None;
        let outcome = self.run_theory_with_inner(
            |candidate, trail, _| {
                owned = None;
                match check_owned_candidate_inner(&checked, candidate, trail, control)? {
                    FinalCandidateCheck::Refine(update) => Ok(Some(*update)),
                    FinalCandidateCheck::Ready(candidate) => {
                        owned = Some(candidate);
                        Ok(None)
                    }
                }
            },
            control,
        )?;
        match outcome {
            SearchOutcome::Candidate(candidate) => {
                let model =
                    owned.ok_or(ProducerFailure::Invalid(TheorySearchError::InvalidState))?;
                if model.assignment().len() != candidate.assignment().len() {
                    return Err(ProducerFailure::Invalid(TheorySearchError::InvalidState));
                }
                for (variable, value) in candidate.assignment() {
                    poll(control).map_err(ProducerFailure::Stopped)?;
                    if model.assignment().get(variable) != Some(value) {
                        return Err(ProducerFailure::Invalid(TheorySearchError::InvalidState));
                    }
                }
                poll(control).map_err(ProducerFailure::Stopped)?;
                Ok(SearchOutcome::Candidate(model))
            }
            SearchOutcome::RootRefutation(certificate) => {
                Ok(SearchOutcome::RootRefutation(certificate))
            }
            SearchOutcome::ConditionalConflict(certificate) => {
                Ok(SearchOutcome::ConditionalConflict(certificate))
            }
            SearchOutcome::Incomplete(reason) => Ok(SearchOutcome::Incomplete(reason)),
        }
    }

    pub(crate) fn run_theory_with<F>(
        &mut self,
        final_check: F,
    ) -> Result<SearchOutcome, TheorySearchError>
    where
        F: FnMut(
            &Candidate,
            &TheoryTrail,
            &SatKernel,
        ) -> Result<Option<EqualityUpdate>, TheorySearchError>,
    {
        match self.run_theory_with_inner(final_check, None) {
            Ok(outcome) => Ok(outcome),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled search cannot stop"),
        }
    }

    fn run_theory_with_inner<F>(
        &mut self,
        final_check: F,
        control: Option<&CheckControl>,
    ) -> Result<SearchOutcome, ProducerFailure<TheorySearchError>>
    where
        F: FnMut(
            &Candidate,
            &TheoryTrail,
            &SatKernel,
        ) -> Result<Option<EqualityUpdate>, TheorySearchError>,
    {
        let mut rank = HashMap::with_capacity(self.order.index.len());
        for (&variable, &position) in &self.order.index {
            poll(control).map_err(ProducerFailure::Stopped)?;
            rank.insert(variable, position);
        }
        let mut consumer = match TheoryConsumer::new_inner(
            Arc::clone(&self.checked),
            &self.kernel,
            rank,
            final_check,
            control,
            self.rebound_root,
        ) {
            Ok(consumer) => consumer,
            Err(error) => return theory_outcome_or_failure(error, control),
        };
        match self.run_internal(&mut consumer, control) {
            Ok(ObservedOutcome::Completed(outcome)) => Ok(outcome),
            Ok(ObservedOutcome::Paused) => {
                Err(ProducerFailure::Invalid(TheorySearchError::InvalidState))
            }
            Err(ObservedError::Search(error)) => {
                Err(ProducerFailure::Invalid(TheorySearchError::Search(error)))
            }
            Err(ObservedError::Observer(error)) => theory_outcome_or_failure(error, control),
            Err(ObservedError::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        }
    }

    pub(crate) fn run_observed<O: SearchObserver>(
        &mut self,
        observer: &mut O,
    ) -> Result<ObservedOutcome, ObservedError<O::Error>> {
        self.run_internal(observer, None)
    }

    fn run_internal<O: SearchObserver>(
        &mut self,
        observer: &mut O,
        control: Option<&CheckControl>,
    ) -> Result<ObservedOutcome, ObservedError<O::Error>> {
        self.blocked = None;
        loop {
            poll(control).map_err(ObservedError::Stopped)?;
            if !self.in_step && self.steps >= self.limits.steps {
                if let Some(control) = control {
                    return Err(ObservedError::Stopped(control.begin_step().unwrap_err()));
                }
                return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                    IncompleteReason::BoundExhausted,
                )));
            }
            let theory = observer
                .drain(
                    &mut self.kernel,
                    #[cfg(feature = "proofs")]
                    self.proof_store.as_mut(),
                )
                .map_err(ObservedError::Observer)?;
            self.sync_assignments_inner(control)
                .map_err(ObservedError::Stopped)?;
            if self.pending_restart && theory == TheoryDrive::FixedPoint {
                self.pending_restart = false;
                if self.restart_after_learning(observer, control)? == Observation::Pause {
                    return Ok(ObservedOutcome::Paused);
                }
                continue;
            }
            if !self.in_step {
                if self.steps >= self.limits.steps {
                    if let Some(control) = control {
                        return Err(ObservedError::Stopped(control.begin_step().unwrap_err()));
                    }
                    return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                        IncompleteReason::BoundExhausted,
                    )));
                }
                if let Some(control) = control {
                    control.begin_step().map_err(ObservedError::Stopped)?;
                }
                self.steps += 1;
                self.in_step = true;
            }
            let propagation = if theory == TheoryDrive::IdentityExhausted {
                Propagation::IdentityExhausted
            } else if let TheoryDrive::Conflict(id) = theory {
                Propagation::Conflict(id)
            } else if O::OBSERVED {
                loop {
                    let step = match control {
                        Some(control) => self
                            .kernel
                            .propagate_one_controlled(control)
                            .map_err(ObservedError::Stopped)?,
                        None => self.kernel.propagate_one(),
                    };
                    match step {
                        PropagationStep::Assigned(event) => {
                            self.sync_assignments_inner(control)
                                .map_err(ObservedError::Stopped)?;
                            if observer
                                .on_assignment(&self.kernel, event)
                                .map_err(ObservedError::Observer)?
                                == Observation::Pause
                            {
                                return Ok(ObservedOutcome::Paused);
                            }
                            match observer
                                .drain(
                                    &mut self.kernel,
                                    #[cfg(feature = "proofs")]
                                    self.proof_store.as_mut(),
                                )
                                .map_err(ObservedError::Observer)?
                            {
                                TheoryDrive::FixedPoint | TheoryDrive::Progress => {
                                    self.sync_assignments_inner(control)
                                        .map_err(ObservedError::Stopped)?;
                                }
                                TheoryDrive::Conflict(id) => break Propagation::Conflict(id),
                                TheoryDrive::IdentityExhausted => {
                                    break Propagation::IdentityExhausted;
                                }
                            }
                        }
                        PropagationStep::FixedPoint => break Propagation::FixedPoint,
                        PropagationStep::Conflict(id) => break Propagation::Conflict(id),
                        PropagationStep::IdentityExhausted => {
                            break Propagation::IdentityExhausted;
                        }
                    }
                }
            } else {
                match control {
                    Some(control) => self
                        .kernel
                        .propagate_controlled(control)
                        .map_err(ObservedError::Stopped)?,
                    None => self.kernel.propagate(),
                }
            };
            self.sync_assignments_inner(control)
                .map_err(ObservedError::Stopped)?;
            if propagation == Propagation::FixedPoint
                && (observer.has_pending_work() || self.pending_restart)
            {
                continue;
            }
            self.in_step = false;
            match propagation {
                Propagation::IdentityExhausted => {
                    if let Some(control) = control {
                        return Err(ObservedError::Stopped(
                            control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
                        ));
                    }
                    return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                        IncompleteReason::IdentityExhausted,
                    )));
                }
                Propagation::Conflict(clause) => {
                    if !self
                        .consume_conflict_inner(control)
                        .map_err(ObservedError::Stopped)?
                    {
                        return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                            IncompleteReason::BoundExhausted,
                        )));
                    }
                    let analyzed = match control {
                        Some(control) => analyze_controlled(
                            &self.kernel,
                            clause,
                            &self.marked_rootless_levels,
                            #[cfg(feature = "proofs")]
                            self.proof_store.as_ref(),
                            control,
                        )
                        .map_err(|failure| {
                            observed_failure(failure, |error| {
                                ObservedError::Search(SearchError::Conflict(error))
                            })
                        })?,
                        None => analyze(
                            &self.kernel,
                            clause,
                            &self.marked_rootless_levels,
                            #[cfg(feature = "proofs")]
                            self.proof_store.as_ref(),
                        )
                        .map_err(SearchError::Conflict)?,
                    };
                    if self.kernel.level() == 0 {
                        match control {
                            Some(control) => check_certificate_controlled(
                                &self.kernel,
                                &analyzed,
                                &self.marked_rootless_levels,
                                control,
                            )
                            .map_err(|failure| {
                                observed_failure(failure, |error| {
                                    ObservedError::Search(SearchError::Conflict(error))
                                })
                            })?,
                            None => check_certificate(
                                &self.kernel,
                                &analyzed,
                                &self.marked_rootless_levels,
                            )
                            .map_err(SearchError::Conflict)?,
                        }
                        if !analyzed.learned().is_empty() {
                            return Err(
                                SearchError::Conflict(ConflictError::InvalidCertificate).into()
                            );
                        }
                        let owned = match control {
                            Some(control) => OwnedTerminal::root_controlled(
                                &self.checked,
                                &self.kernel,
                                &analyzed,
                                #[cfg(feature = "proofs")]
                                self.proof_store.as_ref(),
                                control,
                            )
                            .map_err(|failure| {
                                observed_failure(failure, |error| {
                                    ObservedError::Search(SearchError::Conflict(error))
                                })
                            })?,
                            None => OwnedTerminal::root(
                                &self.checked,
                                &self.kernel,
                                &analyzed,
                                #[cfg(feature = "proofs")]
                                self.proof_store.as_ref(),
                            )
                            .map_err(SearchError::Conflict)?,
                        };
                        poll(control).map_err(ObservedError::Stopped)?;
                        return Ok(ObservedOutcome::Completed(SearchOutcome::RootRefutation(
                            Box::new(RootRefutation {
                                certificate: analyzed,
                                owned,
                            }),
                        )));
                    }
                    #[cfg(test)]
                    let prior_level = self.kernel.level();
                    let learning = match control {
                        Some(control) => self.kernel.learn_and_backjump_controlled(
                            &analyzed,
                            &self.marked_rootless_levels,
                            #[cfg(feature = "proofs")]
                            self.proof_store.as_mut(),
                            control,
                        ),
                        None => self
                            .kernel
                            .learn_and_backjump(
                                &analyzed,
                                &self.marked_rootless_levels,
                                #[cfg(feature = "proofs")]
                                self.proof_store.as_mut(),
                            )
                            .map_err(ProducerFailure::Invalid),
                    };
                    let event = match learning {
                        Ok(event) => event,
                        Err(ProducerFailure::Stopped(reason)) => {
                            return Err(ObservedError::Stopped(reason));
                        }
                        Err(ProducerFailure::Invalid(LearnError::IdentityExhausted))
                            if control.is_some() =>
                        {
                            return Err(ObservedError::Stopped(
                                control
                                    .unwrap()
                                    .exhaust(ResourceKind::IdentityCapacity)
                                    .unwrap_err(),
                            ));
                        }
                        Err(ProducerFailure::Invalid(LearnError::IdentityExhausted)) => {
                            return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                                IncompleteReason::IdentityExhausted,
                            )));
                        }
                        Err(ProducerFailure::Invalid(error)) => {
                            return Err(SearchError::Learn(error).into());
                        }
                    };
                    self.update_activity_inner(analyzed.learned(), control)
                        .map_err(ObservedError::Stopped)?;
                    self.learned.push(event.id);
                    self.remember_removed_inner(&event.backtrack, control)
                        .map_err(ObservedError::Stopped)?;
                    self.observed_trail_len -= event.backtrack.removed.len();
                    self.sync_assignments_inner(control)
                        .map_err(ObservedError::Stopped)?;
                    self.sync_prefix_after_backtrack_inner(control)
                        .map_err(ObservedError::Stopped)?;
                    #[cfg(test)]
                    self.jumps.push((prior_level, event.backjump_level));
                    self.pending_restart = true;
                    if observer
                        .on_learned(&self.kernel, &event)
                        .map_err(ObservedError::Observer)?
                        == Observation::Pause
                    {
                        return Ok(ObservedOutcome::Paused);
                    }
                }
                Propagation::FixedPoint => {
                    if let Some(position) = self.prefix.get(self.applied.len()).copied() {
                        if let Some(opposite) = self
                            .kernel
                            .assignment_index(position.literal.variable)
                            .and_then(|index| self.kernel.trail_event_at(index))
                            .filter(|event| event.literal != position.literal)
                        {
                            if !self
                                .consume_conflict_inner(control)
                                .map_err(ObservedError::Stopped)?
                            {
                                return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                                    IncompleteReason::BoundExhausted,
                                )));
                            }
                            let mut applied = Vec::with_capacity(self.applied.len());
                            let mut certificate_applied = Vec::with_capacity(self.applied.len());
                            for &entry in &self.applied {
                                poll(control).map_err(ObservedError::Stopped)?;
                                applied.push(entry);
                                certificate_applied.push(entry);
                            }
                            let blocked = BlockedAssumption {
                                position,
                                ordinal: self.applied.len(),
                                opposite,
                                applied,
                            };
                            let certificate_blocked = BlockedAssumption {
                                position,
                                ordinal: self.applied.len(),
                                opposite,
                                applied: certificate_applied,
                            };
                            let mut certified = match control {
                                Some(control) => certify_final_assumption_controlled(
                                    &self.kernel,
                                    &self.checked,
                                    certificate_blocked,
                                    #[cfg(feature = "proofs")]
                                    self.proof_store.as_ref(),
                                    control,
                                )
                                .map_err(|failure| {
                                    observed_failure(failure, |error| {
                                        ObservedError::Search(SearchError::Conflict(error))
                                    })
                                })?,
                                None => certify_final_assumption(
                                    &self.kernel,
                                    &self.checked,
                                    certificate_blocked,
                                    #[cfg(feature = "proofs")]
                                    self.proof_store.as_ref(),
                                )
                                .map_err(SearchError::Conflict)?,
                            };
                            certified.owned = Some(match control {
                                Some(control) => OwnedTerminal::conditional_controlled(
                                    &self.checked,
                                    &self.kernel,
                                    &certified,
                                    #[cfg(feature = "proofs")]
                                    self.proof_store.as_ref(),
                                    control,
                                )
                                .map_err(|failure| {
                                    observed_failure(failure, |error| {
                                        ObservedError::Search(SearchError::Conflict(error))
                                    })
                                })?,
                                None => OwnedTerminal::conditional(
                                    &self.checked,
                                    &self.kernel,
                                    &certified,
                                    #[cfg(feature = "proofs")]
                                    self.proof_store.as_ref(),
                                )
                                .map_err(SearchError::Conflict)?,
                            });
                            poll(control).map_err(ObservedError::Stopped)?;
                            self.blocked = Some(blocked);
                            return Ok(ObservedOutcome::Completed(
                                SearchOutcome::ConditionalConflict(Box::new(certified)),
                            ));
                        }
                        let already_true = self.kernel.current_occurrence(position.literal);
                        let (level, occurrence) = if let Some(occurrence) = already_true {
                            let level = self.kernel.new_level();
                            self.marked_rootless_levels.push(level);
                            (level, occurrence)
                        } else {
                            let Some(assigned) =
                                self.decide_with(position.literal, observer, control)?
                            else {
                                return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                                    IncompleteReason::IdentityExhausted,
                                )));
                            };
                            assigned
                        };
                        self.applied.push(AppliedAssumption {
                            position,
                            occurrence,
                            decision_level: level,
                            was_decision: already_true.is_none(),
                        });
                        if already_true.is_some() {
                            observer
                                .on_level(&self.kernel, level)
                                .map_err(ObservedError::Observer)?;
                        } else {
                            let event = self
                                .kernel
                                .trail_event_at(self.kernel.trail_len() - 1)
                                .expect("decision assignment");
                            if observer
                                .on_assignment(&self.kernel, event)
                                .map_err(ObservedError::Observer)?
                                == Observation::Pause
                            {
                                return Ok(ObservedOutcome::Paused);
                            }
                        }
                        continue;
                    }
                    if let Some(literal) = self.next_decision() {
                        if self.decide_with(literal, observer, control)?.is_none() {
                            return Ok(ObservedOutcome::Completed(SearchOutcome::Incomplete(
                                IncompleteReason::IdentityExhausted,
                            )));
                        }
                        let event = self
                            .kernel
                            .trail_event_at(self.kernel.trail_len() - 1)
                            .expect("decision assignment");
                        if observer
                            .on_assignment(&self.kernel, event)
                            .map_err(ObservedError::Observer)?
                            == Observation::Pause
                        {
                            return Ok(ObservedOutcome::Paused);
                        }
                    } else {
                        let theory_ids = observer
                            .checked_theory_ids()
                            .map_err(ObservedError::Observer)?;
                        let candidate = self
                            .candidate(&theory_ids, control)
                            .map_err(|failure| observed_failure(failure, ObservedError::Search))?;
                        if observer
                            .on_candidate(&candidate, &self.kernel)
                            .map_err(ObservedError::Observer)?
                        {
                            continue;
                        }
                        poll(control).map_err(ObservedError::Stopped)?;
                        return Ok(ObservedOutcome::Completed(SearchOutcome::Candidate(
                            candidate,
                        )));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoding::{Encoding, TheoryAtom, Variable};
    use crate::encoding_check::check;
    use crate::model_candidate::GroundValue;
    use crate::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
    use crate::sat::{OccurrenceId, SatClauseId};
    use crate::session::Session;
    use crate::term::{Operator, Term};
    use crate::theory_trail::{TheoryTrail, TrailError};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    fn atom(session: &mut Session, name: &str) -> Term {
        let bool_sort = session.bool_sort();
        let declaration = session.declare(name, &[], bool_sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn checked(session: &mut Session, root: Term) -> Arc<CheckedEncoding> {
        session.assert(root, None).unwrap();
        checked_existing(session)
    }

    fn checked_existing(session: &mut Session) -> Arc<CheckedEncoding> {
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        Arc::new(check(encoding, &snapshot).unwrap())
    }

    fn checked_assumptions(session: &mut Session, assumptions: &[Term]) -> Arc<CheckedEncoding> {
        let snapshot = session
            .prepare_query(assumptions, CheckLimits::default())
            .unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        Arc::new(check(encoding, &snapshot).unwrap())
    }

    fn form(source: &str) -> crate::reader::SExpr {
        let mut reader = crate::reader::SExprReader::new("reduction.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            crate::reader::ReadOutcome::Item(form) => form,
            other => panic!("expected a form, got {other:?}"),
        }
    }

    fn scoped_ite_reduction_inputs(
        session: &mut Session,
        sort: crate::term::Sort,
        p: Term,
        q: Term,
        r: Term,
    ) {
        session.push(1).unwrap();
        constant(session, "a", sort);
        constant(session, "b", sort);
        crate::definition::define_fun(session, form("(define-fun choose () U (ite p a b))"))
            .unwrap();
        let expanded = crate::elaboration::elaborate(session, form("(= choose a)")).unwrap();
        session.assert_elaborated(expanded, None).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
    }

    fn guarded_four_clause_conflict(session: &mut Session) -> (Arc<CheckedEncoding>, Term) {
        let a = atom(session, "a");
        let b = atom(session, "b");
        let not_a = session.construct(Operator::Not, &[a]).unwrap();
        let not_b = session.construct(Operator::Not, &[b]).unwrap();
        for terms in [[a, b], [not_a, b], [a, not_b], [not_a, not_b]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        (checked_existing(session), a)
    }

    fn opposite(literal: Literal) -> Literal {
        Literal {
            negated: !literal.negated,
            ..literal
        }
    }

    fn generous() -> SearchLimits {
        SearchLimits {
            steps: 1000,
            conflicts: 1000,
        }
    }

    fn rebind_tick_control(stop_at: Option<usize>) -> (CheckControl, Rc<Cell<usize>>) {
        let calls = Rc::new(Cell::new(0usize));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if stop_at.is_some_and(|limit| next >= limit) {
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
    fn controlled_rebind_stops_in_assertion_walk_and_fresh_work_succeeds() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..96)
            .map(|index| atom(&mut session, &format!("source{index}")))
            .collect();
        for &term in &atoms {
            session.assert(term, None).unwrap();
        }
        let old = checked_assumptions(&mut session, &[atoms[0]]);
        let search = Search::new(&old, &[], generous()).unwrap();
        let next = checked_assumptions(&mut session, &[]);
        let (control, calls) = rebind_tick_control(Some(40));
        assert!(matches!(
            search.into_rebound_controlled(&session, &next, generous(), &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 40);
        assert_eq!(control.steps(), 0);
        let mut fresh = Search::new(&next, &[], generous()).unwrap();
        assert!(matches!(fresh.run(), Ok(SearchOutcome::Candidate(_))));
    }

    #[test]
    fn controlled_rebind_rejection_uses_one_allowance_for_fresh_fallback() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        session.assert(p, None).unwrap();
        let old = checked_assumptions(&mut session, &[p]);
        let mut search = Search::new(&old, &[], generous()).unwrap();
        assert!(matches!(search.run(), Ok(SearchOutcome::Candidate(_))));
        let q = atom(&mut session, "q");
        session.assert(q, None).unwrap();
        let next = checked_assumptions(&mut session, &[]);
        let (control, calls) = rebind_tick_control(None);
        assert!(matches!(
            search.into_rebound_controlled(&session, &next, generous(), &control),
            Err(ProducerFailure::Invalid(ReplayError::ChangedEnvironment))
        ));
        assert!(calls.get() > 0);
        control.begin_step().unwrap();
        let mut fresh =
            Search::new_controlled_after_rebind_rejection(&next, &[], generous(), &control)
                .unwrap();
        assert!(matches!(fresh.run(), Ok(SearchOutcome::Candidate(_))));
        assert!(control.steps() > 1);
        assert!(matches!(
            Search::new_controlled(&next, &[], generous(), &control),
            Err(ProducerFailure::Invalid(
                SearchError::ControlAlreadyConfigured
            ))
        ));

        let token = CancellationToken::new();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        });
        token.cancel();
        let old = checked_assumptions(&mut session, &[p]);
        let search = Search::new(&old, &[], generous()).unwrap();
        assert!(matches!(
            search.into_rebound_controlled(&session, &next, generous(), &stopped),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert!(matches!(
            Search::new_controlled_after_rebind_rejection(&next, &[], generous(), &stopped),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert_eq!(stopped.steps(), 0);
    }

    #[test]
    fn controlled_rebind_stop_after_backtrack_discards_worker() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..48)
            .map(|index| atom(&mut session, &format!("trail{index}")))
            .collect();
        let root = session.construct(Operator::Or, &atoms).unwrap();
        session.assert(root, None).unwrap();
        let old = checked_assumptions(&mut session, &[atoms[0]]);
        let next = checked_assumptions(&mut session, &[]);
        let (baseline, calls) = rebind_tick_control(None);
        Search::new(&old, &[], generous())
            .unwrap()
            .into_rebound_controlled(&session, &next, generous(), &baseline)
            .unwrap();
        let stop_at = calls.get() + 8;

        let make_trail = || {
            let mut search = Search::new(&old, &[], generous()).unwrap();
            search.kernel.new_level();
            for &term in &atoms {
                search
                    .kernel
                    .assign_decision(old.encoding().term_literal(term).unwrap())
                    .unwrap();
            }
            search
        };
        let (control, calls) = rebind_tick_control(Some(stop_at));
        let (discarded, error) = make_trail()
            .into_rebound_inner(&session, &next, generous(), &control)
            .err()
            .expect("backtrack must stop");
        assert_eq!(error, ReplayError::Stopped(StopReason::TimedOut));
        assert_eq!(calls.get(), stop_at);
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            discarded.kernel.trail_len()
        }))
        .is_err());

        let (control, _) = rebind_tick_control(Some(stop_at));
        assert!(matches!(
            make_trail().into_rebound_controlled(&session, &next, generous(), &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        let mut fresh = Search::new(&next, &[], generous()).unwrap();
        assert!(matches!(fresh.run(), Ok(SearchOutcome::Candidate(_))));
    }

    #[test]
    fn controlled_rebind_stop_in_receiving_prefix_discards_mutated_worker() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..64)
            .map(|index| atom(&mut session, &format!("prefix{index}")))
            .collect();
        for &term in &atoms {
            session.assert(term, None).unwrap();
        }
        let old = checked_assumptions(&mut session, &[atoms[0]]);
        let next = checked_assumptions(&mut session, &[]);
        let (baseline, calls) = rebind_tick_control(None);
        Search::new(&old, &[], generous())
            .unwrap()
            .into_rebound_controlled(&session, &next, generous(), &baseline)
            .unwrap();
        let stop_at = calls.get() - next.encoding().assertions().len() / 2;
        let (control, _) = rebind_tick_control(Some(stop_at));
        let (mutated, error) = Search::new(&old, &[], generous())
            .unwrap()
            .into_rebound_inner(&session, &next, generous(), &control)
            .err()
            .expect("prefix must stop");
        assert_eq!(error, ReplayError::Stopped(StopReason::TimedOut));
        assert!(mutated.kernel.identity().same_capture(&next));
        drop(mutated);
        let (control, _) = rebind_tick_control(Some(stop_at));
        assert!(matches!(
            Search::new(&old, &[], generous())
                .unwrap()
                .into_rebound_controlled(&session, &next, generous(), &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
    }

    fn theory_session() -> Session {
        if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        }
    }

    fn constant(session: &mut Session, name: &str, sort: crate::term::Sort) -> Term {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn equality(session: &mut Session, left: Term, right: Term) -> Term {
        session.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn finite_ground_uf_oracle() -> [bool; 3] {
        let mut exists = [false; 3];
        for domain in 1usize..=4 {
            for mut function in 0..domain.pow(domain as u32) {
                let values: Vec<_> = (0..domain)
                    .map(|_| {
                        let value = function % domain;
                        function /= domain;
                        value
                    })
                    .collect();
                for predicate in 0..(1usize << domain) {
                    for a in 0..domain {
                        for b in 0..domain {
                            let pa = predicate & (1 << a) != 0;
                            let pb = predicate & (1 << b) != 0;
                            exists[0] |= a == b && values[a] != values[b];
                            exists[1] |= a == b && pa && !pb;
                            for q in [false, true] {
                                exists[2] |= (q || pa && a == b) && !pb;
                            }
                        }
                    }
                }
            }
        }
        exists
    }

    #[test]
    fn alternating_search_refutes_congruent_distinct_and_checks_certificate() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let distinct = session.construct(Operator::Distinct, &[fa, fb]).unwrap();
        session.assert(ab, None).unwrap();
        session.assert(distinct, None).unwrap();
        let checked = checked_existing(&mut session);
        for reduction_enabled in [false, true] {
            let mut search = Search::new(&checked, &[], generous()).unwrap();
            search.restart_quota = 1;
            search.reduction_enabled = reduction_enabled;
            let outcome = search.run_theory().unwrap();
            assert_eq!(
                matches!(outcome, SearchOutcome::Candidate(_)),
                finite_ground_uf_oracle()[0]
            );
            let SearchOutcome::ConditionalConflict(certificate) = outcome else {
                panic!("congruent distinct terms must conflict under selectors");
            };
            crate::conflict::check_final_assumption(
                search.kernel(),
                &checked,
                &certificate,
                #[cfg(feature = "proofs")]
                search.proof_store(),
            )
            .unwrap();
            assert!(search.conflicts > 0);
            #[cfg(feature = "proofs")]
            certificate.owned().unwrap().check_original_unsat().unwrap();
        }
    }

    #[test]
    fn alternating_search_refutes_boolean_uf_conflict() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        let ab = equality(&mut session, a, b);
        for root in [pa, not_pb, ab] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let outcome = search.run_theory().unwrap();
        assert_eq!(
            matches!(outcome, SearchOutcome::Candidate(_)),
            finite_ground_uf_oracle()[1]
        );
        let SearchOutcome::ConditionalConflict(certificate) = outcome else {
            panic!("equal Boolean applications must agree under selectors");
        };
        crate::conflict::check_final_assumption(
            search.kernel(),
            &checked,
            &certificate,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .unwrap();
    }

    #[test]
    fn owned_candidate_survives_search_and_covers_typed_reachable_terms() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let g = session.declare("g", &[sort], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let h = session.declare("h", &[session.bool_sort()], sort).unwrap();
        let ga = session.apply(g, &[a]).unwrap();
        let gb = session.apply(g, &[b]).unwrap();
        let fga = session.apply(f, &[ga]).unwrap();
        let fgb = session.apply(f, &[gb]).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let q = atom(&mut session, "q");
        let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
        let hpa = session.apply(h, &[pa]).unwrap();
        let htrue = session.apply(h, &[truth]).unwrap();
        let not_pa = session.construct(Operator::Not, &[pa]).unwrap();
        let selected_then = session.construct(Operator::Ite, &[pa, fga, c]).unwrap();
        let selected_else = session.construct(Operator::Ite, &[not_pa, fga, c]).unwrap();
        let ab = equality(&mut session, a, b);
        let fg_equal = equality(&mut session, fga, fgb);
        let not_equal = session.construct(Operator::Distinct, &[c, fga]).unwrap();
        let then_equal = equality(&mut session, selected_then, fga);
        let else_equal = equality(&mut session, selected_else, c);
        let h_equal = equality(&mut session, hpa, htrue);
        for root in [
            ab, pa, pb, fg_equal, not_equal, then_equal, else_equal, h_equal,
        ] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_assumptions(&mut session, &[q, q]);
        let preferred = checked.encoding().term_literal(q).unwrap();
        let mut search = Search::new(&checked, &[preferred], generous()).unwrap();
        let SearchOutcome::Candidate(candidate) = search.run_owned_candidate().unwrap() else {
            panic!("compatible ground query must yield an owned candidate");
        };
        let mut reordered = Search::new(&checked, &[], generous()).unwrap();
        let SearchOutcome::Candidate(reordered_candidate) =
            reordered.run_owned_candidate().unwrap()
        else {
            panic!("decision order must retain a compatible candidate");
        };
        for (term, value) in candidate.values() {
            assert_eq!(reordered_candidate.value(term), Some(value));
        }
        drop(reordered);
        drop(search);
        drop(checked);
        drop(session);

        assert_eq!(candidate.value(pa), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(pb), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(q), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(truth), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(not_pa), Some(GroundValue::Bool(false)));
        for (left, right) in [
            (a, b),
            (ga, gb),
            (fga, fgb),
            (hpa, htrue),
            (selected_then, fga),
            (selected_else, c),
        ] {
            assert_eq!(candidate.value(left), candidate.value(right));
        }
        assert_ne!(candidate.value(c), candidate.value(fga));
        for (term, value) in candidate.values() {
            let sort = candidate
                .checked()
                .encoding()
                .snapshot()
                .term(term)
                .unwrap()
                .sort;
            match value {
                GroundValue::Bool(_) => {
                    assert_eq!(sort, candidate.checked().encoding().snapshot().bool_sort())
                }
                GroundValue::Uninterpreted(class) => assert_eq!(sort, class.sort),
            }
        }
        assert!(candidate.value(ab).is_some());
        assert!(candidate.value(not_equal).is_some());
        assert!(candidate.value(then_equal).is_some());
        assert!(candidate.value(else_equal).is_some());
        assert!(candidate.value(h_equal).is_some());
        for assertion in candidate.checked().encoding().assertions() {
            assert_eq!(
                candidate.assignment()[&assertion.selector.variable],
                !assertion.selector.negated
            );
        }
        for assumption in candidate.checked().encoding().assumptions() {
            assert_eq!(
                candidate.assignment()[&assumption.literal.variable],
                !assumption.literal.negated
            );
        }
    }

    #[test]
    fn owned_candidate_rejects_unexplained_closure_valuation_mismatch() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        for root in [ab, pa, pb] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let ab_literal = checked.encoding().term_literal(ab).unwrap();
        let pa_literal = checked.encoding().term_literal(pa).unwrap();
        let pb_variable = checked.encoding().term_literal(pb).unwrap().variable;
        let selector = checked.encoding().assertions()[0].selector;
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let mut examined = false;
        let outcome = search
            .run_theory_with(|candidate, trail, _| {
                let mut assignment = candidate.assignment().clone();
                assignment.insert(pb_variable, false);
                let corrupt = Candidate { assignment };
                assert!(matches!(
                    check_owned_candidate(&checked, &corrupt, trail),
                    Err(TheorySearchError::UnexplainedFinalMismatch)
                ));
                let mut shorter_kernel = SatKernel::new(&checked);
                let mut shorter_trail =
                    TheoryTrail::new(Arc::clone(&checked), &shorter_kernel).unwrap();
                for literal in [ab_literal, pa_literal] {
                    shorter_kernel.new_level();
                    shorter_trail.sync_levels(&shorter_kernel).unwrap();
                    shorter_kernel.assign_decision(literal).unwrap();
                    let event = *shorter_kernel.trail().last().unwrap();
                    shorter_trail.on_assignment(&shorter_kernel, event).unwrap();
                }
                assert!(matches!(
                    check_owned_candidate(&checked, &corrupt, &shorter_trail),
                    Ok(FinalCandidateCheck::Refine(_))
                ));
                let mut assignment = candidate.assignment().clone();
                assignment.insert(selector.variable, selector.negated);
                let corrupt = Candidate { assignment };
                assert!(matches!(
                    check_owned_candidate(&checked, &corrupt, trail),
                    Err(TheorySearchError::UnexplainedFinalMismatch)
                ));
                examined = true;
                Ok(None)
            })
            .unwrap();
        assert!(examined);
        assert!(matches!(outcome, SearchOutcome::Candidate(_)));
    }

    #[test]
    fn owned_search_matches_complete_small_ground_interpretations() {
        let mut oracle = [false; 3];
        for domain in 1usize..=2 {
            for a in 0..domain {
                for b in 0..domain {
                    for predicate in 0..(1usize << domain) {
                        let pa = predicate & (1 << a) != 0;
                        let pb = predicate & (1 << b) != 0;
                        oracle[0] |= a == b && pa && !pb;
                    }
                }
            }
        }
        for domain in 1usize..=3 {
            for a in 0..domain {
                for b in 0..domain {
                    for c in 0..domain {
                        oracle[1] |= a != b && a != c && b != c;
                    }
                }
            }
            for a in 0..domain {
                for predicate in 0..(1usize << domain) {
                    let pa = predicate & (1 << a) != 0;
                    for false_row in 0..domain {
                        for true_row in 0..domain {
                            let selected = if pa { true_row } else { false_row };
                            oracle[2] |= pa && selected != true_row;
                        }
                    }
                }
            }
        }
        assert_eq!(oracle, [false, true, false]);

        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        let ab = equality(&mut session, a, b);
        for root in [ab, pa, not_pb] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let outcome = search.run_owned_candidate().unwrap();
        assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), oracle[0]);
        assert!(matches!(outcome, SearchOutcome::ConditionalConflict(_)));

        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let distinct = session.construct(Operator::Distinct, &[a, b, c]).unwrap();
        let checked = self::checked(&mut session, distinct);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let outcome = search.run_owned_candidate().unwrap();
        assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), oracle[1]);

        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let h = session.declare("h", &[session.bool_sort()], sort).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
        let hpa = session.apply(h, &[pa]).unwrap();
        let htrue = session.apply(h, &[truth]).unwrap();
        let distinct = session
            .construct(Operator::Distinct, &[hpa, htrue])
            .unwrap();
        for root in [pa, distinct] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let outcome = search.run_owned_candidate().unwrap();
        assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), oracle[2]);
        assert!(matches!(outcome, SearchOutcome::ConditionalConflict(_)));
    }

    #[test]
    fn alternating_search_backtracks_to_drained_provisional_candidate() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let pa_decl = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(pa_decl, &[a]).unwrap();
        let pb = session.apply(pa_decl, &[b]).unwrap();
        let q = atom(&mut session, "q");
        let ab = equality(&mut session, a, b);
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        for terms in [[pa, q], [ab, q]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        session.assert(not_pb, None).unwrap();
        let checked = checked_existing(&mut session);
        let order = [pa, ab].map(|term| checked.encoding().term_literal(term).unwrap());
        for reduction_enabled in [false, true] {
            let mut search = Search::new(&checked, &order, generous()).unwrap();
            search.restart_quota = 1;
            search.reduction_enabled = reduction_enabled;
            let outcome = search.run_theory().unwrap();
            assert_eq!(
                matches!(outcome, SearchOutcome::Candidate(_)),
                finite_ground_uf_oracle()[2]
            );
            let SearchOutcome::Candidate(candidate) = outcome else {
                panic!("the alternate Boolean branch must be satisfiable");
            };
            assert!(search.conflicts > 0);
            assert!(!search.jumps.is_empty());
            assert_eq!(
                candidate.value(checked.encoding().term_literal(q).unwrap().variable),
                Some(true)
            );
            assert!(search.kernel().trail().iter().all(|event| {
                event.reason.is_none() || search.kernel().reason_for(event.occurrence).is_ok()
            }));
        }
    }

    #[test]
    fn retained_theory_and_learned_descendant_reach_later_query() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let q = atom(&mut session, "q");
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let gate = atom(&mut session, "gate");
        let not_gate = session.construct(Operator::Not, &[gate]).unwrap();
        let guarded_not_q = session.construct(Operator::Or, &[not_gate, not_q]).unwrap();
        let ab = equality(&mut session, a, b);
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        for terms in [[pa, q], [ab, q]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        session.assert(not_pb, None).unwrap();
        session.assert(guarded_not_q, None).unwrap();
        let strong = checked_assumptions(&mut session, &[gate]);
        let order = [pa, ab].map(|term| strong.encoding().term_literal(term).unwrap());
        let mut search = Search::new(&strong, &order, generous()).unwrap();
        let first = search.run_theory().unwrap();
        assert!(matches!(first, SearchOutcome::ConditionalConflict(_)));
        let old_theory = search.kernel.retained_theory_clauses();
        assert_eq!(old_theory.len(), 1);
        assert_eq!(search.learned.len(), 1);
        let learned_id = search.learned[0];
        let old_learned = search.kernel.retain_clause(learned_id).unwrap();
        let source_id = SatClauseId::Source(strong.encoding().clauses()[0].id);
        let old_source = search.kernel.retain_clause(source_id).unwrap();
        let old_q_literal = strong.encoding().term_literal(q).unwrap();
        let old_occurrences: HashSet<_> = search
            .kernel
            .trail()
            .iter()
            .map(|event| event.occurrence)
            .collect();
        #[cfg(feature = "proofs")]
        let old_proof = search
            .proof_store()
            .unwrap()
            .retain_checked(&old_learned, &strong)
            .unwrap();
        #[cfg(feature = "proofs")]
        assert!(old_proof
            .theory_ancestors()
            .iter()
            .any(|theory| { Arc::ptr_eq(theory, old_theory[0].checked_theory().unwrap()) }));
        let weaker = checked_assumptions(&mut session, &[]);
        let mut search = search
            .into_rebound(&session, &weaker, generous())
            .unwrap_or_else(|(_, error)| panic!("rebound: {error:?}"));
        drop(strong);
        let imported_theory = search.kernel.retain_clause(old_theory[0].id()).unwrap();
        assert!(imported_theory.transported_to(&weaker));
        assert!(Arc::ptr_eq(
            imported_theory.checked_theory().unwrap(),
            old_theory[0].checked_theory().unwrap()
        ));
        assert!(search
            .kernel
            .retain_clause(learned_id)
            .unwrap()
            .same_origin(&old_learned));
        assert!(search
            .kernel
            .retain_clause(source_id)
            .unwrap()
            .same_origin(&old_source));
        assert_eq!(weaker.encoding().term_literal(q), Some(old_q_literal));
        let second = search.run_theory().unwrap();
        let SearchOutcome::Candidate(candidate) = second else {
            panic!("weaker query must be satisfiable");
        };
        assert_eq!(
            candidate.value(weaker.encoding().term_literal(q).unwrap().variable),
            Some(true)
        );
        let receiving_trail = search.kernel.trail();
        let receiving_reason = receiving_trail
            .iter()
            .find(|event| event.reason == Some(learned_id))
            .expect("old learned clause must cause a receiving assignment");
        assert!(!old_occurrences.contains(&receiving_reason.occurrence));
        let antecedent = search
            .kernel
            .reason_for(receiving_reason.occurrence)
            .unwrap()
            .unwrap();
        assert_eq!(antecedent.clause, learned_id);
        let receiving_index = receiving_trail
            .iter()
            .position(|event| event.occurrence == receiving_reason.occurrence)
            .unwrap();
        for cause in antecedent.earlier_false {
            assert!(receiving_trail[..receiving_index]
                .iter()
                .any(|event| event.occurrence == cause));
        }
        #[cfg(feature = "proofs")]
        assert!(old_proof
            .check(old_theory[0].checked_theory().unwrap().evidence().checked())
            .is_ok());
        let mut fresh = Search::new(&weaker, &order, generous()).unwrap();
        assert!(matches!(
            fresh.run_theory(),
            Ok(SearchOutcome::Candidate(_))
        ));
        assert!(search.conflicts < fresh.conflicts);
        assert!(search.steps < fresh.steps);

        let third = checked_assumptions(&mut session, &[]);
        let mut search = search
            .into_rebound(&session, &third, generous())
            .unwrap_or_else(|(_, error)| panic!("third rebound: {error:?}"));
        assert!(search
            .kernel
            .retain_clause(old_theory[0].id())
            .unwrap()
            .transported_to(&third));
        assert!(matches!(
            search.run_theory(),
            Ok(SearchOutcome::Candidate(_))
        ));

        let added = atom(&mut session, "added");
        session.assert(added, None).unwrap();
        let changed = checked_assumptions(&mut session, &[]);
        let old_capture = search.checked_arc();
        let old_trail = search.kernel.trail();
        let (search, error) = match search.into_rebound(&session, &changed, generous()) {
            Ok(_) => panic!("changed source must rebuild"),
            Err(failure) => failure,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(Arc::ptr_eq(&search.checked_arc(), &old_capture));
        assert_eq!(search.kernel.trail(), old_trail);
        let mut rebuilt = Search::new(&changed, &order, generous()).unwrap();
        assert!(matches!(
            rebuilt.run_theory(),
            Ok(SearchOutcome::Candidate(_))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn retained_theory_chain_checks_later_original_root_after_teardown() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let q = atom(&mut session, "q");
        let ab = equality(&mut session, a, b);
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        for terms in [[pa, q], [ab, q]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        session.assert(not_pb, None).unwrap();
        session.assert(not_q, None).unwrap();
        let gate = atom(&mut session, "gate");
        let not_gate = session.construct(Operator::Not, &[gate]).unwrap();
        let tautology = session.construct(Operator::Or, &[gate, not_gate]).unwrap();
        session.assert(tautology, None).unwrap();
        let strong = checked_assumptions(&mut session, &[gate]);
        let order = [pa, ab].map(|term| strong.encoding().term_literal(term).unwrap());
        let mut search = Search::new(&strong, &order, generous()).unwrap();
        let first = search.run_theory().unwrap();
        assert!(matches!(first, SearchOutcome::ConditionalConflict(_)));
        let old_theory = search.kernel.retained_theory_clauses();
        assert_eq!(old_theory.len(), 1);
        assert_eq!(search.learned.len(), 1);
        let learned_id = search.learned[0];
        let old_learned = search.kernel.retain_clause(learned_id).unwrap();
        let old_proof = search
            .proof_store()
            .unwrap()
            .retain_checked(&old_learned, &strong)
            .unwrap();
        assert!(old_proof
            .theory_ancestors()
            .iter()
            .any(|theory| { Arc::ptr_eq(theory, old_theory[0].checked_theory().unwrap()) }));
        let old_occurrences: HashSet<_> = search
            .kernel
            .trail()
            .iter()
            .map(|event| event.occurrence)
            .collect();
        let weaker = checked_assumptions(&mut session, &[]);
        let mut search = search
            .into_rebound(&session, &weaker, generous())
            .unwrap_or_else(|(_, error)| panic!("rebound: {error:?}"));
        drop(strong);
        let second = search.run_theory().unwrap();
        let SearchOutcome::ConditionalConflict(refutation) = second else {
            panic!("later original conflict expected");
        };
        let crate::conflict::FinalDerivation::ReasonChain(chain) = &refutation.derivation else {
            panic!("later conflict must use a reason chain");
        };
        assert!(
            chain.start.id() == learned_id
                || chain
                    .reasons
                    .iter()
                    .any(|reason| reason.clause.id() == learned_id)
        );
        assert!(search.kernel.trail().iter().any(|event| {
            event.reason == Some(learned_id) && !old_occurrences.contains(&event.occurrence)
        }));
        let owned = refutation.owned().unwrap().clone();
        drop(search);
        drop(old_theory);
        drop(old_learned);
        drop(old_proof);
        let proof = owned.check_original_unsat().unwrap();
        assert!(!proof.used_assertions().is_empty());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn third_query_transports_new_theory_with_older_theory_ancestor() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let d = constant(&mut session, "d", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let q = session.apply(p, &[c]).unwrap();
        let r = session.apply(p, &[d]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        let gate = atom(&mut session, "gate");
        let not_gate = session.construct(Operator::Not, &[gate]).unwrap();
        let guarded_not_q = session.construct(Operator::Or, &[not_gate, not_q]).unwrap();
        let ab = equality(&mut session, a, b);
        let cd = equality(&mut session, c, d);
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        for terms in [[pa, q], [ab, q]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        session.assert(not_pb, None).unwrap();
        session.assert(guarded_not_q, None).unwrap();
        session.assert(cd, None).unwrap();
        let mention_r = session.construct(Operator::Or, &[r, not_r]).unwrap();
        session.assert(mention_r, None).unwrap();
        let strong = checked_assumptions(&mut session, &[gate]);
        let order = [pa, ab].map(|term| strong.encoding().term_literal(term).unwrap());
        let mut search = Search::new(
            &strong,
            &order,
            SearchLimits {
                steps: 8,
                conflicts: 1000,
            },
        )
        .unwrap();
        assert!(matches!(
            search.run_theory().unwrap(),
            SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
        ));
        let old_theory = search.kernel.retained_theory_clauses();
        assert_eq!(old_theory.len(), 2);
        let old_learned = search.learned[0];
        let old_learned_clause = search.kernel.retain_clause(old_learned).unwrap();
        let old_learned_proof = search
            .proof_store()
            .unwrap()
            .retain_checked(&old_learned_clause, &strong)
            .unwrap();
        let old_ancestors = old_learned_proof.theory_ancestors();
        assert!(old_ancestors.iter().any(|ancestor| old_theory
            .iter()
            .any(|clause| { Arc::ptr_eq(ancestor, clause.checked_theory().unwrap()) })));

        let second = checked_assumptions(&mut session, &[]);
        let second_control = CheckControl::new(&CheckLimits::default());
        let mut controlled = search
            .into_rebound_controlled(&session, &second, generous(), &second_control)
            .unwrap_or_else(|error| panic!("second rebound: {error:?}"));
        assert!(matches!(
            controlled.run_theory(),
            Ok(SearchOutcome::Candidate(_))
        ));
        let search = controlled.into_search().unwrap();
        let q_literal = second.encoding().term_literal(q).unwrap();
        assert!(search
            .kernel
            .trail()
            .iter()
            .any(|event| { event.literal == q_literal && event.reason == Some(old_learned) }));
        let (b_clause, b_proof) = search
            .kernel
            .retained_theory_clauses()
            .into_iter()
            .filter(|clause| {
                std::ptr::eq(
                    clause.checked_theory().unwrap().evidence().checked(),
                    &*second,
                )
            })
            .find_map(|clause| {
                let theory = clause.checked_theory().unwrap();
                let uses_learned = theory.evidence().premises().iter().any(|premise| {
                    premise
                        .reason()
                        .is_some_and(|reason| reason.id() == old_learned)
                });
                let proof = search
                    .proof_store()
                    .unwrap()
                    .retain_checked(&clause, &second)
                    .ok()?;
                uses_learned.then_some((clause, proof))
            })
            .expect("second query must derive a theorem from the old learned reason");
        assert!(b_proof
            .theory_ancestors()
            .iter()
            .any(|ancestor| { old_ancestors.iter().any(|old| Arc::ptr_eq(ancestor, old)) }));
        assert!(b_proof.theory_ancestors().iter().any(|ancestor| {
            std::ptr::eq(ancestor.evidence().checked(), &*strong)
                && !std::ptr::eq(ancestor.evidence().checked(), &*second)
        }));
        let b_id = b_clause.id();
        let third = checked_assumptions(&mut session, &[]);
        let third_control = CheckControl::new(&CheckLimits::default());
        let mut controlled = search
            .into_rebound_controlled(&session, &third, generous(), &third_control)
            .unwrap_or_else(|error| panic!("third rebound: {error:?}"));
        assert!(matches!(
            controlled.run_theory(),
            Ok(SearchOutcome::Candidate(_))
        ));
        let search = controlled.into_search().unwrap();
        drop(strong);
        drop(second);
        let imported_b = search.kernel.retain_clause(b_id).unwrap();
        assert!(imported_b.transported_to(&third));
        let imported_proof = search
            .proof_store()
            .unwrap()
            .retain_checked(&imported_b, &third)
            .unwrap();
        drop(search);
        drop(old_theory);
        drop(old_ancestors);
        drop(old_learned_proof);
        drop(old_learned_clause);
        drop(b_clause);
        assert_eq!(b_proof.check(&third), Err(ConflictError::InvalidProof));
        drop(b_proof);
        assert!(imported_proof.check(&third).is_ok());
        assert!(!imported_proof.source_ancestors().is_empty());
    }

    #[test]
    fn first_registered_theory_unit_precedes_remaining_root_consequences() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let aa = equality(&mut session, a, a);
        let bb = equality(&mut session, b, b);
        session.assert(aa, None).unwrap();
        session.assert(bb, None).unwrap();
        let checked = checked_existing(&mut session);
        let aa_literal = checked.encoding().term_literal(aa).unwrap();
        let bb_literal = checked.encoding().term_literal(bb).unwrap();
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        search
            .kernel
            .insert_test_clause(SatClauseId::Learned(100), vec![opposite(aa_literal)]);
        assert!(matches!(
            search.run_theory(),
            Err(TheorySearchError::Search(SearchError::Conflict(
                ConflictError::InvalidProof
            )))
        ));
        assert!(search.kernel.current_occurrence(aa_literal).is_some());
        assert!(search.kernel.current_occurrence(bb_literal).is_none());
    }

    #[test]
    fn first_theory_unit_conflict_retires_pending_consequence() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let r = session.declare("r", &[sort], session.bool_sort()).unwrap();
        let h = session.declare("h", &[session.bool_sort()], sort).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ra = session.apply(r, &[a]).unwrap();
        let rb = session.apply(r, &[b]).unwrap();
        let not_pa = session.construct(Operator::Not, &[pa]).unwrap();
        let false_term = session.bool_const(false).unwrap();
        let h_not_pa = session.apply(h, &[not_pa]).unwrap();
        let h_false = session.apply(h, &[false_term]).unwrap();
        let distinct = session
            .construct(Operator::Distinct, &[h_not_pa, h_false])
            .unwrap();
        let free = atom(&mut session, "free");
        let disjunction = session.construct(Operator::Or, &[rb, free]).unwrap();
        let ab = equality(&mut session, a, b);
        for root in [distinct, ra, disjunction, pb, ab] {
            session.assert(root, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let pa_literal = checked.encoding().term_literal(pa).unwrap();
        let rb_literal = checked.encoding().term_literal(rb).unwrap();
        let mut search = Search::new(
            &checked,
            &[],
            SearchLimits {
                steps: generous().steps,
                conflicts: 0,
            },
        )
        .unwrap();
        assert!(matches!(
            search.run_theory().unwrap(),
            SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
        ));
        assert!(search.kernel.current_occurrence(pa_literal).is_some());
        assert!(search.kernel.current_occurrence(rb_literal).is_none());
        assert!((1..=64).any(|number| {
            search
                .kernel
                .checked_theory_status(SatClauseId::DelayedTheory(number))
                == Some(crate::sat::ClauseEvaluation::Conflict)
        }));
    }

    #[test]
    fn retained_checked_lemma_reactivates_after_rollback() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let fafb = equality(&mut session, fa, fb);
        session.assert(ab, None).unwrap();
        session.assert(fafb, None).unwrap();
        let checked = checked_existing(&mut session);
        let ab_literal = checked.encoding().term_literal(ab).unwrap();
        let fafb_literal = checked.encoding().term_literal(fafb).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let rank = Search::new(&checked, &[], generous()).unwrap().order.index;
        let mut consumer =
            TheoryConsumer::new(Arc::clone(&checked), &kernel, rank, |_, _, _| Ok(None)).unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}

        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        kernel.assign_decision(ab_literal).unwrap();
        consumer
            .on_assignment(&kernel, *kernel.trail().last().unwrap())
            .unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        let retained = consumer
            .clauses
            .values()
            .copied()
            .find(|&id| {
                kernel.retain_clause(id).is_some_and(|clause| {
                    clause.literals().contains(&opposite(ab_literal))
                        && clause.literals().contains(&fafb_literal)
                })
            })
            .unwrap();
        assert_eq!(
            kernel
                .reason_for(kernel.current_occurrence(fafb_literal).unwrap())
                .unwrap()
                .unwrap()
                .clause,
            retained
        );

        let backtrack = kernel.backtrack_to(0).unwrap();
        consumer.on_backtrack(&kernel, &backtrack).unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        kernel.assign_decision(fafb_literal).unwrap();
        consumer
            .on_assignment(&kernel, *kernel.trail().last().unwrap())
            .unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        kernel.assign_decision(ab_literal).unwrap();
        consumer
            .on_assignment(&kernel, *kernel.trail().last().unwrap())
            .unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        assert_eq!(
            kernel.checked_theory_status(retained),
            Some(crate::sat::ClauseEvaluation::Satisfied)
        );

        let backtrack = kernel.backtrack_to(0).unwrap();
        consumer.on_backtrack(&kernel, &backtrack).unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        kernel.assign_decision(ab_literal).unwrap();
        consumer
            .on_assignment(&kernel, *kernel.trail().last().unwrap())
            .unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        let propagated = kernel.current_occurrence(fafb_literal).unwrap();
        assert_eq!(
            kernel.reason_for(propagated).unwrap().unwrap().clause,
            retained
        );
        assert_eq!(consumer.trail().events(), kernel.trail());
    }

    #[test]
    fn final_refinement_must_make_checked_progress() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let checked = checked(&mut session, p);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(
            search.run_theory_with(|_, _, _| Ok(Some(EqualityUpdate::default()))),
            Err(TheorySearchError::UnexplainedFinalMismatch)
        ));
    }

    #[test]
    fn theory_root_work_respects_step_and_identity_limits() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let aa = equality(&mut session, a, a);
        let checked = self::checked(&mut session, aa);
        let mut bounded = Search::new(
            &checked,
            &[],
            SearchLimits {
                steps: 0,
                conflicts: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            bounded.run_theory().unwrap(),
            SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
        ));
        assert_eq!(bounded.kernel.trail_len(), 0);

        let mut exhausted = Search::new(&checked, &[], generous()).unwrap();
        exhausted.kernel.exhaust_occurrences_for_test();
        assert!(matches!(
            exhausted.run_theory().unwrap(),
            SearchOutcome::Incomplete(IncompleteReason::IdentityExhausted)
        ));
        assert_eq!(exhausted.kernel.trail_len(), 0);
    }

    #[test]
    fn theory_driver_matches_sat_trace_with_restart_and_dummy_levels() {
        let mut session = theory_session();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        let checked = checked_assumptions(&mut session, &[p, p, q]);
        let r_literal = checked.encoding().term_literal(r).unwrap();
        let mut sat = Search::new(&checked, &[r_literal], generous()).unwrap();
        let mut theory = Search::new(&checked, &[r_literal], generous()).unwrap();
        sat.restart_quota = 1;
        theory.restart_quota = 1;
        let SearchOutcome::ConditionalConflict(_) = sat.run().unwrap() else {
            panic!("SAT baseline must be conditionally inconsistent");
        };
        let SearchOutcome::ConditionalConflict(certificate) = theory.run_theory().unwrap() else {
            panic!("theory driver must retain the SAT baseline result");
        };
        crate::conflict::check_final_assumption(
            theory.kernel(),
            &checked,
            &certificate,
            #[cfg(feature = "proofs")]
            theory.proof_store(),
        )
        .unwrap();
        assert_eq!(theory.decision_trace, sat.decision_trace);
        assert_eq!(theory.restart_trace, sat.restart_trace);
        assert_eq!(theory.jumps, sat.jumps);
        assert_eq!(theory.marked_rootless_levels, sat.marked_rootless_levels);
        assert_eq!(theory.restarts, 1);
        assert!(!theory.marked_rootless_levels.is_empty());
    }

    #[test]
    fn foreign_refinement_and_unsupported_atom_are_internal_errors() {
        let mut foreign_session = Session::new();
        let sort = foreign_session.declare_sort("U").unwrap();
        let a = constant(&mut foreign_session, "a", sort);
        let aa = equality(&mut foreign_session, a, a);
        let foreign = checked(&mut foreign_session, aa);
        let foreign_kernel = SatKernel::new(&foreign);
        let foreign_trail = TheoryTrail::new(Arc::clone(&foreign), &foreign_kernel).unwrap();

        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let checked = checked(&mut session, p);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(
            search.run_theory_with(|_, _, _| Ok(Some(foreign_trail.discover()))),
            Err(TheorySearchError::Producer(ProducerError::Evidence(
                crate::theory_check::EvidenceError::WrongCapture
            )))
        ));

        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let aa = equality(&mut session, a, a);
        let checked = self::checked(&mut session, aa);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let root = TheoryTrail::new(Arc::clone(&checked), search.kernel())
            .unwrap()
            .discover();
        assert!(matches!(
            search.run_theory_with(|_, _, kernel| {
                let mut update = root.clone();
                let evidence = &mut update.consequences[0].evidence;
                let mut events = evidence.prefix.events().to_vec();
                let mut wrong = kernel.trail()[0];
                wrong.level += 1;
                events.push(wrong);
                evidence.prefix = Arc::new(evidence.prefix.with_events(events));
                Ok(Some(update))
            }),
            Err(TheorySearchError::Producer(ProducerError::Evidence(
                crate::theory_check::EvidenceError::WrongPrefix
            )))
        ));

        let mut session = Session::new();
        let sort = session.declare_sort("V").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let predicate = session
            .declare("predicate", &[sort], session.bool_sort())
            .unwrap();
        let pa = session.apply(predicate, &[a]).unwrap();
        let pb = session.apply(predicate, &[b]).unwrap();
        session.assert(pa, None).unwrap();
        session.assert(pb, None).unwrap();
        let checked = checked_existing(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let unsupported = TheoryAtom::Equality(a, b);
        assert!(!checked.encoding().theory_atoms().contains(&unsupported));
        search.kernel.insert_test_clause(
            SatClauseId::Learned(100),
            vec![Literal {
                variable: Variable::Theory(unsupported),
                negated: false,
            }],
        );
        assert!(matches!(
            search.run_theory(),
            Err(TheorySearchError::Trail(TrailError::UnencodedAtom(atom))) if atom == unsupported
        ));
    }

    #[test]
    fn theory_producer_rejects_nonolder_assignment_reason() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let truth = session.bool_const(true).unwrap();
        let sort = session.declare_sort("U").unwrap();
        let f = session.declare("f", &[session.bool_sort()], sort).unwrap();
        let ftrue = session.apply(f, &[truth]).unwrap();
        let fp = session.apply(f, &[p]).unwrap();
        let target = equality(&mut session, ftrue, fp);
        let disjunction = session.construct(Operator::Or, &[p, q]).unwrap();
        let root = session
            .construct(Operator::And, &[disjunction, target])
            .unwrap();
        let checked = checked(&mut session, root);
        let p = checked.encoding().term_literal(p).unwrap();
        let q = checked.encoding().term_literal(q).unwrap();
        let truth = checked.encoding().term_literal(truth).unwrap();
        let target = checked.encoding().term_literal(target).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let rank = Search::new(&checked, &[], generous()).unwrap().order.index;
        let mut consumer =
            TheoryConsumer::new(Arc::clone(&checked), &kernel, rank, |_, _, _| Ok(None)).unwrap();
        while consumer
            .drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap()
            != TheoryDrive::FixedPoint
        {}
        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        kernel.assign_decision(truth).unwrap();
        let event = *kernel.trail().last().unwrap();
        consumer.on_assignment(&kernel, event).unwrap();
        kernel.new_level();
        consumer.on_level(&kernel, kernel.level()).unwrap();
        let occurrence = kernel.assign_decision(p).unwrap();
        let reason = SatClauseId::Learned(100);
        kernel.insert_test_clause(reason, vec![p, q]);
        kernel.set_reason_for_test(occurrence, reason);
        let event = *kernel.trail().last().unwrap();
        consumer.on_assignment(&kernel, event).unwrap();
        assert!(consumer
            .trail()
            .discover()
            .consequences
            .iter()
            .any(|claim| claim.literal == target));
        assert!(matches!(
            consumer.drain(
                &mut kernel,
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(TheorySearchError::Producer(ProducerError::Evidence(
                crate::theory_check::EvidenceError::InvalidReason
            )))
        ));
    }

    struct Mirror {
        trail: TheoryTrail,
        seen: HashSet<OccurrenceId>,
        assignments: usize,
        backtracks: usize,
        learned: usize,
        dummy_levels: usize,
        pause_on: Option<SatClauseId>,
    }

    impl Mirror {
        fn new(checked: &Arc<CheckedEncoding>, kernel: &SatKernel) -> Self {
            Self {
                trail: TheoryTrail::new(Arc::clone(checked), kernel).unwrap(),
                seen: HashSet::new(),
                assignments: 0,
                backtracks: 0,
                learned: 0,
                dummy_levels: 0,
                pause_on: None,
            }
        }

        fn matches(&self, kernel: &SatKernel) {
            assert_eq!(self.trail.events(), kernel.trail());
            assert_eq!(self.trail.levels(), kernel.level_starts());
            for event in kernel.trail() {
                if event.reason.is_some() {
                    let reason = kernel.reason_for(event.occurrence).unwrap().unwrap();
                    let index = kernel.occurrence_index(event.occurrence).unwrap();
                    assert!(reason
                        .earlier_false
                        .iter()
                        .all(|&prior| kernel.occurrence_index(prior).unwrap() < index));
                }
            }
        }
    }

    impl SearchObserver for Mirror {
        type Error = TrailError;

        fn on_level(&mut self, kernel: &SatKernel, _: usize) -> Result<(), Self::Error> {
            self.trail.sync_levels(kernel)?;
            self.matches(kernel);
            if self
                .trail
                .levels()
                .last()
                .is_some_and(|&start| start == self.trail.events().len())
            {
                self.dummy_levels += 1;
            }
            Ok(())
        }

        fn on_assignment(
            &mut self,
            kernel: &SatKernel,
            event: AssignmentEvent,
        ) -> Result<Observation, Self::Error> {
            assert!(self.seen.insert(event.occurrence));
            self.trail.on_assignment(kernel, event)?;
            self.assignments += 1;
            self.matches(kernel);
            if self.pause_on.is_some() && self.pause_on == event.reason {
                self.pause_on = None;
                Ok(Observation::Pause)
            } else {
                Ok(Observation::Continue)
            }
        }

        fn on_backtrack(
            &mut self,
            kernel: &SatKernel,
            event: &BacktrackEvent,
        ) -> Result<Observation, Self::Error> {
            self.trail.on_backtrack(kernel, event)?;
            for removed in &event.removed {
                assert_eq!(kernel.occurrence_index(removed.occurrence), None);
            }
            self.backtracks += 1;
            self.matches(kernel);
            Ok(Observation::Continue)
        }

        fn on_learned(
            &mut self,
            kernel: &SatKernel,
            event: &LearnedEvent,
        ) -> Result<Observation, Self::Error> {
            let before_events = self.trail.events().to_vec();
            let before_levels = self.trail.levels().to_vec();
            let mut malformed = event.clone();
            malformed.id = SatClauseId::Learned(0);
            assert!(matches!(
                self.trail.on_learned(kernel, &malformed),
                Err(TrailError::InvalidBacktrack)
            ));
            assert_eq!(self.trail.events(), before_events);
            assert_eq!(self.trail.levels(), before_levels);
            if !event.backtrack.removed.is_empty() {
                let mut malformed = event.clone();
                malformed.backtrack.removed.pop();
                assert!(matches!(
                    self.trail.on_learned(kernel, &malformed),
                    Err(TrailError::InvalidBacktrack)
                ));
                assert_eq!(self.trail.events(), before_events);
                assert_eq!(self.trail.levels(), before_levels);
            }
            let (survivor, uip) = self.trail.on_learned(kernel, event)?;
            assert!(survivor.consequences.iter().all(|consequence| consequence
                .evidence
                .prefix
                .events()
                .len()
                + 1
                == kernel.trail_len()));
            assert!(uip.consequences.iter().all(|consequence| {
                consequence.evidence.prefix.events().len() == kernel.trail_len()
            }));
            for removed in &event.backtrack.removed {
                assert_eq!(kernel.occurrence_index(removed.occurrence), None);
            }
            assert!(self.seen.insert(event.occurrence));
            self.learned += 1;
            self.matches(kernel);
            Ok(Observation::Continue)
        }
    }

    #[test]
    fn observed_search_mirrors_assumptions_learning_and_restart() {
        let mut session = if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let clause = session.construct(Operator::Or, &terms).unwrap();
            session.assert(clause, None).unwrap();
        }
        let checked = checked_assumptions(&mut session, &[p, p, q]);
        let r_literal = checked.encoding().term_literal(r).unwrap();
        let mut search = Search::new(&checked, &[r_literal], generous()).unwrap();
        search.restart_quota = 1;
        let mut mirror = Mirror::new(&checked, search.kernel());
        assert!(matches!(
            search.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::ConditionalConflict(_))
        ));
        mirror.matches(search.kernel());
        assert!(mirror.assignments > 0);
        assert!(mirror.learned > 0);
        assert!(mirror.backtracks > 0);
        assert!(mirror.dummy_levels > 0);
        assert_eq!(search.restarts, 1);
        assert_eq!(search.marked_rootless_levels.len(), 1);
        #[cfg(feature = "proofs")]
        for &id in &search.learned {
            let clause = search.kernel.retain_clause(id).unwrap();
            search
                .proof_store()
                .unwrap()
                .retain_checked(&clause, &checked)
                .unwrap();
        }
    }

    #[test]
    fn failed_decision_retires_observed_empty_level() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let checked = checked(&mut session, p);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let mut mirror = Mirror::new(&checked, search.kernel());
        search.kernel.exhaust_occurrences_for_test();
        assert!(matches!(
            search.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::Incomplete(
                IncompleteReason::IdentityExhausted
            ))
        ));
        mirror.matches(search.kernel());
        assert_eq!(search.kernel.level(), 0);
        assert!(mirror.backtracks > 0);
    }

    #[test]
    fn observed_search_resumes_same_watch_bucket_without_duplicate_events() {
        let mut session = Session::new();
        let x = atom(&mut session, "x");
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let root = session.construct(Operator::Or, &[x, a, b]).unwrap();
        let checked = checked(&mut session, root);
        let [x, a, b] = [x, a, b].map(|term| checked.encoding().term_literal(term).unwrap());
        let mut search = Search::new(&checked, &[x], generous()).unwrap();
        search
            .kernel
            .insert_test_clause(SatClauseId::Learned(100), vec![opposite(x), a]);
        search
            .kernel
            .insert_test_clause(SatClauseId::Learned(101), vec![opposite(x), b]);
        let mut mirror = Mirror::new(&checked, search.kernel());
        mirror.pause_on = Some(SatClauseId::Learned(101));
        assert!(matches!(
            search.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Paused
        ));
        mirror.matches(search.kernel());
        let b_occurrence = search.kernel.current_occurrence(b).unwrap();
        assert!(search.kernel.current_occurrence(a).is_none());
        assert!(matches!(
            search.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::Candidate(_))
        ));
        mirror.matches(search.kernel());
        assert_eq!(search.kernel.current_occurrence(b), Some(b_occurrence));
        assert!(search.kernel.current_occurrence(a).is_some());
        assert_eq!(
            search.backtrack_to_observed(0, &mut mirror).unwrap(),
            Observation::Continue
        );
        mirror.matches(search.kernel());
        assert_eq!(search.kernel.occurrence_index(b_occurrence), None);
        assert!(matches!(
            search.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::Candidate(_))
        ));
        mirror.matches(search.kernel());
        assert_ne!(search.kernel.current_occurrence(b), Some(b_occurrence));
    }

    #[test]
    fn observed_raw_root_units_reject_original_refutation() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let checked = checked(&mut session, p);
        let p_literal = checked.encoding().term_literal(p).unwrap();
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        search
            .kernel
            .insert_test_clause(SatClauseId::Learned(100), vec![p_literal]);
        search
            .kernel
            .insert_test_clause(SatClauseId::Learned(101), vec![opposite(p_literal)]);
        let mut mirror = Mirror::new(&checked, search.kernel());
        assert!(matches!(
            search.run_observed(&mut mirror),
            Err(ObservedError::Search(SearchError::Conflict(
                ConflictError::InvalidProof
            )))
        ));
        assert_eq!(mirror.assignments, 1);
        mirror.matches(search.kernel());
    }

    fn exhaustive_exists(clauses: &[crate::encoding::Clause]) -> bool {
        let mut variables = Vec::new();
        for clause in clauses {
            for literal in &clause.literals {
                if !variables.contains(&literal.variable) {
                    variables.push(literal.variable);
                }
            }
        }
        (0..(1usize << variables.len())).any(|mask| {
            let assignment: HashMap<_, _> = variables
                .iter()
                .enumerate()
                .map(|(index, &variable)| (variable, mask & (1 << index) != 0))
                .collect();
            clauses.iter().all(|clause| {
                clause
                    .literals
                    .iter()
                    .any(|literal| assignment.get(&literal.variable) == Some(&!literal.negated))
            })
        })
    }

    fn exhaustive_exists_with_cube(checked: &CheckedEncoding) -> bool {
        let mut variables = Vec::new();
        for literal in checked
            .encoding()
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter())
            .chain(
                checked
                    .encoding()
                    .assertions()
                    .iter()
                    .map(|assertion| &assertion.selector),
            )
            .chain(
                checked
                    .encoding()
                    .assumptions()
                    .iter()
                    .map(|assumption| &assumption.literal),
            )
        {
            if !variables.contains(&literal.variable) {
                variables.push(literal.variable);
            }
        }
        let cube: Vec<_> = checked
            .encoding()
            .assertions()
            .iter()
            .map(|assertion| assertion.selector)
            .chain(
                checked
                    .encoding()
                    .assumptions()
                    .iter()
                    .map(|assumption| assumption.literal),
            )
            .collect();
        (0..(1usize << variables.len())).any(|mask| {
            let value = |literal: &Literal| {
                let index = variables
                    .iter()
                    .position(|variable| *variable == literal.variable)
                    .unwrap();
                (mask & (1 << index) != 0) != literal.negated
            };
            checked
                .encoding()
                .clauses()
                .iter()
                .all(|clause| clause.literals.iter().any(&value))
                && cube.iter().all(value)
        })
    }

    #[test]
    fn owned_capture_feeds_theory_after_caller_drops_arc() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        session.assert(p, None).unwrap();
        let checked = checked_existing(&mut session);
        let weak = Arc::downgrade(&checked);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let equal_looking = checked_existing(&mut session);
        assert_eq!(
            checked.encoding().clauses(),
            equal_looking.encoding().clauses()
        );
        assert!(!checked
            .encoding()
            .snapshot()
            .same_capture(equal_looking.encoding().snapshot()));

        drop(checked);
        let retained = search.checked_arc();
        assert!(Arc::ptr_eq(&retained, &weak.upgrade().unwrap()));
        assert!(search.kernel().identity().same_capture(&retained));
        let trail = TheoryTrail::new(retained, search.kernel()).unwrap();
        assert!(search.kernel().identity().same_capture(trail.checked()));
        assert!(matches!(
            TheoryTrail::new(equal_looking, search.kernel()),
            Err(TrailError::WrongCapture)
        ));
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
    }

    #[test]
    fn generated_checked_cnfs_match_exhaustive_oracle() {
        for operator in [Operator::And, Operator::Or, Operator::Xor] {
            let mut session = Session::new();
            let a = atom(&mut session, "a");
            let b = atom(&mut session, "b");
            let root = session.construct(operator, &[a, b]).unwrap();
            let checked = checked(&mut session, root);
            let selector = checked.encoding().assertions()[0].selector;
            let a_lit = checked.encoding().term_literal(a).unwrap();
            let b_lit = checked.encoding().term_literal(b).unwrap();
            assert!(exhaustive_exists(checked.encoding().clauses()));
            for first in [a_lit, opposite(a_lit)] {
                for second in [b_lit, opposite(b_lit)] {
                    let mut search =
                        Search::new(&checked, &[first, second, selector], generous()).unwrap();
                    let SearchOutcome::Candidate(candidate) = search.run().unwrap() else {
                        panic!("unrestricted checked CNF must produce a candidate");
                    };
                    assert_eq!(candidate.assignment().len(), search.order.literals.len());
                    assert!(checked.encoding().clauses().iter().all(|clause| {
                        clause.literals.iter().any(|literal| {
                            candidate.value(literal.variable) == Some(!literal.negated)
                        })
                    }));
                    assert!(search.learned.iter().all(|&id| {
                        search.kernel.retain_clause(id).is_some_and(|clause| {
                            clause.literals().iter().any(|literal| {
                                candidate.value(literal.variable) == Some(!literal.negated)
                            })
                        })
                    }));
                    let mut observed =
                        Search::new(&checked, &[first, second, selector], generous()).unwrap();
                    let mut mirror = Mirror::new(&checked, observed.kernel());
                    let ObservedOutcome::Completed(SearchOutcome::Candidate(observed_candidate)) =
                        observed.run_observed(&mut mirror).unwrap()
                    else {
                        panic!("observed checked CNF must produce a candidate");
                    };
                    mirror.matches(observed.kernel());
                    assert_eq!(observed_candidate.assignment(), candidate.assignment());
                    assert_eq!(observed.learned.len(), search.learned.len());
                }
            }
        }
    }

    #[test]
    fn duplicate_and_opposite_temporary_assumptions_keep_positions() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let not_a = session.construct(Operator::Not, &[a]).unwrap();
        let checked = checked_assumptions(&mut session, &[a, a]);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        let SearchOutcome::Candidate(candidate) = search.run().unwrap() else {
            panic!("duplicate true assumptions must admit a candidate");
        };
        let literal = checked.encoding().term_literal(a).unwrap();
        assert_eq!(candidate.value(literal.variable), Some(true));
        assert_eq!(search.applied.len(), 2);
        assert!(search.applied[0].was_decision);
        assert!(!search.applied[1].was_decision);
        assert_eq!(search.marked_rootless_levels, vec![2]);
        assert_eq!(
            search.applied[0].position.literal,
            search.applied[1].position.literal
        );
        assert_eq!(search.applied[0].decision_level, 1);
        assert_eq!(search.applied[1].decision_level, 2);

        let checked = checked_assumptions(&mut session, &[a, not_a]);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let blocked = search.blocked_assumption().unwrap();
        assert_eq!(blocked.ordinal, 1);
        assert_eq!(blocked.applied.len(), 1);
        assert_eq!(blocked.opposite.occurrence, blocked.applied[0].occurrence);
        assert_eq!(
            blocked.position.literal,
            opposite(blocked.applied[0].position.literal)
        );
        assert!(matches!(
            blocked.position.origin,
            AssumptionOrigin::Temporary { ordinal: 1, .. }
        ));
    }

    #[test]
    fn failed_assumption_respects_conflict_budget() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let not_a = session.construct(Operator::Not, &[a]).unwrap();
        let checked = checked_assumptions(&mut session, &[a, not_a]);
        for limit in [0, 1] {
            let mut search = Search::new(
                &checked,
                &[],
                SearchLimits {
                    steps: generous().steps,
                    conflicts: limit,
                },
            )
            .unwrap();
            let outcome = search.run().unwrap();
            if limit == 0 {
                assert!(matches!(
                    outcome,
                    SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
                ));
            } else {
                assert!(matches!(outcome, SearchOutcome::ConditionalConflict(_)));
            }
            assert_eq!(search.conflicts, limit);
            assert_eq!(search.blocked_assumption().is_some(), limit == 1);
        }
    }

    #[test]
    fn explicit_restart_reapplies_full_prefix_and_markers() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let checked = checked_assumptions(&mut session, &[a, a]);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        let first = search.applied[0].occurrence;
        assert_eq!(search.marked_rootless_levels, vec![2]);
        search.backtrack_to(0).unwrap();
        assert_eq!(search.kernel.level(), 0);
        assert!(search.applied.is_empty());
        assert!(search.marked_rootless_levels.is_empty());
        assert!(search.blocked_assumption().is_none());
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        assert_ne!(search.applied[0].occurrence, first);
        assert_eq!(search.applied[0].decision_level, 1);
        assert_eq!(search.applied[1].decision_level, 2);
        assert_eq!(search.marked_rootless_levels, vec![2]);
    }

    #[test]
    fn checked_cubes_match_exhaustive_satisfiability() {
        for operator in [Operator::And, Operator::Or, Operator::Xor] {
            let mut session = Session::new();
            let a = atom(&mut session, "a");
            let b = atom(&mut session, "b");
            let not_a = session.construct(Operator::Not, &[a]).unwrap();
            let not_b = session.construct(Operator::Not, &[b]).unwrap();
            let root = session.construct(operator, &[a, b]).unwrap();
            session.assert(root, None).unwrap();
            for cube in [
                vec![],
                vec![a],
                vec![not_a],
                vec![a, b],
                vec![a, not_a],
                vec![not_a, not_b],
            ] {
                let checked = checked_assumptions(&mut session, &cube);
                let expected = exhaustive_exists_with_cube(&checked);
                let mut search = Search::new(&checked, &[], generous()).unwrap();
                let outcome = search.run().unwrap();
                assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), expected);
                if !expected {
                    assert!(matches!(outcome, SearchOutcome::ConditionalConflict(_)));
                    assert!(search.blocked_assumption().is_some());
                }
            }
        }
    }

    #[test]
    fn separately_prepared_weaker_query_reuses_kernel_and_retires_old_capture() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let root = session.construct(Operator::Or, &[not_p, not_q]).unwrap();
        session.assert(root, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p, q]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let original_id = search.kernel().identity();
        let original_epoch = strong.encoding().snapshot().mutation_epoch();
        let weaker = checked_assumptions(&mut session, &[p]);
        assert_ne!(
            strong.encoding().snapshot().generation(),
            weaker.encoding().snapshot().generation()
        );
        assert_eq!(
            original_epoch,
            weaker.encoding().snapshot().mutation_epoch()
        );
        assert_eq!(strong.encoding().clauses(), weaker.encoding().clauses());
        let mut search = match search.into_rebound(&session, &weaker, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("compatible weaker query rejected: {error:?}"),
        };
        assert!(search.kernel().identity().same_kernel(&original_id));
        assert!(search.kernel().identity().same_capture(&weaker));
        assert!(!search.kernel().identity().same_capture(&strong));
        assert_eq!(search.kernel().level(), 0);
        assert!(search.applied.is_empty());
        assert!(search.blocked_assumption().is_none());
        assert_eq!(search.steps, 0);
        assert_eq!(search.conflicts, 0);
        let SearchOutcome::Candidate(candidate) = search.run_theory().unwrap() else {
            panic!("weaker checked query must have a complete candidate");
        };
        assert_eq!(
            candidate.value(weaker.encoding().term_literal(p).unwrap().variable),
            Some(true)
        );
        let mut fresh = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(fresh.run().unwrap(), SearchOutcome::Candidate(_)));
    }

    #[test]
    fn rebound_theory_replays_authenticated_roots_and_retires_nonroot_evidence() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let d = constant(&mut session, "d", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let aa = equality(&mut session, a, a);
        let cd = equality(&mut session, c, d);
        let fab = equality(&mut session, fa, fb);
        let not_fab = session.construct(Operator::Not, &[fab]).unwrap();
        let true_term = session.bool_const(true).unwrap();
        let false_term = session.bool_const(false).unwrap();
        let p = atom(&mut session, "p");
        let p_or_false = session.construct(Operator::Or, &[p, false_term]).unwrap();
        let true_or_p = session.construct(Operator::Or, &[true_term, p]).unwrap();
        let q = atom(&mut session, "q");
        let bool_sort = session.bool_sort();
        let h = session.declare("h", &[bool_sort], sort).unwrap();
        let h_true = session.apply(h, &[true_term]).unwrap();
        let h_true_or_p = session.apply(h, &[true_or_p]).unwrap();
        let h_equal = equality(&mut session, h_true, h_true_or_p);
        let h_equal_or_q = session.construct(Operator::Or, &[h_equal, q]).unwrap();
        let later_or = session.construct(Operator::Or, &[true_or_p, q]).unwrap();
        for root in [
            true_term,
            p_or_false,
            true_or_p,
            h_equal_or_q,
            later_or,
            aa,
            ab,
            not_fab,
            cd,
        ] {
            session.assert(root, None).unwrap();
        }
        let strong = checked_assumptions(&mut session, &[p, p]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        let mut old_trail = TheoryTrail::new(Arc::clone(&strong), &search.kernel).unwrap();
        assert!(matches!(search.kernel.propagate(), Propagation::FixedPoint));
        let roots = search.kernel.trail();
        assert!(roots.len() >= 2);
        let mut first_root_consequence = None;
        let h_equal_literal = strong.encoding().term_literal(h_equal).unwrap();
        for (index, &event) in roots.iter().enumerate() {
            assert_eq!(event.level, 0);
            assert!(matches!(event.reason, Some(SatClauseId::Source(_))));
            let update = old_trail.on_assignment(&search.kernel, event).unwrap();
            if first_root_consequence.is_none()
                && update
                    .consequences
                    .iter()
                    .any(|consequence| consequence.literal == h_equal_literal)
            {
                first_root_consequence = Some(index);
            }
        }
        assert!(
            first_root_consequence.is_some_and(|index| index + 1 < roots.len()),
            "root consequence {first_root_consequence:?}, root events {roots:?}"
        );
        search.kernel.new_level();
        old_trail.sync_levels(&search.kernel).unwrap();
        search.kernel.new_level();
        old_trail.sync_levels(&search.kernel).unwrap();
        let ab_literal = strong.encoding().term_literal(ab).unwrap();
        let ab_occurrence = search.kernel.assign_decision(ab_literal).unwrap();
        let ab_event = *search.kernel.trail().last().unwrap();
        old_trail.on_assignment(&search.kernel, ab_event).unwrap();
        let old_update = old_trail.discover();
        assert!(old_update
            .consequences
            .iter()
            .any(|clause| clause.literal.variable
                == strong.encoding().term_literal(fab).unwrap().variable));
        let cd_literal = strong.encoding().term_literal(cd).unwrap();
        search.kernel.new_level();
        old_trail.sync_levels(&search.kernel).unwrap();
        let cd_occurrence = search.kernel.assign_decision(opposite(cd_literal)).unwrap();
        let cd_event = *search.kernel.trail().last().unwrap();
        old_trail.on_assignment(&search.kernel, cd_event).unwrap();
        let original_kernel = search.kernel.identity();
        let weaker = checked_assumptions(&mut session, &[p]);
        let mut search = search
            .into_rebound(&session, &weaker, generous())
            .unwrap_or_else(|(_, error)| panic!("valid root handoff rejected: {error:?}"));
        assert!(search.kernel.identity().same_kernel(&original_kernel));
        assert_eq!(search.kernel.trail(), roots);
        assert_eq!(search.kernel.level(), 0);
        assert_eq!(search.kernel.occurrence_index(ab_occurrence), None);
        assert_eq!(search.kernel.occurrence_index(cd_occurrence), None);
        for (index, root) in roots.iter().enumerate() {
            assert_eq!(search.kernel.occurrence_index(root.occurrence), Some(index));
        }
        assert!(old_update
            .consequences
            .iter()
            .all(|clause| { !clause.evidence.prefix.same_capture(&weaker) }));
        assert!(matches!(
            produce(
                Arc::clone(&weaker),
                search.kernel(),
                &old_update,
                #[cfg(feature = "proofs")]
                search.proof_store(),
            ),
            Err(ProducerError::Evidence(
                crate::theory_check::EvidenceError::WrongCapture
            ))
        ));
        let (replayed, update) =
            TheoryTrail::from_rebound_root(Arc::clone(&weaker), search.kernel(), None).unwrap();
        assert_eq!(replayed.events(), roots);
        assert!(update.conflict.is_none());
        assert!(update.consequences.iter().any(|consequence| {
            consequence.literal == weaker.encoding().term_literal(h_equal).unwrap()
        }));
        assert_eq!(replayed.closure().equivalent(a, b), Ok(false));
        assert_eq!(replayed.closure().equivalent(c, d), Ok(false));
        assert_eq!(replayed.closure().equivalent(h_true, h_true_or_p), Ok(true));

        let mut fresh_root = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(
            fresh_root.kernel.propagate(),
            Propagation::FixedPoint
        ));
        let (fresh_trail, fresh_update) =
            TheoryTrail::from_rebound_root(Arc::clone(&weaker), fresh_root.kernel(), None).unwrap();
        let replayed_semantics = replayed.root_semantics_for_test();
        assert!(!replayed_semantics.truths.is_empty());
        assert!(replayed_semantics.disequalities.is_empty());
        assert_eq!(replayed_semantics, fresh_trail.root_semantics_for_test());
        assert_eq!(fresh_trail.closure().equivalent(a, b), Ok(false));
        assert_eq!(fresh_trail.closure().equivalent(c, d), Ok(false));
        assert_eq!(
            fresh_trail.closure().equivalent(h_true, h_true_or_p),
            Ok(true)
        );
        let replayed_clauses = produce(
            Arc::clone(&weaker),
            search.kernel(),
            &update,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .unwrap();
        let fresh_clauses = produce(
            Arc::clone(&weaker),
            fresh_root.kernel(),
            &fresh_update,
            #[cfg(feature = "proofs")]
            fresh_root.proof_store(),
        )
        .unwrap();
        let bodies = |clauses: &[_]| -> HashSet<Vec<Literal>> {
            clauses
                .iter()
                .map(|clause: &CheckedTheoryClause| clause.body().to_vec())
                .collect()
        };
        assert_eq!(
            bodies(replayed_clauses.consequences()),
            bodies(fresh_clauses.consequences())
        );
        assert_eq!(
            replayed_clauses
                .conflict()
                .map(|clause| clause.body().to_vec()),
            fresh_clauses
                .conflict()
                .map(|clause| clause.body().to_vec())
        );

        let result = search.run_theory().unwrap();
        assert!(matches!(result, SearchOutcome::ConditionalConflict(_)));
        let mut fresh = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(
            fresh.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        for domain in 1usize..=3 {
            for left in 0..domain {
                for right in 0..domain {
                    for mut function in 0..domain.pow(domain as u32) {
                        let values = (0..domain)
                            .map(|_| {
                                let value = function % domain;
                                function /= domain;
                                value
                            })
                            .collect::<Vec<_>>();
                        assert!(!(left == right && values[left] != values[right]));
                    }
                }
            }
        }
        #[cfg(feature = "proofs")]
        {
            let store = search.proof_store().unwrap();
            let retained = (0..u64::try_from(search.kernel().active_clause_count()).unwrap())
                .find_map(|id| {
                    search
                        .kernel()
                        .retain_clause(SatClauseId::DelayedTheory(id))
                })
                .expect("rebound theory should register a checked clause");
            let theory = retained.checked_theory().unwrap();
            assert!(theory.prefix().same_capture(&weaker));
            theory.check_certificate().unwrap();
            store.retain_checked(&retained, &weaker).unwrap();
        }
    }

    #[test]
    fn rebound_rejects_invalid_root_reason_and_stale_occurrence_before_mutation() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let true_term = session.bool_const(true).unwrap();
        let false_term = session.bool_const(false).unwrap();
        let p_or_false = session.construct(Operator::Or, &[p, false_term]).unwrap();
        session.assert(true_term, None).unwrap();
        session.assert(p_or_false, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p, p]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(search.kernel.propagate(), Propagation::FixedPoint));
        let roots = search.kernel.trail();
        assert!(roots.len() >= 2);
        assert!(roots
            .iter()
            .all(|event| { matches!(event.reason, Some(SatClauseId::Source(_))) }));
        search.kernel.new_level();
        let stale = search
            .kernel
            .assign_decision(strong.encoding().term_literal(p).unwrap())
            .unwrap();
        search.kernel.backtrack_to(0).unwrap();
        assert_eq!(search.kernel.occurrence_index(stale), None);
        let identity = search.kernel.identity();
        let weaker = checked_assumptions(&mut session, &[p]);

        search
            .kernel
            .set_reason_for_test(roots[0].occurrence, roots[1].reason.unwrap());
        let (mut search, error) = match search.into_rebound(&session, &weaker, generous()) {
            Ok(_) => panic!("wrong root reason must reject rebound"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::InvalidRoot);
        assert!(search.kernel.identity().same_capture(&strong));
        assert!(search.kernel.identity().same_kernel(&identity));
        assert_eq!(search.kernel.level(), 0);
        search
            .kernel
            .set_reason_for_test(roots[0].occurrence, roots[0].reason.unwrap());
        search.kernel.set_occurrence_for_test(0, stale);
        let (search, error) = match (*search).into_rebound(&session, &weaker, generous()) {
            Ok(_) => panic!("stale root occurrence must reject rebound"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::InvalidRoot);
        assert!(search.kernel.identity().same_capture(&strong));
        assert!(search.kernel.identity().same_kernel(&identity));
    }

    #[test]
    fn checked_learned_root_replays_into_new_theory_consumer() {
        let mut session = theory_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p, p]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let root_end = search
            .kernel
            .level_starts()
            .first()
            .copied()
            .unwrap_or_else(|| search.kernel.trail_len());
        let roots = search.kernel.trail()[..root_end].to_vec();
        assert!(roots
            .iter()
            .any(|event| matches!(event.reason, Some(SatClauseId::Learned(_)))));
        let weaker = checked_assumptions(&mut session, &[p]);
        let mut search = search
            .into_rebound(&session, &weaker, generous())
            .unwrap_or_else(|(_, error)| panic!("checked learned root rejected: {error:?}"));
        assert_eq!(search.kernel.trail(), roots);
        assert!(matches!(
            search.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let mut fresh = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(
            fresh.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
    }

    #[test]
    fn stronger_conflict_learning_survives_weaker_query_replay() {
        let mut session = if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        let strong = checked_assumptions(&mut session, &[p, q]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert!(!search.learned.is_empty());
        let learned = search.learned.clone();
        let original_id = search.kernel().identity();
        let weaker = checked_assumptions(&mut session, &[p]);
        #[cfg(feature = "proofs")]
        assert_eq!(strong.checked_origins(), weaker.checked_origins());
        let mut search = match search.into_rebound(&session, &weaker, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("compatible learned replay rejected: {error:?}"),
        };
        drop(strong);
        assert!(search.kernel().identity().same_kernel(&original_id));
        assert_eq!(search.learned, learned);
        for id in learned {
            let retained = search.kernel().retain_clause(id).unwrap();
            assert!(retained.is_checked_learned());
            #[cfg(feature = "proofs")]
            {
                assert!(search.proof_store().unwrap().learned_clause(id).is_some());
                search
                    .proof_store()
                    .unwrap()
                    .retain_checked(&retained, &weaker)
                    .unwrap();
            }
        }
        assert!(matches!(
            search.run_theory().unwrap(),
            SearchOutcome::Candidate(_)
        ));
        let mut fresh = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(
            fresh.run_theory().unwrap(),
            SearchOutcome::Candidate(_)
        ));
    }

    #[test]
    fn repeated_weaker_cubes_match_fresh_exhaustive_results() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let root = session.construct(Operator::Or, &[not_p, not_q]).unwrap();
        session.assert(root, None).unwrap();
        let first = checked_assumptions(&mut session, &[p, p, q]);
        let mut search = Search::new(&first, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let identity = search.kernel().identity();
        let second = checked_assumptions(&mut session, &[p, q]);
        let mut search = match search.into_rebound(&session, &second, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("duplicate removal replay rejected: {error:?}"),
        };
        assert!(search.kernel().identity().same_kernel(&identity));
        assert!(!search.kernel().identity().same_capture(&first));
        assert!(!exhaustive_exists_with_cube(&second));
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));

        let third = checked_assumptions(&mut session, &[p]);
        let mut search = match search.into_rebound(&session, &third, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("second weaker replay rejected: {error:?}"),
        };
        assert!(search.kernel().identity().same_kernel(&identity));
        assert!(!search.kernel().identity().same_capture(&second));
        assert!(exhaustive_exists_with_cube(&third));
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        let mut fresh = Search::new(&third, &[], generous()).unwrap();
        assert!(matches!(fresh.run().unwrap(), SearchOutcome::Candidate(_)));

        let nonweaker = checked_assumptions(&mut session, &[q]);
        let (search, error) = match search.into_rebound(&session, &nonweaker, generous()) {
            Ok(_) => panic!("[q] is not weaker than preceding [p]"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::NotWeaker);
        let fourth = checked_assumptions(&mut session, &[]);
        let mut search = match (*search).into_rebound(&session, &fourth, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("empty cube replay rejected: {error:?}"),
        };
        assert!(search.kernel().identity().same_kernel(&identity));
        assert!(!search.kernel().identity().same_capture(&third));
        assert!(exhaustive_exists_with_cube(&fourth));
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
    }

    #[test]
    fn activity_priority_changes_branch_with_stable_ties() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        let checked = checked(&mut session, root);
        let p_literal = checked.encoding().term_literal(p).unwrap();
        let q_literal = checked.encoding().term_literal(q).unwrap();
        let search = Search::new(&checked, &[p_literal, q_literal], generous()).unwrap();
        assert_eq!(search.next_decision(), Some(p_literal));
        let mut search = search;
        search.order.bump(q_literal);
        assert_eq!(search.next_decision(), Some(q_literal));
        search.decide(q_literal).unwrap();
        assert_eq!(search.next_decision(), Some(p_literal));
        search.backtrack_to(0).unwrap();
        assert_eq!(search.next_decision(), Some(q_literal));
    }

    #[test]
    fn activity_rescale_rebuilds_heap_when_scores_collapse_to_ties() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let root = session.construct(Operator::Or, &[p, q, r]).unwrap();
        let checked = checked(&mut session, root);
        let literals = [p, q, r].map(|term| checked.encoding().term_literal(term).unwrap());
        let mut order = DecisionOrder::new(literals.to_vec());
        order.activity[0] = 1e-230;
        order.activity[1] = 2e-230;
        order.rise(order.position[1].unwrap());
        assert_eq!(order.next(), Some(literals[1]));

        let mut decay = order.clone();
        decay.increment = ACTIVITY_MAX;
        decay.decay();
        assert_eq!(decay.activity[0], 0.0);
        assert_eq!(decay.activity[1], 0.0);
        assert_eq!(decay.next(), Some(literals[0]));

        order.assigned(literals[2]);
        order.increment = ACTIVITY_MAX * 2.0;
        order.bump(literals[2]);
        assert_eq!(order.activity[0], 0.0);
        assert_eq!(order.activity[1], 0.0);
        assert_eq!(order.next(), Some(literals[0]));
        for (position, &rank) in order.heap.iter().enumerate() {
            assert_eq!(order.position[rank], Some(position));
            if position > 0 {
                assert!(!order.higher(rank, order.heap[(position - 1) / 2]));
            }
        }
    }

    #[test]
    fn rollback_saves_assigned_phase_and_reuses_fresh_occurrence() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        let checked = checked(&mut session, root);
        let p_literal = checked.encoding().term_literal(p).unwrap();
        let q_literal = checked.encoding().term_literal(q).unwrap();
        let mut search = Search::new(&checked, &[p_literal, q_literal], generous()).unwrap();
        assert_eq!(search.next_decision(), Some(p_literal));
        let negative_p = opposite(p_literal);
        let old = search.decide(negative_p).unwrap().unwrap().1;
        search.backtrack_to(0).unwrap();
        assert_eq!(search.next_decision(), Some(negative_p));
        let new = search
            .decide(search.next_decision().unwrap())
            .unwrap()
            .unwrap()
            .1;
        assert_ne!(old, new);
        assert_eq!(search.kernel().occurrence_index(old), None);
    }

    #[test]
    fn restart_replays_full_prefix_and_retains_checked_learning() {
        let mut session = if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        let strong = checked_assumptions(&mut session, &[p, p, q]);
        assert!(!exhaustive_exists_with_cube(&strong));
        let r_literal = strong.encoding().term_literal(r).unwrap();
        let mut search = Search::new(&strong, &[r_literal], generous()).unwrap();
        assert_eq!(search.next_decision(), Some(r_literal));
        search.restart_quota = 1;
        let identity = search.kernel().identity();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("checked strong cube must conflict after restart");
        };
        let first_selector = strong.encoding().assertions()[0].selector;
        let second_selector = strong.encoding().assertions()[1].selector;
        let p_literal = strong.encoding().term_literal(p).unwrap();
        let q_literal = strong.encoding().term_literal(q).unwrap();
        assert_eq!(
            search.decision_trace,
            vec![
                first_selector,
                second_selector,
                p_literal,
                q_literal,
                first_selector,
                second_selector,
                p_literal,
                q_literal,
            ]
        );
        assert_eq!(search.restart_trace, vec![1]);
        assert_eq!(search.restarts, 1);
        assert!(!search.restart_removed.is_empty());
        assert!(!search.learned.is_empty());
        assert!(search.storage_stats().retired_learned > 0);
        #[cfg(feature = "proofs")]
        {
            let stats = search.storage_stats();
            assert_eq!(
                stats.retained_proof_source,
                Some(strong.encoding().clauses().len())
            );
            assert_eq!(
                stats.retained_proof_learned,
                Some(stats.active_learned + stats.retired_learned)
            );
        }
        assert!(search.kernel().identity().same_kernel(&identity));
        assert!(search.applied.iter().all(|applied| {
            search.prefix.get(applied.decision_level - 1) == Some(&applied.position)
        }));
        assert!(search.applied.iter().any(|applied| !applied.was_decision));
        assert!(!search.marked_rootless_levels.is_empty());
        for applied in &search.applied {
            assert!(!search.restart_removed.contains(&applied.occurrence));
        }
        crate::conflict::check_final_assumption(
            search.kernel(),
            &strong,
            &certificate,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .unwrap();
        #[cfg(feature = "proofs")]
        let owned = certificate.owned().unwrap().clone();
        let learned = search.learned.clone();
        let weaker = checked_assumptions(&mut session, &[p]);
        let mut search = match search.into_rebound(&session, &weaker, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("compatible weaker cube rejected: {error:?}"),
        };
        assert_eq!(search.restarts, 0);
        assert_eq!(search.restart_quota, INITIAL_RESTART_CONFLICTS);
        assert_eq!(search.learned, learned);
        assert!(search.kernel().identity().same_kernel(&identity));
        let mut after_prefix = search.order.clone();
        for position in &search.prefix {
            after_prefix.assigned(position.literal);
        }
        let active_choice = after_prefix.next().unwrap().variable;
        assert_ne!(active_choice, r_literal.variable);
        assert!(
            after_prefix.activity[after_prefix.index[&active_choice]]
                > after_prefix.activity[after_prefix.index[&r_literal.variable]]
        );
        assert!(exhaustive_exists_with_cube(&weaker));
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        #[cfg(feature = "proofs")]
        {
            drop(search);
            drop(strong);
            drop(weaker);
            drop(session);
            let original = owned.check_original_unsat().unwrap();
            assert!(!original.used_assumptions().is_empty());
        }
    }

    #[test]
    fn forced_and_disabled_restarts_match_exhaustive_cubes_and_bounds() {
        let mut session = if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let not_r = session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = session.construct(Operator::Or, &terms).unwrap();
            session.assert(root, None).unwrap();
        }
        for cube in [vec![p, q], vec![p], vec![p, not_p], vec![]] {
            let checked = checked_assumptions(&mut session, &cube);
            let expected = exhaustive_exists_with_cube(&checked);
            for quota in [1, usize::MAX] {
                let mut metrics = Vec::new();
                for reduction_enabled in [false, true] {
                    let mut search = Search::new(&checked, &[], generous()).unwrap();
                    search.restart_quota = quota;
                    search.reduction_enabled = reduction_enabled;
                    let outcome = search.run().unwrap();
                    assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), expected);
                    assert!(matches!(
                        outcome,
                        SearchOutcome::Candidate(_) | SearchOutcome::ConditionalConflict(_)
                    ));
                    metrics.push((
                        search.conflicts,
                        search.restarts,
                        search.storage_stats().retired_learned,
                    ));
                }
                if cube == [p, q] && quota == 1 {
                    assert_eq!(metrics, [(2, 1, 0), (3, 1, 1)]);
                }
            }
        }
        let checked = checked_assumptions(&mut session, &[p, q]);
        for limits in [
            SearchLimits {
                steps: 0,
                conflicts: 1,
            },
            SearchLimits {
                steps: 1,
                conflicts: 1,
            },
            SearchLimits {
                steps: 100,
                conflicts: 0,
            },
        ] {
            let mut search = Search::new(&checked, &[], limits).unwrap();
            search.restart_quota = 1;
            assert!(matches!(
                search.run().unwrap(),
                SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
            ));
            assert!(matches!(
                search.run().unwrap(),
                SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
            ));
            assert_eq!(search.restarts, 0);
        }
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn retired_checked_learning_keeps_owned_proof_after_search_disposal() {
        struct RetainLearned(Vec<crate::sat::RetainedClause>);

        impl SearchObserver for RetainLearned {
            type Error = std::convert::Infallible;
            const OBSERVED: bool = false;

            fn on_level(&mut self, _: &SatKernel, _: usize) -> Result<(), Self::Error> {
                Ok(())
            }

            fn on_assignment(
                &mut self,
                _: &SatKernel,
                _: AssignmentEvent,
            ) -> Result<Observation, Self::Error> {
                Ok(Observation::Continue)
            }

            fn on_backtrack(
                &mut self,
                _: &SatKernel,
                _: &BacktrackEvent,
            ) -> Result<Observation, Self::Error> {
                Ok(Observation::Continue)
            }

            fn on_learned(
                &mut self,
                kernel: &SatKernel,
                event: &LearnedEvent,
            ) -> Result<Observation, Self::Error> {
                self.0.push(kernel.retain_clause(event.id).unwrap());
                Ok(Observation::Continue)
            }
        }

        let mut session = theory_session();
        let (checked, _) = guarded_four_clause_conflict(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        search.restart_quota = 2;
        let mut observer = RetainLearned(Vec::new());
        let ObservedOutcome::Completed(SearchOutcome::ConditionalConflict(certificate)) =
            search.run_internal(&mut observer, None).unwrap()
        else {
            panic!("guarded contradiction must survive reduction");
        };
        let retired: Vec<_> = observer
            .0
            .iter()
            .filter(|clause| search.kernel().retain_clause(clause.id()).is_none())
            .collect();
        assert!(!retired.is_empty());
        let stats = search.storage_stats();
        assert_eq!(stats.retired_learned, retired.len());
        assert_eq!(
            stats.retained_proof_learned,
            Some(stats.active_learned + stats.retired_learned)
        );
        for clause in retired {
            search
                .proof_store()
                .unwrap()
                .retain_checked(clause, &checked)
                .unwrap();
        }
        assert!(observer.0.windows(2).all(|pair| {
            matches!((pair[0].id(), pair[1].id()),
                (SatClauseId::Learned(left), SatClauseId::Learned(right)) if left < right)
        }));
        let mut terminal_learned = Vec::new();
        if let crate::conflict::FinalDerivation::ReasonChain(chain) = &certificate.derivation {
            terminal_learned.extend(
                std::iter::once(chain.start.id())
                    .chain(chain.reasons.iter().map(|reason| reason.clause.id()))
                    .filter(|id| matches!(id, SatClauseId::Learned(_))),
            );
        }
        assert!(!terminal_learned.is_empty());
        let owned = certificate.owned().unwrap().clone();
        search.backtrack_to(0).unwrap();
        let retired_before = search.storage_stats().retired_learned;
        search.reduce_learned_after_restart(None).unwrap();
        assert!(search.storage_stats().retired_learned > retired_before);
        assert!(terminal_learned
            .iter()
            .all(|id| search.kernel().retain_clause(*id).is_none()));
        drop(search);
        drop(checked);
        drop(session);
        assert!(!owned
            .check_original_unsat()
            .unwrap()
            .used_assertions()
            .is_empty());
    }

    #[test]
    fn retired_ite_definition_support_rebuilds_after_pop_and_redeclare() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        scoped_ite_reduction_inputs(&mut session, sort, p, q, r);
        let old = checked_assumptions(&mut session, &[p, q]);
        let old_witnesses: Vec<_> = old
            .encoding()
            .clauses()
            .iter()
            .filter(|clause| matches!(clause.id, crate::encoding::ClauseId::IteWitness { .. }))
            .map(|clause| clause.id)
            .collect();
        assert_eq!(old_witnesses.len(), 2);
        let mut search = Search::new(&old, &[], generous()).unwrap();
        search.restart_quota = 1;
        let SearchOutcome::ConditionalConflict(_first) = search.run_theory().unwrap() else {
            panic!("scoped contradiction must be conditionally unsatisfiable");
        };
        assert!(search.storage_stats().retired_learned > 0);
        #[cfg(feature = "proofs")]
        let owned = _first.owned().unwrap().clone();
        let old_kernel = search.kernel.identity();
        session.pop(1).unwrap();
        let retired = session.stats();
        assert!(retired.retired_terms > 0);
        assert!(retired.retired_definitions > 0);
        scoped_ite_reduction_inputs(&mut session, sort, p, q, r);
        let next = checked_assumptions(&mut session, &[p, q]);
        let (retained, error) = match search.into_rebound(&session, &next, generous()) {
            Ok(_) => panic!("retired definition support must reject rebind"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(retained.kernel.identity().same_kernel(&old_kernel));
        assert!(retained.kernel.identity().same_capture(&old));
        drop(retained);
        let next_witnesses: Vec<_> = next
            .encoding()
            .clauses()
            .iter()
            .filter(|clause| matches!(clause.id, crate::encoding::ClauseId::IteWitness { .. }))
            .map(|clause| clause.id)
            .collect();
        assert_eq!(next_witnesses.len(), 2);
        assert_ne!(old_witnesses, next_witnesses);
        let mut rebuilt = Search::new(&next, &[], generous()).unwrap();
        rebuilt.restart_quota = 1;
        assert!(matches!(
            rebuilt.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let rebuilt_stats = rebuilt.storage_stats();
        assert!(rebuilt_stats.retired_learned > 0);
        assert!(rebuilt_stats.active_clauses >= next.encoding().clauses().len());
        #[cfg(feature = "proofs")]
        {
            assert!(rebuilt_stats.retained_proof_learned.is_some());
            assert!(!owned
                .check_original_unsat()
                .unwrap()
                .used_assertions()
                .is_empty());
        }

        let mut fresh = theory_session();
        let fresh_sort = fresh.declare_sort("U").unwrap();
        let fresh_p = atom(&mut fresh, "p");
        let fresh_q = atom(&mut fresh, "q");
        let fresh_r = atom(&mut fresh, "r");
        scoped_ite_reduction_inputs(&mut fresh, fresh_sort, fresh_p, fresh_q, fresh_r);
        let fresh_checked = checked_assumptions(&mut fresh, &[fresh_p, fresh_q]);
        let mut fresh_search = Search::new(&fresh_checked, &[], generous()).unwrap();
        fresh_search.reduction_enabled = false;
        assert!(matches!(
            fresh_search.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert_eq!(fresh.stats().retired_terms, 0);
    }

    #[test]
    #[ignore = "SAT-only optimized policy measurement; run with --release --ignored --nocapture"]
    fn sat_policy_measurement() {
        use std::time::Instant;

        let mut simple_session = Session::new();
        let p = atom(&mut simple_session, "p");
        let q = atom(&mut simple_session, "q");
        let root = simple_session.construct(Operator::Or, &[p, q]).unwrap();
        let simple = checked(&mut simple_session, root);

        let mut guarded_session = Session::new();
        let (guarded, _) = guarded_four_clause_conflict(&mut guarded_session);

        let mut assumption_session = Session::new();
        let p = atom(&mut assumption_session, "p");
        let q = atom(&mut assumption_session, "q");
        let r = atom(&mut assumption_session, "r");
        let not_p = assumption_session.construct(Operator::Not, &[p]).unwrap();
        let not_q = assumption_session.construct(Operator::Not, &[q]).unwrap();
        let not_r = assumption_session.construct(Operator::Not, &[r]).unwrap();
        for terms in [[not_p, not_q, r], [not_p, not_q, not_r]] {
            let root = assumption_session.construct(Operator::Or, &terms).unwrap();
            assumption_session.assert(root, None).unwrap();
        }
        let assumption = checked_assumptions(&mut assumption_session, &[p, q]);
        let fixtures = [
            ("simple_sat", simple),
            ("guarded_unsat", guarded),
            ("assumption_unsat", assumption),
        ];
        const RUNS: usize = 1000;
        const REPEATS: usize = 5;
        for (name, checked) in fixtures {
            let expected_sat = exhaustive_exists_with_cube(&checked);
            for policy in ["fixed", "activity"] {
                for repeat in 0..REPEATS {
                    let mut decisions = 0;
                    let mut propagations = 0;
                    let mut conflicts = 0;
                    let mut restarts = 0;
                    let start = Instant::now();
                    for _ in 0..RUNS {
                        let mut search = Search::new(&checked, &[], generous()).unwrap();
                        if policy == "fixed" {
                            search.fixed_order = true;
                            search.restart_quota = usize::MAX;
                        }
                        let outcome = search.run().unwrap();
                        assert_eq!(matches!(outcome, SearchOutcome::Candidate(_)), expected_sat);
                        decisions += search.decision_trace.len();
                        propagations += search.propagated_assignments;
                        conflicts += search.conflicts;
                        restarts += search.restarts;
                    }
                    println!(
                        "fixture={name} policy={policy} repeat={repeat} runs={RUNS} sat={expected_sat} decisions={decisions} propagations={propagations} conflicts={conflicts} restarts={restarts} elapsed_ns={}",
                        start.elapsed().as_nanos()
                    );
                }
            }
        }
    }

    #[test]
    fn incomplete_query_can_rebind_with_fresh_budget() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p, q]);
        let mut search = Search::new(
            &strong,
            &[],
            SearchLimits {
                steps: 0,
                conflicts: 0,
            },
        )
        .unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
        ));
        let original_id = search.kernel().identity();
        let weaker = checked_assumptions(&mut session, &[p]);
        let mut search = match search.into_rebound(&session, &weaker, generous()) {
            Ok(search) => search,
            Err((_, error)) => panic!("bounded query replay rejected: {error:?}"),
        };
        assert!(search.kernel().identity().same_kernel(&original_id));
        assert_eq!(search.steps, 0);
        assert_eq!(search.conflicts, 0);
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
    }

    #[test]
    fn replay_rejects_intervening_unused_symbol_churn_before_mutating_kernel() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        session.assert(p, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        let original_id = search.kernel().identity();
        let trail = search.kernel().trail();
        session.push(1).unwrap();
        session.declare("unused", &[], session.bool_sort()).unwrap();
        session.pop(1).unwrap();
        session.declare("unused", &[], session.bool_sort()).unwrap();
        let weaker = checked_assumptions(&mut session, &[]);
        assert_eq!(strong.encoding().clauses(), weaker.encoding().clauses());
        let (retained, error) = match search.into_rebound(&session, &weaker, generous()) {
            Ok(_) => panic!("namespace churn must reject kernel replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(retained.kernel().identity().same_kernel(&original_id));
        assert!(retained.kernel().identity().same_capture(&strong));
        assert_eq!(retained.kernel().trail(), trail);
    }

    #[test]
    fn replay_compares_live_signature_even_when_epochs_match() {
        let mut session = Session::new();
        session.declare("first", &[], session.bool_sort()).unwrap();
        let old = session.prepare_query(&[], CheckLimits::default()).unwrap();
        session.declare("second", &[], session.bool_sort()).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!old.same_live_signature(&next));
        let old = old.with_mutation_epoch(next.mutation_epoch());
        let old_encoding = Encoding::from_snapshot(old.clone()).unwrap();
        let old_checked = Arc::new(check(old_encoding, &old).unwrap());
        let next_encoding = Encoding::from_snapshot(next.clone()).unwrap();
        let next_checked = Arc::new(check(next_encoding, &next).unwrap());
        assert_eq!(
            old_checked.encoding().clauses(),
            next_checked.encoding().clauses()
        );
        let search = Search::new(&old_checked, &[], generous()).unwrap();
        let identity = search.kernel().identity();
        let trail = search.kernel().trail();
        let (retained, error) = match search.into_rebound(&session, &next_checked, generous()) {
            Ok(_) => panic!("different live signature must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(retained.kernel().identity().same_kernel(&identity));
        assert!(retained.kernel().identity().same_capture(&old_checked));
        assert_eq!(retained.kernel().trail(), trail);
    }

    #[test]
    fn replay_rejects_replaced_assertion_identity_root_and_selector() {
        for replace_root in [false, true] {
            let mut session = Session::new();
            let p = atom(&mut session, "p");
            let q = atom(&mut session, "q");
            session.push(1).unwrap();
            session.assert(p, None).unwrap();
            let first = checked_assumptions(&mut session, &[p]);
            let mut search = Search::new(&first, &[], generous()).unwrap();
            assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
            let old_identity = search.kernel().identity();
            let old_trail = search.kernel().trail();
            session.pop(1).unwrap();
            session
                .assert(if replace_root { q } else { p }, None)
                .unwrap();
            let second = checked_assumptions(&mut session, &[]);
            assert_ne!(
                first.encoding().assertions()[0].id,
                second.encoding().assertions()[0].id
            );
            assert_ne!(
                first.encoding().assertions()[0].selector,
                second.encoding().assertions()[0].selector
            );
            assert_eq!(
                first.encoding().assertions()[0].root != second.encoding().assertions()[0].root,
                replace_root
            );
            let (retained, error) = match search.into_rebound(&session, &second, generous()) {
                Ok(_) => panic!("replaced assertion must reject replay"),
                Err(rejected) => rejected,
            };
            assert_eq!(error, ReplayError::ChangedEnvironment);
            assert!(retained.kernel().identity().same_kernel(&old_identity));
            assert!(retained.kernel().identity().same_capture(&first));
            assert_eq!(retained.kernel().trail(), old_trail);
        }
    }

    #[test]
    fn replay_rejects_reset_and_stale_term_incarnation() {
        let mut session = Session::new();
        let old_p = atom(&mut session, "p");
        session.assert(old_p, None).unwrap();
        let first = checked_assumptions(&mut session, &[old_p]);
        let mut search = Search::new(&first, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        let old_identity = search.kernel().identity();
        let old_trail = search.kernel().trail();

        session.reset().unwrap();
        assert!(session.term_sort(old_p).is_err());
        assert!(session
            .prepare_query(&[old_p], CheckLimits::default())
            .is_err());
        let new_p = atom(&mut session, "p");
        assert_ne!(old_p, new_p);
        session.assert(new_p, None).unwrap();
        let second = checked_assumptions(&mut session, &[]);
        let (retained, error) = match search.into_rebound(&session, &second, generous()) {
            Ok(_) => panic!("reset term incarnation must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(retained.kernel().identity().same_kernel(&old_identity));
        assert!(retained.kernel().identity().same_capture(&first));
        assert_eq!(retained.kernel().trail(), old_trail);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn replay_rejects_proof_mode_change_without_mutating_old_capture() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let p = atom(&mut session, "p");
        session.assert(p, None).unwrap();
        let first = checked_assumptions(&mut session, &[p]);
        let mut search = Search::new(&first, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        let old_identity = search.kernel().identity();
        let old_trail = search.kernel().trail();

        session.reset_with_config(SessionConfig::default()).unwrap();
        let new_p = atom(&mut session, "p");
        session.assert(new_p, None).unwrap();
        let second = checked_assumptions(&mut session, &[]);
        assert_ne!(
            first.encoding().snapshot().config().proof_mode,
            second.encoding().snapshot().config().proof_mode
        );
        assert!(first.checked_origins().is_some());
        assert!(second.checked_origins().is_none());
        let (retained, error) = match search.into_rebound(&session, &second, generous()) {
            Ok(_) => panic!("proof mode change must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        assert!(retained.kernel().identity().same_kernel(&old_identity));
        assert!(retained.kernel().identity().same_capture(&first));
        assert_eq!(retained.kernel().trail(), old_trail);
    }

    #[test]
    fn replay_rejects_changed_source_new_atoms_and_stale_query() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let r = atom(&mut session, "r");
        session.assert(p, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p, q]);
        let search = Search::new(&strong, &[], generous()).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let changed_source = checked_assumptions(&mut session, &[p, not_q]);
        assert_ne!(
            strong.encoding().clauses(),
            changed_source.encoding().clauses()
        );
        let (search, error) = match search.into_rebound(&session, &changed_source, generous()) {
            Ok(_) => panic!("new source definitions must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedSource);
        let new_atom = checked_assumptions(&mut session, &[p, r]);
        let (search, error) = match (*search).into_rebound(&session, &new_atom, generous()) {
            Ok(_) => panic!("new atom outside first capture must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::UnrepresentableLiteral);
        let stale = checked_assumptions(&mut session, &[p]);
        let _current = checked_assumptions(&mut session, &[p]);
        let (_, error) = match (*search).into_rebound(&session, &stale, generous()) {
            Ok(_) => panic!("superseded query must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::StaleQuery(SessionError::StaleQuery));
    }

    #[test]
    fn rebound_rejects_retired_assumption_only_order_atom_before_mutation() {
        let mut session = theory_session();
        let p = atom(&mut session, "p");
        let strong = checked_assumptions(&mut session, &[p]);
        let mut search = Search::new(&strong, &[], generous()).unwrap();
        assert!(matches!(
            search.run_theory().unwrap(),
            SearchOutcome::Candidate(_)
        ));
        let old_id = search.kernel.identity();
        let old_trail = search.kernel.trail();
        let weaker = checked_assumptions(&mut session, &[]);
        assert_eq!(strong.encoding().clauses(), weaker.encoding().clauses());
        let (retained, error) = match search.into_rebound(&session, &weaker, generous()) {
            Ok(_) => panic!("retired assumption-only atom must reject rebind"),
            Err(rejected) => rejected,
        };
        assert!(matches!(
            error,
            ReplayError::RetainedTheory(
                TheoryTransportError::ChangedSupport | TheoryTransportError::UnrepresentableLiteral
            )
        ));
        assert!(retained.kernel.identity().same_kernel(&old_id));
        assert!(retained.kernel.identity().same_capture(&strong));
        assert_eq!(retained.kernel.trail(), old_trail);
        drop(retained);
        let mut fresh = Search::new(&weaker, &[], generous()).unwrap();
        assert!(matches!(
            fresh.run_theory().unwrap(),
            SearchOutcome::Candidate(_)
        ));
    }

    #[test]
    fn replay_rejects_foreign_owner_and_retained_theory_clause() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        session.assert(p, None).unwrap();
        let strong = checked_assumptions(&mut session, &[p]);
        let search = Search::new(&strong, &[], generous()).unwrap();

        let mut foreign = Session::new();
        let foreign_p = atom(&mut foreign, "p");
        foreign.assert(foreign_p, None).unwrap();
        let foreign_checked = checked_assumptions(&mut foreign, &[]);
        let (mut search, error) = match search.into_rebound(&foreign, &foreign_checked, generous())
        {
            Ok(_) => panic!("foreign owner must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(error, ReplayError::ChangedEnvironment);
        let old_identity = search.kernel().identity();
        search.kernel.insert_test_clause(
            SatClauseId::DelayedTheory(91),
            vec![strong.encoding().term_literal(p).unwrap()],
        );
        let weaker = checked_assumptions(&mut session, &[]);
        let (search, error) = match (*search).into_rebound(&session, &weaker, generous()) {
            Ok(_) => panic!("retained theory clause must reject replay"),
            Err(rejected) => rejected,
        };
        assert_eq!(
            error,
            ReplayError::RetainedTheory(TheoryTransportError::WrongClause)
        );
        assert!(search.kernel().identity().same_kernel(&old_identity));
        assert!(search.kernel().identity().same_capture(&strong));
    }

    #[test]
    fn checked_assertion_selector_and_temporary_literal_are_both_required() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let not_a = session.construct(Operator::Not, &[a]).unwrap();
        session.assert(a, None).unwrap();
        let checked = checked_assumptions(&mut session, &[not_a]);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        let blocked = search.blocked_assumption().unwrap();
        assert_eq!(blocked.ordinal, 1);
        assert_eq!(blocked.applied.len(), 1);
        assert!(matches!(
            blocked.applied[0].position.origin,
            AssumptionOrigin::Assertion(_)
        ));
        assert!(blocked.opposite.reason.is_some());
        assert_eq!(search.kernel.level(), 1);

        let checked = checked_assumptions(&mut session, &[a]);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
        assert_eq!(search.marked_rootless_levels, vec![2]);
        assert!(!search.applied[1].was_decision);
    }

    #[test]
    fn guarded_conflict_blocks_active_cube_but_preserves_weaker_selector() {
        let mut session = Session::new();
        let (checked, a) = guarded_four_clause_conflict(&mut session);
        let selectors: Vec<_> = checked
            .encoding()
            .assertions()
            .iter()
            .map(|assertion| assertion.selector)
            .collect();
        let a_lit = checked.encoding().term_literal(a).unwrap();
        let mut preferred = selectors.clone();
        preferred.push(a_lit);
        let mut search = Search::new(&checked, &preferred, generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert!(search.conflicts > 0);
        assert!(!search.learned.is_empty());
        let blocked = search.blocked_assumption().unwrap();
        assert!(matches!(
            blocked.position.origin,
            AssumptionOrigin::Assertion(_)
        ));
        assert_eq!(blocked.ordinal, blocked.applied.len());
        let learned_id = search.learned[0];
        let learned = search.kernel.retain_clause(learned_id).unwrap();
        assert!(!learned.literals().is_empty());
        search.kernel.backtrack_to(0).unwrap();
        for selector in &selectors {
            search.kernel.new_level();
            search.kernel.assign_decision(opposite(*selector)).unwrap();
        }
        assert_eq!(search.kernel.propagate(), Propagation::FixedPoint);
        assert!(selectors.iter().all(|selector| {
            search
                .kernel
                .current_occurrence(opposite(*selector))
                .is_some()
        }));
        assert!(search.kernel.current_occurrence(a_lit).is_none());
    }

    #[test]
    fn nonchronological_jump_skips_irrelevant_level() {
        let mut session = Session::new();
        let (initial, a) = guarded_four_clause_conflict(&mut session);
        let selectors: Vec<_> = initial
            .encoding()
            .assertions()
            .iter()
            .map(|assertion| assertion.selector)
            .collect();
        let c = atom(&mut session, "c");
        session.assert(c, None).unwrap();
        let checked = checked_existing(&mut session);
        let a_lit = checked.encoding().term_literal(a).unwrap();
        let c_lit = checked.encoding().term_literal(c).unwrap();
        let mut preferred = selectors;
        preferred.push(c_lit);
        preferred.push(a_lit);
        let mut search = Search::new(&checked, &preferred, generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert!(search.conflicts > 0);
        assert!(search.jumps.iter().any(|(from, to)| from > &(to + 1)));
        let first = search.learned[0];
        assert!(search.kernel.retain_clause(first).is_some());

        let mut observed = Search::new(&checked, &preferred, generous()).unwrap();
        let mut mirror = Mirror::new(&checked, observed.kernel());
        assert!(matches!(
            observed.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::ConditionalConflict(_))
        ));
        mirror.matches(observed.kernel());
        assert!(observed.jumps.iter().any(|(from, to)| from > &(to + 1)));
    }

    #[test]
    fn bounds_cannot_become_definitive_results() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let checked = checked(&mut session, a);
        for steps in [0, 1] {
            let mut search = Search::new(
                &checked,
                &[],
                SearchLimits {
                    steps,
                    conflicts: 100,
                },
            )
            .unwrap();
            assert!(matches!(
                search.run().unwrap(),
                SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
            ));
        }
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(search.run().unwrap(), SearchOutcome::Candidate(_)));
    }

    #[test]
    fn test_only_raw_opposing_units_reject_original_refutation() {
        #[cfg(not(feature = "proofs"))]
        let modes = [ProofMode::Disabled].as_slice();
        #[cfg(feature = "proofs")]
        let modes = [ProofMode::Disabled, ProofMode::Enabled].as_slice();
        for &mode in modes {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let a = atom(&mut session, "a");
            let checked = checked(&mut session, a);
            let a_lit = checked.encoding().term_literal(a).unwrap();
            let mut search = Search::new(&checked, &[], generous()).unwrap();
            search
                .kernel
                .insert_test_clause(SatClauseId::Learned(0), vec![a_lit]);
            search
                .kernel
                .insert_test_clause(SatClauseId::Learned(u64::MAX), vec![opposite(a_lit)]);
            assert!(matches!(
                search.run(),
                Err(SearchError::Conflict(ConflictError::InvalidProof))
            ));
            let mut zero = Search::new(
                &checked,
                &[],
                SearchLimits {
                    steps: 0,
                    conflicts: 0,
                },
            )
            .unwrap();
            zero.kernel
                .insert_test_clause(SatClauseId::Learned(0), vec![a_lit]);
            zero.kernel
                .insert_test_clause(SatClauseId::Learned(u64::MAX), vec![opposite(a_lit)]);
            assert!(matches!(
                zero.run().unwrap(),
                SearchOutcome::Incomplete(IncompleteReason::BoundExhausted)
            ));
        }
    }

    #[test]
    fn preferred_order_must_name_distinct_encoded_variables() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let checked = checked(&mut session, a);
        let literal = checked.encoding().term_literal(a).unwrap();
        assert!(matches!(
            Search::new(&checked, &[literal, opposite(literal)], generous()),
            Err(SearchError::InvalidOrder)
        ));
        let foreign = Literal {
            variable: Variable::Definition(a),
            negated: false,
        };
        assert!(matches!(
            Search::new(&checked, &[foreign], generous()),
            Err(SearchError::InvalidOrder)
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_mode_registers_every_learned_clause_from_checked_sources() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let (checked, a) = guarded_four_clause_conflict(&mut session);
        let mut preferred: Vec<_> = checked
            .encoding()
            .assertions()
            .iter()
            .map(|assertion| assertion.selector)
            .collect();
        preferred.push(checked.encoding().term_literal(a).unwrap());
        let mut search = Search::new(&checked, &preferred, generous()).unwrap();
        assert!(matches!(
            search.run().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert!(!search.learned.is_empty());
        let store = search.proof_store().unwrap();
        for &id in &search.learned {
            let proof: HashSet<_> = store.learned_clause(id).unwrap().iter().copied().collect();
            let installed: HashSet<_> = search
                .kernel()
                .retain_clause(id)
                .unwrap()
                .literals()
                .iter()
                .copied()
                .collect();
            assert_eq!(proof, installed);
        }
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn duplicate_proof_identity_rejects_before_backjump() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let (checked, a) = guarded_four_clause_conflict(&mut session);
        let mut search = Search::new(&checked, &[], generous()).unwrap();
        for assertion in checked.encoding().assertions() {
            search.kernel.new_level();
            search.kernel.assign_decision(assertion.selector).unwrap();
            assert_eq!(search.kernel.propagate(), Propagation::FixedPoint);
        }
        search.kernel.new_level();
        search
            .kernel
            .assign_decision(checked.encoding().term_literal(a).unwrap())
            .unwrap();
        let Propagation::Conflict(conflict) = search.kernel.propagate() else {
            panic!("guarded checked source must yield a nonroot conflict");
        };
        let analyzed = analyze(&search.kernel, conflict, &[], search.proof_store.as_ref()).unwrap();
        let before = search.kernel.trail();
        let store = search.proof_store.as_mut().unwrap();
        store
            .register_learned(SatClauseId::Learned(1), &analyzed)
            .unwrap();
        assert!(matches!(
            search
                .kernel
                .learn_and_backjump(&analyzed, &[], Some(store)),
            Err(LearnError::InvalidCertificate(ConflictError::InvalidProof))
        ));
        assert_eq!(search.kernel.trail(), before);
        assert!(search
            .kernel
            .retain_clause(SatClauseId::Learned(1))
            .is_none());
    }

    #[test]
    fn controlled_search_reuses_one_meter_and_discards_stopped_worker() {
        let mut session = theory_session();
        let p = atom(&mut session, "p");
        let checked = checked(&mut session, p);
        let literal = checked.encoding().term_literal(p).unwrap();
        let mut legacy = Search::new(&checked, &[], generous()).unwrap();
        let SearchOutcome::Candidate(expected) = legacy.run_owned_candidate().unwrap() else {
            panic!("ground assertion should have an owned candidate");
        };
        let control = CheckControl::new(&CheckLimits::default());
        let mut controlled = Search::new_controlled(&checked, &[], generous(), &control).unwrap();
        let SearchOutcome::Candidate(actual) = controlled.run_owned_candidate().unwrap() else {
            panic!("controlled ground assertion should have an owned candidate");
        };
        assert_eq!(actual.assignment(), expected.assignment());
        assert_eq!(actual.assignment().get(&literal.variable), Some(&true));
        let retained = controlled.into_search().unwrap();
        assert_eq!(
            (control.steps(), control.conflicts()),
            (retained.steps, retained.conflicts)
        );
        assert!(matches!(
            Search::new_controlled(&checked, &[], generous(), &control),
            Err(ProducerFailure::Invalid(
                SearchError::ControlAlreadyConfigured
            ))
        ));

        for steps in [0, 1] {
            let control = CheckControl::new(&CheckLimits::default());
            let mut bounded = Search::new_controlled(
                &checked,
                &[],
                SearchLimits {
                    steps,
                    conflicts: 100,
                },
                &control,
            )
            .unwrap();
            assert!(matches!(
                bounded.run(),
                Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
                    ResourceKind::Steps
                )))
            ));
            assert_eq!(control.steps(), steps);
            assert_eq!(control.conflicts(), 0);
            assert!(bounded.into_search().is_none());
        }
    }

    #[test]
    fn controlled_blocked_assumption_charges_exact_conflict_and_owns_terminal() {
        let mut session = theory_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let checked = checked_assumptions(&mut session, &[p, not_p]);
        let mut legacy = Search::new(&checked, &[], generous()).unwrap();
        assert!(matches!(
            legacy.run_theory().unwrap(),
            SearchOutcome::ConditionalConflict(_)
        ));
        assert_eq!(legacy.conflicts, 1);

        for conflicts in [0, 1] {
            let control = CheckControl::new(&CheckLimits::default());
            let mut controlled = Search::new_controlled(
                &checked,
                &[],
                SearchLimits {
                    steps: generous().steps,
                    conflicts,
                },
                &control,
            )
            .unwrap();
            if conflicts == 0 {
                assert!(matches!(
                    controlled.run_theory(),
                    Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
                        ResourceKind::Conflicts
                    )))
                ));
                assert_eq!(control.conflicts(), 0);
                assert!(controlled.into_search().is_none());
            } else {
                let SearchOutcome::ConditionalConflict(terminal) = controlled.run_theory().unwrap()
                else {
                    panic!("blocked assumption should produce an owned terminal");
                };
                assert!(terminal.owned.is_some());
                assert_eq!(control.conflicts(), 1);
                let retained = controlled.into_search().unwrap();
                assert_eq!(
                    (control.steps(), control.conflicts()),
                    (retained.steps, retained.conflicts)
                );
            }
        }
    }

    #[test]
    fn controlled_search_stops_inside_actual_sat_run() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..96)
            .map(|index| atom(&mut session, &format!("p{index}")))
            .collect();
        let root = session.construct(Operator::Or, &atoms).unwrap();
        let checked = checked(&mut session, root);
        let token = CancellationToken::new();
        let calls = Rc::new(Cell::new(0usize));
        let trigger = Rc::new(Cell::new(usize::MAX));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                let trigger = Rc::clone(&trigger);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if next == trigger.get() {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        let mut controlled = Search::new_controlled(&checked, &[], generous(), &control).unwrap();
        let before_run = calls.get();
        trigger.set(before_run + 12);
        assert!(matches!(
            controlled.run(),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert!(calls.get() >= before_run + 12);
        assert!(control.steps() > 0);
        assert!(controlled.into_search().is_none());

        let calls = Rc::new(Cell::new(0usize));
        let trigger = Rc::new(Cell::new(usize::MAX));
        let timed = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(1)),
                cancellation: None,
            },
            {
                let calls = Rc::clone(&calls);
                let trigger = Rc::clone(&trigger);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if next >= trigger.get() {
                        Duration::from_millis(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        let mut timed_search = Search::new_controlled(&checked, &[], generous(), &timed).unwrap();
        let before_run = calls.get();
        trigger.set(before_run + 12);
        assert!(matches!(
            timed_search.run(),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert!(calls.get() >= before_run + 12);
        assert!(timed_search.into_search().is_none());
    }

    #[test]
    fn controlled_owned_candidate_stops_after_theory_candidate_boundary() {
        let mut session = theory_session();
        let sort = session.declare_sort("U").unwrap();
        let first = constant(&mut session, "a0", sort);
        for index in 1..32 {
            let term = constant(&mut session, &format!("a{index}"), sort);
            let equal = equality(&mut session, first, term);
            session.assert(equal, None).unwrap();
        }
        let checked = checked_existing(&mut session);
        let measured = |owned: bool| {
            let calls = Rc::new(Cell::new(0usize));
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(Duration::MAX),
                    ..CheckLimits::default()
                },
                {
                    let calls = Rc::clone(&calls);
                    move || {
                        calls.set(calls.get() + 1);
                        Duration::ZERO
                    }
                },
            );
            let mut search = Search::new_controlled(&checked, &[], generous(), &control).unwrap();
            if owned {
                assert!(matches!(
                    search.run_owned_candidate().unwrap(),
                    SearchOutcome::Candidate(_)
                ));
            } else {
                assert!(matches!(
                    search.run_theory().unwrap(),
                    SearchOutcome::Candidate(_)
                ));
            }
            calls.get()
        };
        let theory_polls = measured(false);
        let owned_polls = measured(true);
        assert!(owned_polls > theory_polls + 20);

        let calls = Rc::new(Cell::new(0usize));
        let token = CancellationToken::new();
        let stop_after = theory_polls + 4;
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if next == stop_after {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        let mut search = Search::new_controlled(&checked, &[], generous(), &control).unwrap();
        assert!(matches!(
            search.run_owned_candidate(),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert!(calls.get() >= stop_after);
        assert!(search.into_search().is_none());
    }

    #[test]
    fn controlled_pause_resumes_active_step_without_extra_charge() {
        let mut session = Session::new();
        let x = atom(&mut session, "x");
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let root = session.construct(Operator::Or, &[x, a, b]).unwrap();
        let checked = checked(&mut session, root);
        let [x, a, b] = [x, a, b].map(|term| checked.encoding().term_literal(term).unwrap());
        let control = CheckControl::new(&CheckLimits::default());
        let mut controlled = Search::new_controlled(&checked, &[x], generous(), &control).unwrap();
        let worker = controlled.search.as_mut().unwrap();
        worker
            .kernel
            .insert_test_clause(SatClauseId::Learned(100), vec![opposite(x), a]);
        worker
            .kernel
            .insert_test_clause(SatClauseId::Learned(101), vec![opposite(x), b]);
        let mut mirror = Mirror::new(&checked, controlled.search.as_ref().unwrap().kernel());
        mirror.pause_on = Some(SatClauseId::Learned(101));
        assert!(matches!(
            controlled.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Paused
        ));
        let paused = controlled.search.as_ref().unwrap();
        assert!(paused.in_step);
        assert_eq!(
            (control.steps(), control.conflicts()),
            (paused.steps, paused.conflicts)
        );
        assert!(matches!(
            controlled.run_observed(&mut mirror).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::Candidate(_))
        ));
        let resumed = controlled.into_search().unwrap();
        assert_eq!(
            (control.steps(), control.conflicts()),
            (resumed.steps, resumed.conflicts)
        );

        let mut uninterrupted = Search::new(&checked, &[x], generous()).unwrap();
        uninterrupted
            .kernel
            .insert_test_clause(SatClauseId::Learned(100), vec![opposite(x), a]);
        uninterrupted
            .kernel
            .insert_test_clause(SatClauseId::Learned(101), vec![opposite(x), b]);
        let mut observer = Mirror::new(&checked, uninterrupted.kernel());
        assert!(matches!(
            uninterrupted.run_observed(&mut observer).unwrap(),
            ObservedOutcome::Completed(SearchOutcome::Candidate(_))
        ));
        assert_eq!(
            (resumed.steps, resumed.conflicts),
            (uninterrupted.steps, uninterrupted.conflicts)
        );
    }
}
